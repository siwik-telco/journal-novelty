#!/usr/bin/env python3
"""Monitor nowych artykułów do systematycznego przeglądu literatury.

Przeszukuje IEEE Xplore, Scopus, Web of Science, ScienceDirect, SpringerLink
i Google Scholar. Każdy artykuł trafia do bazy articles.db tylko raz, a nowe
pozycje z danego uruchomienia są zapisywane w folderze wyniki/ (CSV + RIS).

    python3 main.py                      nowe artykuły od ostatniego uruchomienia
    python3 main.py --od 2026-01-01      wyszukiwanie od podanej daty
    python3 main.py --konferencje        także materiały konferencyjne
    python3 main.py --import plik.ris    wyniki wyeksportowane ręcznie ze strony bazy
    python3 main.py --wszystkie          eksport całej bazy, bez wyszukiwania

Klucze API nie są konieczne. Bez nich program korzysta z OpenAlex (wszyscy
wydawcy) i Crossref (IEEE, ScienceDirect, SpringerLink), a wyniki ze Scopus,
Web of Science i Google Scholar można dołączyć przez --import. Klucze, jeśli
je masz, wpisz do pliku .env (wzór: .env.example).
"""

import argparse
import csv
import hashlib
import html
import json
import os
import re
import sqlite3
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta
from pathlib import Path

# ---------------------------------------------------------------- USTAWIENIA

# "pewne"    - termin sam w sobie wskazuje na temat.
# "niepewne" - termin wieloznaczny (RF = random forest, RIS = radiology
#              information system...). W Scopus i WoS musi wystąpić razem
#              z terminem z KONTEKST; w pozostałych bazach artykuł bez
#              kontekstu zostaje, ale z oznaczeniem "do sprawdzenia".
SLOWA_KLUCZOWE = {
    "RF": {"niepewne": ["RF", "radio frequency", "radiofrequency"]},
    "antennas": {"pewne": ["antenna", "antennas"]},
    "4G": {"niepewne": ["4G"]},
    "5G": {"pewne": ["5G"]},
    "LTE": {"niepewne": ["LTE", "long term evolution"]},
    "6G": {"pewne": ["6G"]},
    "wave propagation": {
        "pewne": ["radio propagation", "radio wave propagation"],
        "niepewne": ["wave propagation"],
    },
    "RIS": {
        "pewne": [
            "reconfigurable intelligent surface",
            "reconfigurable intelligent surfaces",
            "intelligent reflecting surface",
            "intelligent reflecting surfaces",
        ],
        "niepewne": ["RIS"],
    },
}
KONTEKST = [
    "wireless", "antenna", "antennas", "5G", "6G", "MIMO", "mmWave",
    "millimeter wave", "microwave", "terahertz", "beamforming",
    "electromagnetic", "base station", "communication", "communications",
]
# Dodatkowy kontekst rozpoznawany tylko lokalnie, w tytule i nazwie czasopisma.
KONTEKST_LOKALNY = ["microwaves", "electromagnetics", "vehicular", "IoT", "internet of things"]
# Frazy usuwane przed szukaniem słów kluczowych (rodamina 6G to barwnik).
WYKLUCZ = re.compile(r"rhodamine[\s\-‐‑–]*6G", re.I)

DNI_PIERWSZE = 30   # zakres pierwszego uruchomienia
DNI_ZAKLADKA = 14   # cofnięcie przy kolejnych (bazy indeksują z opóźnieniem)
DNI_ZAKLADKA_OPENALEX = 60  # filtruje po dacie publikacji, a nie dodania
MAKS_REKORDOW = 20000   # limit na bazę w jednym uruchomieniu
MAKS_STRON_SCHOLAR = 3  # na zapytanie; każda strona zużywa limit SerpAPI

FOLDER = Path(__file__).resolve().parent
BAZA = FOLDER / "articles.db"
WYNIKI = FOLDER / "wyniki"

# Strony redakcyjne czasopism, które pasują do słów kluczowych tylko nazwą.
REDAKCYJNE = re.compile(
    r"^(table of contents|contents|front cover|back cover|cover|masthead|blank page)\b"
    r"|information for authors|publication information|society information"
    r"|editorial board|call for papers|institutional listings|\d+ withdrawn$", re.I)

# ------------------------------------------------------------ SŁOWA KLUCZOWE


def terminy(rodzaj):
    return [t for grupa in SLOWA_KLUCZOWE.values() for t in grupa.get(rodzaj, [])]


def wzorzec(lista):
    """Skróty (RF, 5G) rozróżniają wielkość liter, pozostałe terminy nie."""
    czesci = []
    for t in lista:
        if t.isupper():
            przedrostek = "B?" if t[0].isdigit() else ""  # także "B5G"
            czesci.append(przedrostek + re.escape(t))
        else:
            czesci.append("(?i:" + r"[\s\-‐‑–]+".join(map(re.escape, t.split())) + ")")
    return re.compile(r"(?<!\w)(?:" + "|".join(czesci) + r")(?!\w)")


WZORCE = {
    nazwa: {r: wzorzec(lista) for r, lista in grupa.items() if lista}
    for nazwa, grupa in SLOWA_KLUCZOWE.items()
}
WZORZEC_KONTEKST = wzorzec(KONTEKST + KONTEKST_LOKALNY)


def dopasuj(tekst, czasopismo=""):
    """Zwraca (znalezione słowa kluczowe, czy dopasowanie jest pewne).

    Nazwa czasopisma liczy się tylko jako kontekst, nie jako słowo kluczowe.
    """
    tekst = WYKLUCZ.sub(" ", tekst)
    znalezione, pewne = [], False
    for nazwa, wzorce in WZORCE.items():
        trafienia = [r for r, w in wzorce.items() if w.search(tekst)]
        if trafienia:
            znalezione.append(nazwa)
            pewne = pewne or "pewne" in trafienia
    return znalezione, pewne or bool(
        znalezione and WZORZEC_KONTEKST.search(f"{tekst} {czasopismo}"))


def lub(lista):
    return " OR ".join(f'"{t}"' if " " in t else t for t in lista)


def zapytanie_z_kontekstem(pole):
    """np. pole="TS=" -> TS=(pewne) OR (TS=(niepewne) AND TS=(kontekst))"""
    return (f"({pole}({lub(terminy('pewne'))}) OR "
            f"({pole}({lub(terminy('niepewne'))}) AND {pole}({lub(KONTEKST)})))")


def porcje(lista, maks_znakow, maks_terminow=8):
    """Dzieli listę na zapytania OR mieszczące się w limitach danej bazy."""
    wynik = [[]]
    for t in lista:
        if wynik[-1] and (len(wynik[-1]) >= maks_terminow
                          or len(lub(wynik[-1] + [t])) > maks_znakow):
            wynik.append([])
        wynik[-1].append(t)
    return [lub(p) for p in wynik if p]


# ---------------------------------------------------------------------- HTTP


def wczytaj_env():
    plik = FOLDER / ".env"
    if plik.exists():
        for linia in plik.read_text(encoding="utf-8").splitlines():
            linia = linia.strip()
            if linia and not linia.startswith("#") and "=" in linia:
                k, v = linia.split("=", 1)
                os.environ.setdefault(k.strip(), v.strip().strip("\"'"))


def klucz(nazwa):
    return os.environ.get(nazwa, "").strip()


NAZWY_KLUCZY = ["IEEE_API_KEY", "ELSEVIER_API_KEY", "ELSEVIER_INSTTOKEN",
                "WOS_API_KEY", "SPRINGER_API_KEY", "SERPAPI_KEY", "OPENALEX_API_KEY"]


def bez_kluczy(tekst):
    for n in NAZWY_KLUCZY:
        if klucz(n):
            tekst = tekst.replace(klucz(n), "***")
    return tekst


def kontekst_ssl():
    ctx = ssl.create_default_context()
    # Python z python.org na macOS bywa bez certyfikatów: użyj systemowych.
    if not ctx.cert_store_stats()["x509_ca"] and Path("/etc/ssl/cert.pem").exists():
        ctx.load_verify_locations("/etc/ssl/cert.pem")
    return ctx


SSL_CTX = kontekst_ssl()


class BladBazy(Exception):
    pass


def pobierz(url, params=None, naglowki=None, dane=None):
    """Zapytanie HTTP zwracające JSON; ponawia przy błędach przejściowych."""
    if params:
        url += "?" + urllib.parse.urlencode(params)
    naglowki = {"Accept": "application/json", "User-Agent": "literature-monitor/1.0",
                **(naglowki or {})}
    tresc = None
    if dane is not None:
        tresc = json.dumps(dane).encode()
        naglowki["Content-Type"] = "application/json"
    for proba in range(3):
        czekaj = 3 * (proba + 1)
        try:
            zap = urllib.request.Request(url, tresc, naglowki,
                                         method="PUT" if tresc else "GET")
            with urllib.request.urlopen(zap, timeout=60, context=SSL_CTX) as odp:
                return json.load(odp)
        except urllib.error.HTTPError as e:
            opis = re.sub(r"<[^>]+>|\s+", " ", e.read().decode("utf-8", "replace"))
            blad = f"HTTP {e.code}: {' '.join(opis.split())[:200]}"
            if e.code != 429 and e.code < 500:
                raise BladBazy(bez_kluczy(blad)) from None
            po = e.headers.get("Retry-After", "")
            if po.isdigit():
                czekaj = min(int(po), 30)
        except (OSError, ValueError) as e:  # brak sieci, timeout, zły JSON
            blad = f"{type(e).__name__}: {e}"
        if proba < 2:
            time.sleep(czekaj)
    raise BladBazy(bez_kluczy(blad))


# --------------------------------------------------------------------- BAZY
# Każda funkcja jest generatorem rekordów. W słowniku `info` zapisuje użyte
# zapytanie i liczbę trafień podaną przez bazę (potrzebne do diagramu PRISMA).


def czysc(tekst):
    if isinstance(tekst, dict):      # Springer: {"h1": ..., "p": [...]}
        tekst = " ".join(czysc(v) for v in tekst.values())
    elif isinstance(tekst, list):
        tekst = " ".join(czysc(v) for v in tekst)
    tekst = re.sub(r"</?[A-Za-z][^>]*>", " ", html.unescape(str(tekst or "")))
    return " ".join(tekst.split())


def rekord(tytul, autorzy="", czasopismo="", data="", doi="", url="", abstrakt="",
           slowa="", **reszta):
    doi = re.sub(r"^(https?://(dx\.)?doi\.org/|doi:)", "", (doi or "").strip(), flags=re.I).lower()
    return {"tytul": czysc(tytul), "autorzy": czysc(autorzy),
            "czasopismo": czysc(czasopismo), "data": str(data or ""), "doi": doi,
            "url": url or (f"https://doi.org/{doi}" if doi else ""),
            "abstrakt": czysc(abstrakt), "slowa_autora": czysc(slowa), **reszta}


def ieee(od, do, konferencje, info):
    info["zapytanie"] = lub(terminy("pewne") + terminy("niepewne"))
    pomijane = {"Books", "Courses", "Standards"} | (set() if konferencje else {"Conferences"})
    start = 1
    while True:
        d = pobierz("https://ieeexploreapi.ieee.org/api/v1/search/articles", {
            "querytext": f"({info['zapytanie']})", "start_date": f"{od:%Y%m%d}",
            "end_date": f"{do:%Y%m%d}", "max_records": 200, "start_record": start,
            "apikey": klucz("IEEE_API_KEY")})
        info["trafienia"] = int(d.get("total_records") or d.get("totalfound") or 0)
        artykuly = d.get("articles") or []
        for a in artykuly:
            if a.get("content_type") in pomijane:
                continue
            autorzy = a.get("authors") or {}
            autorzy = autorzy.get("authors", []) if isinstance(autorzy, dict) else autorzy
            slowa = [t for g in (a.get("index_terms") or {}).values() for t in g.get("terms", [])]
            yield rekord(a.get("title"), "; ".join(x.get("full_name", "") for x in autorzy),
                         a.get("publication_title"), a.get("publication_date") or a.get("publication_year"),
                         a.get("doi"), a.get("abstract_url") or a.get("html_url"),
                         a.get("abstract"), "; ".join(slowa))
        start += 200
        if not artykuly or start > info["trafienia"]:
            return
        time.sleep(0.5)


def naglowki_elsevier():
    n = {"X-ELS-APIKey": klucz("ELSEVIER_API_KEY")}
    if klucz("ELSEVIER_INSTTOKEN"):
        n["X-ELS-Insttoken"] = klucz("ELSEVIER_INSTTOKEN")
    return n


def scopus(od, do, konferencje, info):
    typ = "(SRCTYPE(j) OR SRCTYPE(p))" if konferencje else "SRCTYPE(j)"
    # AFT oznacza "po dniu", stąd dzień wcześniej.
    info["zapytanie"] = (f"{zapytanie_z_kontekstem('TITLE-ABS-KEY')} AND {typ} "
                         f"AND ORIG-LOAD-DATE AFT {od - timedelta(days=1):%Y%m%d}")
    start = 0
    while True:
        d = pobierz("https://api.elsevier.com/content/search/scopus",
                    {"query": info["zapytanie"], "count": 25, "start": start},
                    naglowki_elsevier())["search-results"]
        info["trafienia"] = int(d.get("opensearch:totalResults") or 0)
        wpisy = [w for w in d.get("entry", []) if "error" not in w]
        for w in wpisy:
            link = next((l["@href"] for l in w.get("link", []) if l.get("@ref") == "scopus"), "")
            yield rekord(w.get("dc:title"), w.get("dc:creator"), w.get("prism:publicationName"),
                         w.get("prism:coverDate"), w.get("prism:doi"), link,
                         w.get("dc:description"), w.get("authkeywords"))
        start += 25
        if not wpisy or start >= info["trafienia"]:
            return
        time.sleep(0.3)


def wos(od, do, konferencje, info):
    # modifiedTimeSpan obejmuje też poprawki starych rekordów, stąd filtr roku.
    info["zapytanie"] = f"{zapytanie_z_kontekstem('TS=')} AND PY={od.year - 1}-{do.year + 1}"
    strona = 1
    while True:
        d = pobierz("https://api.clarivate.com/apis/wos-starter/v1/documents", {
            "db": "WOS", "q": info["zapytanie"], "limit": 50, "page": strona,
            "modifiedTimeSpan": f"{od} {do}", "sortField": "LD+D"},
            {"X-ApiKey": klucz("WOS_API_KEY")})
        info["trafienia"] = int(d.get("metadata", {}).get("total") or 0)
        hity = d.get("hits") or []
        for h in hity:
            typy = " ".join((h.get("types") or []) + (h.get("sourceTypes") or []))
            if not konferencje and "Proceedings" in typy:
                continue
            s = h.get("source") or {}
            yield rekord(h.get("title"),
                         "; ".join(a.get("displayName", "") for a in (h.get("names") or {}).get("authors") or []),
                         s.get("sourceTitle"), f"{s.get('publishYear', '')} {s.get('publishMonth', '')}".strip(),
                         (h.get("identifiers") or {}).get("doi"), (h.get("links") or {}).get("record"),
                         "", "; ".join((h.get("keywords") or {}).get("authorKeywords") or []))
        if not hity or strona * 50 >= info["trafienia"]:
            return
        strona += 1
        time.sleep(1)


def sciencedirect(od, do, konferencje, info):
    # Pole "title", bo "qs" przeszukuje pełny tekst i daje głównie szum.
    zapytania = porcje(terminy("pewne") + terminy("niepewne"), 240)
    info["zapytanie"] = "title: " + " | ".join(zapytania)
    info["trafienia"] = 0
    for zapytanie in zapytania:
        offset = 0
        while True:
            d = pobierz("https://api.elsevier.com/content/search/sciencedirect",
                        naglowki=naglowki_elsevier(),
                        dane={"title": zapytanie, "loadedAfter": f"{od}T00:00:00Z",
                              "display": {"offset": offset, "show": 100, "sortBy": "date"}})
            razem = int(d.get("resultsFound") or 0)
            info["trafienia"] += razem if offset == 0 else 0
            wyniki = d.get("results") or []
            for a in wyniki:
                yield rekord(a.get("title"), "; ".join(x.get("name", "") for x in a.get("authors") or []),
                             a.get("sourceTitle"), a.get("publicationDate"), a.get("doi"), a.get("uri"))
            offset += 100
            if not wyniki or offset >= min(razem, 6000):
                break
            time.sleep(0.5)


def springer(od, do, konferencje, info):
    info["zapytanie"] = (f"({lub(terminy('pewne') + terminy('niepewne'))}) "
                         f"onlinedatefrom:{od} onlinedateto:{do}")
    start = 1
    while True:
        d = pobierz("https://api.springernature.com/meta/v2/json", {
            "q": info["zapytanie"], "s": start, "p": 25, "api_key": klucz("SPRINGER_API_KEY")})
        info["trafienia"] = int((d.get("result") or [{}])[0].get("total") or 0)
        rekordy = d.get("records") or []
        for r in rekordy:
            typ = r.get("contentType", "")
            if typ != "Article" and not (konferencje and "Conference" in typ):
                continue
            linki = r.get("url") or []
            yield rekord(r.get("title"), "; ".join(c.get("creator", "") for c in r.get("creators") or []),
                         r.get("publicationName"), r.get("onlineDate") or r.get("publicationDate"),
                         r.get("doi"), linki[0].get("value", "") if linki else "",
                         r.get("abstract"), r.get("keyword"))
        start += 25
        if not rekordy or start > info["trafienia"]:
            return
        time.sleep(1)


def scholar(od, do, konferencje, info):
    # Google Scholar nie ma API; SerpAPI jest płatnym pośrednikiem z darmowym
    # limitem. Wyniki od najnowszych, bez dokładnego filtra daty.
    zapytania = porcje(terminy("pewne"), 200, 10)
    info["zapytanie"] = " | ".join(zapytania) + " (najnowsze)"
    info["trafienia"] = 0
    for zapytanie in zapytania:
        for strona in range(MAKS_STRON_SCHOLAR):
            d = pobierz("https://serpapi.com/search.json", {
                "engine": "google_scholar", "q": zapytanie, "as_ylo": od.year, "scisbd": 1,
                "as_sdt": 0, "num": 20, "start": strona * 20, "api_key": klucz("SERPAPI_KEY")})
            if strona == 0:
                info["trafienia"] += int((d.get("search_information") or {}).get("total_results") or 0)
            wyniki = d.get("organic_results") or []
            for a in wyniki:
                opis = a.get("publication_info", {}).get("summary", "").split(" - ")
                srodek = opis[1] if len(opis) > 1 else ""
                rok = re.search(r"\b(?:19|20)\d\d\b", srodek)
                yield rekord(a.get("title"), opis[0], re.sub(r",?\s*(19|20)\d\d$", "", srodek),
                             rok.group() if rok else "", "", a.get("link"), a.get("snippet"))
            if len(wyniki) < 20:
                break


def openalex(od, do, konferencje, info):
    typ = "journal|conference" if konferencje else "journal"
    info["zapytanie"] = (f"title_and_abstract.search:{zapytanie_z_kontekstem('')},"
                         f"from_publication_date:{od},primary_location.source.type:{typ}")
    params = {"filter": info["zapytanie"], "per_page": 200, "sort": "publication_date:desc",
              "select": "doi,title,authorships,primary_location,publication_date,abstract_inverted_index"}
    # Bez klucza OpenAlex pozwala na page= do 10 000 wyników; cursor= wymaga klucza.
    if klucz("OPENALEX_API_KEY"):
        params.update(api_key=klucz("OPENALEX_API_KEY"), cursor="*")
    else:
        params["page"] = 1
    while True:
        d = pobierz("https://api.openalex.org/works", params)
        info["trafienia"] = d["meta"]["count"]
        for a in d["results"]:
            miejsce = a.get("primary_location") or {}
            # Abstrakt przychodzi jako {słowo: [pozycje]}.
            slowa = sorted((i, slowo) for slowo, pozycje in (a.get("abstract_inverted_index") or {}).items()
                           for i in pozycje)
            yield rekord(a.get("title"),
                         "; ".join((x.get("author") or {}).get("display_name") or "" for x in a.get("authorships") or []),
                         (miejsce.get("source") or {}).get("display_name"), a.get("publication_date"),
                         a.get("doi"), miejsce.get("landing_page_url"), " ".join(slowo for _, slowo in slowa))
        if len(d["results"]) < 200:
            return
        if "cursor" in params:
            params["cursor"] = d["meta"].get("next_cursor")
            if not params["cursor"]:
                return
        elif params["page"] * 200 >= 10000:
            raise BladBazy("bez klucza dostępne jest 10 000 najnowszych wyników; "
                           "skróć okres albo dodaj OPENALEX_API_KEY")
        else:
            params["page"] += 1
        time.sleep(1.5)  # limit złożonych zapytań: 1 na sekundę


def plik_ris(plik):
    """Czyta eksport RIS (Scopus, WoS, IEEE Xplore, ScienceDirect, Zotero...)."""
    pola, ostatni = {}, None
    for linia in plik.read_text(encoding="utf-8-sig", errors="replace").splitlines():
        m = re.match(r"^([A-Z][A-Z0-9])  -(?: (.*))?$", linia)
        if not m:
            if ostatni and linia.strip():  # ciąg dalszy długiego pola
                pola[ostatni][-1] += " " + linia.strip()
            continue
        znacznik, wartosc = m[1], (m[2] or "").strip()
        if znacznik != "ER":
            pola.setdefault(znacznik, []).append(wartosc)
            ostatni = znacznik
            continue

        def pole(*nazwy):
            return next((pola[n][0] for n in nazwy if pola.get(n)), "")
        yield rekord(pole("TI", "T1"), "; ".join(pola.get("AU") or pola.get("A1") or []),
                     pole("T2", "JO", "JF", "JA"), pole("PY", "Y1", "DA").strip("/"), pole("DO"),
                     pole("UR"), pole("AB", "N2"), "; ".join(pola.get("KW") or []),
                     baza=pole("DB") or plik.stem)
        pola, ostatni = {}, None


WYDAWCY_CROSSREF = {"IEEE Xplore": "263", "ScienceDirect": "78", "SpringerLink": "297"}


def crossref(od, do, konferencje, info, bazy):
    """Zastępczo dla baz wydawców bez działającego klucza API."""
    nazwy = {WYDAWCY_CROSSREF[b]: b for b in bazy}
    filtr = [f"member:{m}" for m in nazwy] + [f"from-created-date:{od}", "type:journal-article"]
    if konferencje:
        filtr.append("type:proceedings-article")
    lista = terminy("pewne") + terminy("niepewne")
    info["zapytanie"] = "query.bibliographic: " + " | ".join(lista) + f" [{','.join(filtr)}]"
    info["trafienia"] = 0
    pola = "DOI,title,author,container-title,issued,created,abstract,member,URL"
    for termin in lista:
        offset, pasuje = 0, wzorzec([termin])
        while True:
            params = {"query.bibliographic": termin, "filter": ",".join(filtr),
                      "rows": 200, "offset": offset, "select": pola}
            if klucz("CROSSREF_MAILTO"):
                params["mailto"] = klucz("CROSSREF_MAILTO")
            d = pobierz("https://api.crossref.org/works", params)["message"]
            trafione = 0
            for a in d["items"]:
                r = rekord(" ".join(a.get("title") or []),
                           "; ".join(f"{x.get('family', '')}, {x.get('given', '')}".strip(", ")
                                     or x.get("name", "") for x in a.get("author") or []),
                           (a.get("container-title") or [""])[0], data_crossref(a), a.get("DOI"),
                           a.get("URL"), a.get("abstract"), baza=nazwy.get(str(a.get("member")), "Crossref"))
                if pasuje.search(f"{r['tytul']} {r['abstrakt']}"):
                    trafione += 1
                    info["trafienia"] += 1
                    yield r
            offset += 200
            # Crossref szuka dowolnego ze słów, sortując wg trafności: cała
            # strona bez dopasowania oznacza, że dalej jest już tylko szum.
            if not trafione or offset >= min(d["total-results"], 10000):
                break
            time.sleep(1)
        time.sleep(1)


def data_crossref(a):
    czesci = ((a.get("issued") or {}).get("date-parts") or [[None]])[0]
    if len(czesci) < 2:  # sam rok: dokładniejsza jest data rejestracji DOI
        czesci = a["created"]["date-parts"][0]
    return "-".join(f"{c:02d}" for c in czesci)


# nazwa: (funkcja, wymagany klucz, czy zapytanie bazy samo sprawdza słowa kluczowe
#         w tytule/abstrakcie - wtedy nie odrzucamy rekordów, w których ich nie widać)
BAZY = {
    "IEEE Xplore": (ieee, "IEEE_API_KEY", True),
    "Scopus": (scopus, "ELSEVIER_API_KEY", True),
    "Web of Science": (wos, "WOS_API_KEY", True),
    "ScienceDirect": (sciencedirect, "ELSEVIER_API_KEY", False),
    "SpringerLink": (springer, "SPRINGER_API_KEY", False),
    "Google Scholar": (scholar, "SERPAPI_KEY", False),
    "OpenAlex": (openalex, None, False),  # działa bez klucza
}

# ------------------------------------------------------------- BAZA LOKALNA

KOLUMNY = ["tytul", "autorzy", "czasopismo", "data", "doi", "url", "abstrakt",
           "slowa_autora", "slowa_kluczowe", "ocena", "bazy"]


def otworz_baze():
    db = sqlite3.connect(BAZA)
    db.row_factory = sqlite3.Row
    db.executescript(f"""
        CREATE TABLE IF NOT EXISTS artykuly (
            id INTEGER PRIMARY KEY, {', '.join(k + ' TEXT' for k in KOLUMNY)},
            klucz_tytulu TEXT, dodano TEXT);
        CREATE UNIQUE INDEX IF NOT EXISTS i_doi ON artykuly(doi) WHERE doi <> '';
        CREATE INDEX IF NOT EXISTS i_tytul ON artykuly(klucz_tytulu);
        CREATE TABLE IF NOT EXISTS stan (klucz TEXT PRIMARY KEY, ostatnio TEXT);
    """)
    return db


def zapisz_artykul(db, r, baza, uruchomienie):
    """Dodaje artykuł lub uzupełnia istniejący. Zwraca True, jeśli jest nowy."""
    r["klucz_tytulu"] = re.sub(r"\W+", "", r["tytul"].lower())
    stary = None
    if r["doi"]:
        stary = db.execute("SELECT * FROM artykuly WHERE doi = ?", (r["doi"],)).fetchone()
    if not stary:  # ten sam tytuł łączymy tylko, gdy DOI się nie wykluczają
        stary = db.execute("SELECT * FROM artykuly WHERE klucz_tytulu = ? AND (doi = '' OR ? = '')",
                           (r["klucz_tytulu"], r["doi"])).fetchone()
    if not stary:
        pola = KOLUMNY + ["klucz_tytulu", "dodano"]
        r.update(bazy=baza, dodano=uruchomienie)
        db.execute(f"INSERT INTO artykuly ({', '.join(pola)}) VALUES ({', '.join('?' * len(pola))})",
                   [r[p] for p in pola])
        return True
    zmiany = {p: r[p] for p in ("autorzy", "doi", "abstrakt", "slowa_autora", "slowa_kluczowe")
              if r[p] and not stary[p]}
    if r["ocena"] == "pewny" != stary["ocena"]:
        zmiany["ocena"] = "pewny"
    bazy = "; ".join(dict.fromkeys(f"{stary['bazy']}; {baza}".split("; ")))
    if bazy != stary["bazy"]:
        zmiany["bazy"] = bazy
    if zmiany:
        db.execute(f"UPDATE artykuly SET {', '.join(k + ' = ?' for k in zmiany)} WHERE id = ?",
                   [*zmiany.values(), stary["id"]])
    return False


def klucz_stanu(baza, konferencje):
    """Zmiana słów kluczowych daje nowy klucz, czyli wyszukiwanie od początku."""
    odcisk = hashlib.sha256(json.dumps([SLOWA_KLUCZOWE, KONTEKST, konferencje]).encode())
    return f"{baza}|{odcisk.hexdigest()[:12]}"


def ostatnio(db, stan):
    w = db.execute("SELECT ostatnio FROM stan WHERE klucz = ?", (stan,)).fetchone()
    return date.fromisoformat(w[0]) if w else None


# ------------------------------------------------------------------- EKSPORT


def eksportuj(db, nazwa, warunek="1", parametry=()):
    wiersze = db.execute(f"SELECT * FROM artykuly WHERE {warunek} "
                         "ORDER BY ocena = 'pewny' DESC, data DESC, tytul", parametry).fetchall()
    if not wiersze:
        return None
    WYNIKI.mkdir(exist_ok=True)
    # utf-8-sig i średnik: polski Excel otwiera plik poprawnie po dwukliku.
    with open(WYNIKI / f"{nazwa}.csv", "w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f, delimiter=";")
        w.writerow(KOLUMNY + ["dodano"])
        for r in wiersze:  # apostrof: Excel nie potraktuje tekstu jako formuły
            w.writerow([("'" + r[k]) if (r[k] or "")[:1] in ("=", "+", "-", "@") else r[k]
                        for k in KOLUMNY + ["dodano"]])
    with open(WYNIKI / f"{nazwa}.ris", "w", encoding="utf-8") as f:
        for r in wiersze:
            rok = re.search(r"\b(?:19|20)\d\d\b", r["data"] or "")
            pola = [("TY", "JOUR"), ("TI", r["tytul"])]
            pola += [("AU", a) for a in (r["autorzy"] or "").split("; ")]
            pola += [("JO", r["czasopismo"]), ("PY", rok.group() if rok else ""), ("DO", r["doi"]),
                     ("UR", r["url"]), ("AB", r["abstrakt"])]
            pola += [("KW", k) for k in (r["slowa_autora"] or "").split("; ")]
            pola += [("DB", r["bazy"]), ("N1", f"Ocena: {r['ocena']}")]
            f.write("".join(f"{t}  - {v}\n" for t, v in pola if v) + "ER  - \n\n")
    return WYNIKI / f"{nazwa}.csv"


def dopisz_dziennik(wiersz):
    """Dziennik wyszukiwań: zapytania i liczby potrzebne do opisu metodyki."""
    WYNIKI.mkdir(exist_ok=True)
    plik = WYNIKI / "dziennik_wyszukiwan.csv"
    nowy = not plik.exists()
    with open(plik, "a", newline="", encoding="utf-8-sig" if nowy else "utf-8") as f:
        w = csv.DictWriter(f, wiersz.keys(), delimiter=";")
        if nowy:
            w.writeheader()
        w.writerow(wiersz)


# -------------------------------------------------------------------- PROGRAM


def zbierz(funkcja, *argumenty):
    """Pobiera rekordy; przy błędzie zachowuje to, co już przyszło."""
    info, rekordy = {"zapytanie": "", "trafienia": 0}, []
    try:
        for r in funkcja(*argumenty[:3], info, *argumenty[3:]):
            if len(rekordy) >= MAKS_REKORDOW:
                return rekordy, info, f"osiągnięto limit {MAKS_REKORDOW} rekordów"
            rekordy.append(r)
    except BladBazy as e:
        return rekordy, info, str(e)
    except (KeyError, TypeError, ValueError, AttributeError, IndexError) as e:
        return rekordy, info, f"nieoczekiwany format odpowiedzi ({type(e).__name__}: {e})"
    return rekordy, info, ""


def przetworz(db, etykieta, wynik, od, dzis, uruchomienie, stany, ufaj):
    rekordy, info, blad = wynik
    pasujace = nowe = 0
    for r in rekordy:
        if not r["tytul"] or REDAKCYJNE.search(r["tytul"]):
            continue
        tekst = f"{r['tytul']} {r['abstrakt']} {r['slowa_autora']}"
        slowa, pewne = dopasuj(tekst, r["czasopismo"])
        if not slowa and (not ufaj or WYKLUCZ.search(tekst)):
            continue
        r["slowa_kluczowe"] = ", ".join(slowa)
        r["ocena"] = "pewny" if pewne else "do sprawdzenia"
        pasujace += 1
        nowe += zapisz_artykul(db, r, r.pop("baza", etykieta), uruchomienie)
    if not blad:
        for stan in stany:
            poprzednio = ostatnio(db, stan)
            # Nie przesuwaj daty, jeśli --od zostawiło lukę w pokryciu.
            if poprzednio is None or od <= poprzednio:
                db.execute("INSERT OR REPLACE INTO stan VALUES (?, ?)", (stan, dzis.isoformat()))
    db.commit()
    dopisz_dziennik({"czas": uruchomienie, "baza": etykieta, "od": od, "do": dzis,
                     "trafienia_w_bazie": info["trafienia"], "pobrane": len(rekordy),
                     "pasujace": pasujace, "nowe": nowe, "status": blad or "OK",
                     "zapytanie": info["zapytanie"]})
    print(f"  {etykieta:<16} {f'od {od}' if od else 'z pliku'}   pasujących: {pasujace:>5}   nowych: {nowe:>5}"
          + (f"\n    ! {blad}" if blad else ""))


def main():
    p = argparse.ArgumentParser(description="Monitor nowych artykułów naukowych (RF, anteny, 4G-6G, RIS).")
    p.add_argument("--od", type=date.fromisoformat, metavar="RRRR-MM-DD", help="szukaj od tej daty")
    p.add_argument("--konferencje", action="store_true", help="uwzględnij materiały konferencyjne")
    p.add_argument("--import", dest="pliki", nargs="+", type=Path, metavar="PLIK.ris",
                   help="dołącz wyniki wyeksportowane ze strony bazy (bez wyszukiwania)")
    p.add_argument("--wszystkie", action="store_true", help="wyeksportuj całą bazę i zakończ")
    arg = p.parse_args()

    wczytaj_env()
    db = otworz_baze()
    teraz, dzis = datetime.now(), date.today()
    znacznik = f"{teraz:%Y-%m-%d_%H%M%S}"
    if arg.wszystkie:
        print(eksportuj(db, f"wszystkie_{znacznik}") or "Baza jest pusta.")
        return 0
    if arg.od and arg.od > dzis:
        p.error("data --od jest w przyszłości")
    for plik in arg.pliki or []:
        if not plik.is_file():
            p.error(f"nie ma pliku: {plik}")
    uruchomienie = f"{teraz:%Y-%m-%d %H:%M:%S}"

    def poczatek(stan, zakladka=DNI_ZAKLADKA):
        poprzednio = ostatnio(db, stan)
        return arg.od or (poprzednio - timedelta(days=zakladka) if poprzednio
                          else dzis - timedelta(days=DNI_PIERWSZE))

    aktywne = {n: b for n, b in BAZY.items() if not b[1] or klucz(b[1])}
    zastepczo = [n for n in WYDAWCY_CROSSREF if n not in aktywne]
    pominiete = [n for n in BAZY if n not in aktywne and n not in zastepczo]
    if arg.pliki:
        aktywne, zastepczo, pominiete = {}, [], []
    problemy = False
    print("Import..." if arg.pliki else "Wyszukiwanie (może potrwać kilka minut)...")
    try:
        for plik in arg.pliki or []:
            wynik = list(plik_ris(plik)), {"zapytanie": f"import: {plik.name}", "trafienia": 0}, ""
            if not wynik[0]:
                wynik = [], wynik[1], "brak rekordów; czy to plik w formacie RIS?"
                problemy = True
            wynik[1]["trafienia"] = len(wynik[0])
            przetworz(db, plik.stem, wynik, "", dzis, uruchomienie, [], True)
        with ThreadPoolExecutor(max_workers=len(BAZY)) as pula:
            zadania = {}
            for n, (funkcja, _, ufaj) in aktywne.items():
                stan = klucz_stanu(n, arg.konferencje)
                od = poczatek(stan, DNI_ZAKLADKA_OPENALEX if n == "OpenAlex" else DNI_ZAKLADKA)
                zadania[n] = (pula.submit(zbierz, funkcja, od, dzis, arg.konferencje), od, stan, ufaj)
            for n, (zadanie, od, stan, ufaj) in zadania.items():
                wynik = zadanie.result()
                przetworz(db, n, wynik, od, dzis, uruchomienie, [stan], ufaj)
                if wynik[2]:
                    problemy = True
                    if n in WYDAWCY_CROSSREF:
                        zastepczo.append(n)
        if zastepczo:
            print(f"  Przez Crossref: {', '.join(zastepczo)}")
            stany = [klucz_stanu(f"Crossref:{n}", arg.konferencje) for n in zastepczo]
            od = min(map(poczatek, stany))
            wynik = zbierz(crossref, od, dzis, arg.konferencje, zastepczo)
            przetworz(db, "Crossref", wynik, od, dzis, uruchomienie, stany, False)
            problemy = problemy or bool(wynik[2])
    finally:  # także po Ctrl+C: to, co zapisano w bazie, trafia do pliku
        plik = eksportuj(db, f"nowe_{znacznik}", "dodano = ?", (uruchomienie,))
        if pominiete:
            print(f"  Bez klucza, do ręcznego eksportu i --import: {', '.join(pominiete)}")
        ile = dict(db.execute("SELECT ocena, COUNT(*) FROM artykuly WHERE dodano = ? GROUP BY ocena",
                              (uruchomienie,)).fetchall())
        print(f"\nNowe artykuły: {sum(ile.values())} (pewne: {ile.get('pewny', 0)}, "
              f"do sprawdzenia: {ile.get('do sprawdzenia', 0)})")
        if plik:
            print(f"Zapisano: {plik}\n          {plik.with_suffix('.ris')}")
        db.close()
    return 1 if problemy else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit("\nPrzerwano.")
