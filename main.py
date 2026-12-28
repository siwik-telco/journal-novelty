#!/usr/bin/env python3
"""New-article monitor for systematic literature reviews.

Searches IEEE Xplore, Scopus, Web of Science, ScienceDirect, SpringerLink,
Google Scholar and OpenAlex. Each article is stored in articles.db only once,
and the new ones from each run are saved in the results/ folder (CSV + RIS).

    python3 main.py                      new articles since the last run
    python3 main.py --since 2026-01-01   search from the given date
    python3 main.py --conferences        include conference papers
    python3 main.py --import file.ris    results exported by hand from a database's website
    python3 main.py --export-all         export the whole database, without searching

API keys are optional. Without them the program uses OpenAlex (all publishers)
and Crossref (IEEE, ScienceDirect, SpringerLink), and results from Scopus,
Web of Science and Google Scholar can be added with --import. If you have keys,
put them in a .env file (template: .env.example).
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

# ------------------------------------------------------------------ SETTINGS

# "strong"    - the term indicates the topic on its own.
# "ambiguous" - the term has other meanings (RF = random forest, RIS = radiology
#               information system...). In Scopus, WoS and OpenAlex it must occur
#               together with a CONTEXT term; in the other sources an article
#               without context is kept, but marked "to check".
KEYWORDS = {
    "RF": {"ambiguous": ["RF", "radio frequency", "radiofrequency"]},
    "antennas": {"strong": ["antenna", "antennas"]},
    "4G": {"ambiguous": ["4G"]},
    "5G": {"strong": ["5G"]},
    "LTE": {"ambiguous": ["LTE", "long term evolution"]},
    "6G": {"strong": ["6G"]},
    "wave propagation": {
        "strong": ["radio propagation", "radio wave propagation"],
        "ambiguous": ["wave propagation"],
    },
    "RIS": {
        "strong": [
            "reconfigurable intelligent surface",
            "reconfigurable intelligent surfaces",
            "intelligent reflecting surface",
            "intelligent reflecting surfaces",
        ],
        "ambiguous": ["RIS"],
    },
}
CONTEXT = [
    "wireless", "antenna", "antennas", "5G", "6G", "MIMO", "mmWave",
    "millimeter wave", "microwave", "terahertz", "beamforming",
    "electromagnetic", "base station", "communication", "communications",
]
# Extra context recognised only locally, including in the journal name.
LOCAL_CONTEXT = ["microwaves", "electromagnetics", "vehicular", "IoT", "internet of things"]
# Phrases removed before looking for keywords (rhodamine 6G is a dye).
EXCLUDE = re.compile(r"rhodamine[\s\-‐‑–]*6G", re.I)

FIRST_RUN_DAYS = 30  # period covered by the first run
OVERLAP_DAYS = 14    # step back on later runs (sources index with a delay)
OPENALEX_OVERLAP_DAYS = 60  # it filters by publication date, not date added
MAX_RECORDS = 20000    # limit per source in a single run
MAX_SCHOLAR_PAGES = 3  # per query; each page uses up SerpAPI quota

FOLDER = Path(__file__).resolve().parent
DB_FILE = FOLDER / "articles.db"
RESULTS = FOLDER / "results"

# Journal front matter that matches the keywords only through the journal name.
FRONT_MATTER = re.compile(
    r"^(table of contents|contents|front cover|back cover|cover|masthead|blank page)\b"
    r"|information for authors|publication information|society information"
    r"|editorial board|call for papers|institutional listings|\d+ withdrawn$", re.I)

# ------------------------------------------------------------------ KEYWORDS


def terms(kind):
    return [t for group in KEYWORDS.values() for t in group.get(kind, [])]


def build_pattern(term_list):
    """Abbreviations (RF, 5G) are case-sensitive, other terms are not."""
    parts = []
    for t in term_list:
        if t.isupper():
            prefix = "B?" if t[0].isdigit() else ""  # also "B5G"
            parts.append(prefix + re.escape(t))
        else:
            parts.append("(?i:" + r"[\s\-‐‑–]+".join(map(re.escape, t.split())) + ")")
    return re.compile(r"(?<!\w)(?:" + "|".join(parts) + r")(?!\w)")


PATTERNS = {
    name: {kind: build_pattern(term_list) for kind, term_list in group.items() if term_list}
    for name, group in KEYWORDS.items()
}
CONTEXT_PATTERN = build_pattern(CONTEXT + LOCAL_CONTEXT)


def match_keywords(text, journal=""):
    """Return (keywords found, whether the match is certain).

    The journal name counts only as context, not as a keyword.
    """
    text = EXCLUDE.sub(" ", text)
    found, certain = [], False
    for name, patterns in PATTERNS.items():
        hits = [kind for kind, pattern in patterns.items() if pattern.search(text)]
        if hits:
            found.append(name)
            certain = certain or "strong" in hits
    return found, certain or bool(
        found and CONTEXT_PATTERN.search(f"{text} {journal}"))


def join_or(term_list):
    return " OR ".join(f'"{t}"' if " " in t else t for t in term_list)


def query_with_context(field):
    """e.g. field="TS=" -> TS=(strong) OR (TS=(ambiguous) AND TS=(context))"""
    return (f"({field}({join_or(terms('strong'))}) OR "
            f"({field}({join_or(terms('ambiguous'))}) AND {field}({join_or(CONTEXT)})))")


def split_queries(term_list, max_chars, max_terms=8):
    """Split a list into OR queries that fit within a source's limits."""
    chunks = [[]]
    for t in term_list:
        if chunks[-1] and (len(chunks[-1]) >= max_terms
                           or len(join_or(chunks[-1] + [t])) > max_chars):
            chunks.append([])
        chunks[-1].append(t)
    return [join_or(c) for c in chunks if c]


# ---------------------------------------------------------------------- HTTP


def load_env():
    env_file = FOLDER / ".env"
    if env_file.exists():
        for line in env_file.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line and not line.startswith("#") and "=" in line:
                k, v = line.split("=", 1)
                os.environ.setdefault(k.strip(), v.strip().strip("\"'"))


def api_key(name):
    return os.environ.get(name, "").strip()


KEY_NAMES = ["IEEE_API_KEY", "ELSEVIER_API_KEY", "ELSEVIER_INSTTOKEN",
             "WOS_API_KEY", "SPRINGER_API_KEY", "SERPAPI_KEY", "OPENALEX_API_KEY"]


def hide_keys(text):
    for name in KEY_NAMES:
        if api_key(name):
            text = text.replace(api_key(name), "***")
    return text


def create_ssl_context():
    ctx = ssl.create_default_context()
    # Python from python.org on macOS may lack certificates: use the system ones.
    if not ctx.cert_store_stats()["x509_ca"] and Path("/etc/ssl/cert.pem").exists():
        ctx.load_verify_locations("/etc/ssl/cert.pem")
    return ctx


SSL_CTX = create_ssl_context()


class SourceError(Exception):
    pass


def fetch_json(url, params=None, headers=None, body=None):
    """Make an HTTP request that returns JSON; retry on temporary errors."""
    if params:
        url += "?" + urllib.parse.urlencode(params)
    headers = {"Accept": "application/json", "User-Agent": "literature-monitor/1.0",
               **(headers or {})}
    data = None
    if body is not None:
        data = json.dumps(body).encode()
        headers["Content-Type"] = "application/json"
    for attempt in range(3):
        wait = 3 * (attempt + 1)
        try:
            request = urllib.request.Request(url, data, headers,
                                             method="PUT" if data else "GET")
            with urllib.request.urlopen(request, timeout=60, context=SSL_CTX) as response:
                return json.load(response)
        except urllib.error.HTTPError as e:
            details = re.sub(r"<[^>]+>|\s+", " ", e.read().decode("utf-8", "replace"))
            error = f"HTTP {e.code}: {' '.join(details.split())[:200]}"
            if e.code != 429 and e.code < 500:
                raise SourceError(hide_keys(error)) from None
            retry_after = e.headers.get("Retry-After", "")
            if retry_after.isdigit():
                wait = min(int(retry_after), 30)
        except (OSError, ValueError) as e:  # no network, timeout, invalid JSON
            error = f"{type(e).__name__}: {e}"
        if attempt < 2:
            time.sleep(wait)
    raise SourceError(hide_keys(error))


# ------------------------------------------------------------------- SOURCES
# Each function is a generator of records. In the `info` dictionary it stores
# the query used and the hit count reported by the source (for the PRISMA diagram).


def clean(text):
    if isinstance(text, dict):      # Springer: {"h1": ..., "p": [...]}
        text = " ".join(clean(v) for v in text.values())
    elif isinstance(text, list):
        text = " ".join(clean(v) for v in text)
    text = re.sub(r"</?[A-Za-z][^>]*>", " ", html.unescape(str(text or "")))
    return " ".join(text.split())


def make_record(title, authors="", journal="", published="", doi="", url="", abstract="",
                keywords="", **extra):
    doi = re.sub(r"^(https?://(dx\.)?doi\.org/|doi:)", "", (doi or "").strip(), flags=re.I).lower()
    return {"title": clean(title), "authors": clean(authors),
            "journal": clean(journal), "date": str(published or ""), "doi": doi,
            "url": url or (f"https://doi.org/{doi}" if doi else ""),
            "abstract": clean(abstract), "author_keywords": clean(keywords), **extra}


def ieee(since, until, conferences, info):
    info["query"] = join_or(terms("strong") + terms("ambiguous"))
    skipped = {"Books", "Courses", "Standards"} | (set() if conferences else {"Conferences"})
    start = 1
    while True:
        d = fetch_json("https://ieeexploreapi.ieee.org/api/v1/search/articles", {
            "querytext": f"({info['query']})", "start_date": f"{since:%Y%m%d}",
            "end_date": f"{until:%Y%m%d}", "max_records": 200, "start_record": start,
            "apikey": api_key("IEEE_API_KEY")})
        info["hits"] = int(d.get("total_records") or d.get("totalfound") or 0)
        articles = d.get("articles") or []
        for a in articles:
            if a.get("content_type") in skipped:
                continue
            authors = a.get("authors") or {}
            authors = authors.get("authors", []) if isinstance(authors, dict) else authors
            index_terms = [t for g in (a.get("index_terms") or {}).values() for t in g.get("terms", [])]
            yield make_record(a.get("title"), "; ".join(x.get("full_name", "") for x in authors),
                              a.get("publication_title"),
                              a.get("publication_date") or a.get("publication_year"),
                              a.get("doi"), a.get("abstract_url") or a.get("html_url"),
                              a.get("abstract"), "; ".join(index_terms))
        start += 200
        if not articles or start > info["hits"]:
            return
        time.sleep(0.5)


def elsevier_headers():
    headers = {"X-ELS-APIKey": api_key("ELSEVIER_API_KEY")}
    if api_key("ELSEVIER_INSTTOKEN"):
        headers["X-ELS-Insttoken"] = api_key("ELSEVIER_INSTTOKEN")
    return headers


def scopus(since, until, conferences, info):
    source_type = "(SRCTYPE(j) OR SRCTYPE(p))" if conferences else "SRCTYPE(j)"
    # AFT means "after that day", hence one day earlier.
    info["query"] = (f"{query_with_context('TITLE-ABS-KEY')} AND {source_type} "
                     f"AND ORIG-LOAD-DATE AFT {since - timedelta(days=1):%Y%m%d}")
    start = 0
    while True:
        d = fetch_json("https://api.elsevier.com/content/search/scopus",
                       {"query": info["query"], "count": 25, "start": start},
                       elsevier_headers())["search-results"]
        info["hits"] = int(d.get("opensearch:totalResults") or 0)
        entries = [e for e in d.get("entry", []) if "error" not in e]
        for e in entries:
            link = next((l["@href"] for l in e.get("link", []) if l.get("@ref") == "scopus"), "")
            yield make_record(e.get("dc:title"), e.get("dc:creator"), e.get("prism:publicationName"),
                              e.get("prism:coverDate"), e.get("prism:doi"), link,
                              e.get("dc:description"), e.get("authkeywords"))
        start += 25
        if not entries or start >= info["hits"]:
            return
        time.sleep(0.3)


def wos(since, until, conferences, info):
    # modifiedTimeSpan also covers corrections to old records, hence the year filter.
    info["query"] = f"{query_with_context('TS=')} AND PY={since.year - 1}-{until.year + 1}"
    page = 1
    while True:
        d = fetch_json("https://api.clarivate.com/apis/wos-starter/v1/documents", {
            "db": "WOS", "q": info["query"], "limit": 50, "page": page,
            "modifiedTimeSpan": f"{since} {until}", "sortField": "LD+D"},
            {"X-ApiKey": api_key("WOS_API_KEY")})
        info["hits"] = int(d.get("metadata", {}).get("total") or 0)
        hits = d.get("hits") or []
        for h in hits:
            types = " ".join((h.get("types") or []) + (h.get("sourceTypes") or []))
            if not conferences and "Proceedings" in types:
                continue
            s = h.get("source") or {}
            yield make_record(h.get("title"),
                              "; ".join(a.get("displayName", "") for a in (h.get("names") or {}).get("authors") or []),
                              s.get("sourceTitle"),
                              f"{s.get('publishYear', '')} {s.get('publishMonth', '')}".strip(),
                              (h.get("identifiers") or {}).get("doi"), (h.get("links") or {}).get("record"),
                              "", "; ".join((h.get("keywords") or {}).get("authorKeywords") or []))
        if not hits or page * 50 >= info["hits"]:
            return
        page += 1
        time.sleep(1)


def sciencedirect(since, until, conferences, info):
    # The "title" field, because "qs" searches the full text and returns mostly noise.
    queries = split_queries(terms("strong") + terms("ambiguous"), 240)
    info["query"] = "title: " + " | ".join(queries)
    info["hits"] = 0
    for query in queries:
        offset = 0
        while True:
            d = fetch_json("https://api.elsevier.com/content/search/sciencedirect",
                           headers=elsevier_headers(),
                           body={"title": query, "loadedAfter": f"{since}T00:00:00Z",
                                 "display": {"offset": offset, "show": 100, "sortBy": "date"}})
            total = int(d.get("resultsFound") or 0)
            info["hits"] += total if offset == 0 else 0
            results = d.get("results") or []
            for a in results:
                yield make_record(a.get("title"), "; ".join(x.get("name", "") for x in a.get("authors") or []),
                                  a.get("sourceTitle"), a.get("publicationDate"), a.get("doi"), a.get("uri"))
            offset += 100
            if not results or offset >= min(total, 6000):
                break
            time.sleep(0.5)


def springer(since, until, conferences, info):
    info["query"] = (f"({join_or(terms('strong') + terms('ambiguous'))}) "
                     f"onlinedatefrom:{since} onlinedateto:{until}")
    start = 1
    while True:
        d = fetch_json("https://api.springernature.com/meta/v2/json", {
            "q": info["query"], "s": start, "p": 25, "api_key": api_key("SPRINGER_API_KEY")})
        info["hits"] = int((d.get("result") or [{}])[0].get("total") or 0)
        records = d.get("records") or []
        for r in records:
            content_type = r.get("contentType", "")
            if content_type != "Article" and not (conferences and "Conference" in content_type):
                continue
            links = r.get("url") or []
            yield make_record(r.get("title"), "; ".join(c.get("creator", "") for c in r.get("creators") or []),
                              r.get("publicationName"), r.get("onlineDate") or r.get("publicationDate"),
                              r.get("doi"), links[0].get("value", "") if links else "",
                              r.get("abstract"), r.get("keyword"))
        start += 25
        if not records or start > info["hits"]:
            return
        time.sleep(1)


def scholar(since, until, conferences, info):
    # Google Scholar has no API; SerpAPI is a paid intermediary with a free
    # quota. Results come newest first, without an exact date filter.
    queries = split_queries(terms("strong"), 200, 10)
    info["query"] = " | ".join(queries) + " (newest first)"
    info["hits"] = 0
    for query in queries:
        for page in range(MAX_SCHOLAR_PAGES):
            d = fetch_json("https://serpapi.com/search.json", {
                "engine": "google_scholar", "q": query, "as_ylo": since.year, "scisbd": 1,
                "as_sdt": 0, "num": 20, "start": page * 20, "api_key": api_key("SERPAPI_KEY")})
            if page == 0:
                info["hits"] += int((d.get("search_information") or {}).get("total_results") or 0)
            results = d.get("organic_results") or []
            for a in results:
                summary = a.get("publication_info", {}).get("summary", "").split(" - ")
                middle = summary[1] if len(summary) > 1 else ""
                year = re.search(r"\b(?:19|20)\d\d\b", middle)
                yield make_record(a.get("title"), summary[0], re.sub(r",?\s*(19|20)\d\d$", "", middle),
                                  year.group() if year else "", "", a.get("link"), a.get("snippet"))
            if len(results) < 20:
                break


def openalex(since, until, conferences, info):
    source_type = "journal|conference" if conferences else "journal"
    info["query"] = (f"title_and_abstract.search:{query_with_context('')},"
                     f"from_publication_date:{since},primary_location.source.type:{source_type}")
    params = {"filter": info["query"], "per_page": 200, "sort": "publication_date:desc",
              "select": "doi,title,authorships,primary_location,publication_date,abstract_inverted_index"}
    # Without a key OpenAlex allows page= up to 10,000 results; cursor= needs a key.
    if api_key("OPENALEX_API_KEY"):
        params.update(api_key=api_key("OPENALEX_API_KEY"), cursor="*")
    else:
        params["page"] = 1
    while True:
        d = fetch_json("https://api.openalex.org/works", params)
        info["hits"] = d["meta"]["count"]
        for a in d["results"]:
            location = a.get("primary_location") or {}
            # The abstract comes as {word: [positions]}.
            words = sorted((i, word) for word, positions in (a.get("abstract_inverted_index") or {}).items()
                           for i in positions)
            yield make_record(a.get("title"),
                              "; ".join((x.get("author") or {}).get("display_name") or ""
                                        for x in a.get("authorships") or []),
                              (location.get("source") or {}).get("display_name"), a.get("publication_date"),
                              a.get("doi"), location.get("landing_page_url"),
                              " ".join(word for _, word in words))
        if len(d["results"]) < 200:
            return
        if "cursor" in params:
            params["cursor"] = d["meta"].get("next_cursor")
            if not params["cursor"]:
                return
        elif params["page"] * 200 >= 10000:
            raise SourceError("without a key only the newest 10,000 results are available; "
                              "shorten the period or add OPENALEX_API_KEY")
        else:
            params["page"] += 1
        time.sleep(1.5)  # limit for complex queries: 1 per second


def read_ris(path):
    """Read a RIS export (Scopus, WoS, IEEE Xplore, ScienceDirect, Zotero...)."""
    fields, last = {}, None
    for line in path.read_text(encoding="utf-8-sig", errors="replace").splitlines():
        m = re.match(r"^([A-Z][A-Z0-9])  -(?: (.*))?$", line)
        if not m:
            if last and line.strip():  # continuation of a long field
                fields[last][-1] += " " + line.strip()
            continue
        tag, value = m[1], (m[2] or "").strip()
        if tag != "ER":
            fields.setdefault(tag, []).append(value)
            last = tag
            continue

        def first(*names):
            return next((fields[n][0] for n in names if fields.get(n)), "")
        yield make_record(first("TI", "T1"), "; ".join(fields.get("AU") or fields.get("A1") or []),
                          first("T2", "JO", "JF", "JA"), first("PY", "Y1", "DA").strip("/"), first("DO"),
                          first("UR"), first("AB", "N2"), "; ".join(fields.get("KW") or []),
                          source=first("DB") or path.stem)
        fields, last = {}, None


CROSSREF_PUBLISHERS = {"IEEE Xplore": "263", "ScienceDirect": "78", "SpringerLink": "297"}


def crossref(since, until, conferences, info, sources):
    """Fallback for publisher databases without a working API key."""
    names = {CROSSREF_PUBLISHERS[s]: s for s in sources}
    filters = [f"member:{m}" for m in names] + [f"from-created-date:{since}", "type:journal-article"]
    if conferences:
        filters.append("type:proceedings-article")
    term_list = terms("strong") + terms("ambiguous")
    info["query"] = "query.bibliographic: " + " | ".join(term_list) + f" [{','.join(filters)}]"
    info["hits"] = 0
    fields = "DOI,title,author,container-title,issued,created,abstract,member,URL"
    for term in term_list:
        offset, pattern = 0, build_pattern([term])
        while True:
            params = {"query.bibliographic": term, "filter": ",".join(filters),
                      "rows": 200, "offset": offset, "select": fields}
            if api_key("CROSSREF_MAILTO"):
                params["mailto"] = api_key("CROSSREF_MAILTO")
            d = fetch_json("https://api.crossref.org/works", params)["message"]
            matched = 0
            for a in d["items"]:
                r = make_record(" ".join(a.get("title") or []),
                                "; ".join(f"{x.get('family', '')}, {x.get('given', '')}".strip(", ")
                                          or x.get("name", "") for x in a.get("author") or []),
                                (a.get("container-title") or [""])[0], crossref_date(a), a.get("DOI"),
                                a.get("URL"), a.get("abstract"),
                                source=names.get(str(a.get("member")), "Crossref"))
                if pattern.search(f"{r['title']} {r['abstract']}"):
                    matched += 1
                    info["hits"] += 1
                    yield r
            offset += 200
            # Crossref matches any of the words and sorts by relevance: a whole
            # page without a match means that only noise is left.
            if not matched or offset >= min(d["total-results"], 10000):
                break
            time.sleep(1)
        time.sleep(1)


def crossref_date(a):
    parts = ((a.get("issued") or {}).get("date-parts") or [[None]])[0]
    if len(parts) < 2:  # year only: the DOI registration date is more precise
        parts = a["created"]["date-parts"][0]
    return "-".join(f"{p:02d}" for p in parts)


# name: (function, required key, whether the source itself checks the keywords in the
#        title/abstract - if so, records where we cannot see them are not rejected)
SOURCES = {
    "IEEE Xplore": (ieee, "IEEE_API_KEY", True),
    "Scopus": (scopus, "ELSEVIER_API_KEY", True),
    "Web of Science": (wos, "WOS_API_KEY", True),
    "ScienceDirect": (sciencedirect, "ELSEVIER_API_KEY", False),
    "SpringerLink": (springer, "SPRINGER_API_KEY", False),
    "Google Scholar": (scholar, "SERPAPI_KEY", False),
    "OpenAlex": (openalex, None, False),  # works without a key
}

# ------------------------------------------------------------ LOCAL DATABASE

COLUMNS = ["title", "authors", "journal", "date", "doi", "url", "abstract",
           "author_keywords", "matched_keywords", "relevance", "sources"]


def open_db():
    db = sqlite3.connect(DB_FILE)
    db.row_factory = sqlite3.Row
    db.executescript(f"""
        CREATE TABLE IF NOT EXISTS articles (
            id INTEGER PRIMARY KEY, {', '.join(c + ' TEXT' for c in COLUMNS)},
            title_key TEXT, added TEXT);
        CREATE UNIQUE INDEX IF NOT EXISTS i_doi ON articles(doi) WHERE doi <> '';
        CREATE INDEX IF NOT EXISTS i_title ON articles(title_key);
        CREATE TABLE IF NOT EXISTS state (key TEXT PRIMARY KEY, last_run TEXT);
    """)
    return db


def save_article(db, r, source, run):
    """Add an article or complete an existing one. Return True if it is new."""
    r["title_key"] = re.sub(r"\W+", "", r["title"].lower())
    old = None
    if r["doi"]:
        old = db.execute("SELECT * FROM articles WHERE doi = ?", (r["doi"],)).fetchone()
    if not old:  # merge equal titles only when the DOIs do not contradict each other
        old = db.execute("SELECT * FROM articles WHERE title_key = ? AND (doi = '' OR ? = '')",
                         (r["title_key"], r["doi"])).fetchone()
    if not old:
        fields = COLUMNS + ["title_key", "added"]
        r.update(sources=source, added=run)
        db.execute(f"INSERT INTO articles ({', '.join(fields)}) VALUES ({', '.join('?' * len(fields))})",
                   [r[f] for f in fields])
        return True
    changes = {f: r[f] for f in ("authors", "doi", "abstract", "author_keywords", "matched_keywords")
               if r[f] and not old[f]}
    if r["relevance"] == "certain" != old["relevance"]:
        changes["relevance"] = "certain"
    sources = "; ".join(dict.fromkeys(f"{old['sources']}; {source}".split("; ")))
    if sources != old["sources"]:
        changes["sources"] = sources
    if changes:
        db.execute(f"UPDATE articles SET {', '.join(k + ' = ?' for k in changes)} WHERE id = ?",
                   [*changes.values(), old["id"]])
    return False


def state_key(source, conferences):
    """Changing the keywords gives a new key, i.e. the search starts over."""
    digest = hashlib.sha256(json.dumps([KEYWORDS, CONTEXT, conferences]).encode())
    return f"{source}|{digest.hexdigest()[:12]}"


def last_run(db, key):
    row = db.execute("SELECT last_run FROM state WHERE key = ?", (key,)).fetchone()
    return date.fromisoformat(row[0]) if row else None


# -------------------------------------------------------------------- EXPORT


def export(db, name, condition="1", params=()):
    rows = db.execute(f"SELECT * FROM articles WHERE {condition} "
                      "ORDER BY relevance = 'certain' DESC, date DESC, title", params).fetchall()
    if not rows:
        return None
    RESULTS.mkdir(exist_ok=True)
    # utf-8-sig and semicolons: Excel with Polish settings opens the file correctly.
    with open(RESULTS / f"{name}.csv", "w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f, delimiter=";")
        w.writerow(COLUMNS + ["added"])
        for r in rows:  # apostrophe: Excel will not treat the text as a formula
            w.writerow([("'" + r[c]) if (r[c] or "")[:1] in ("=", "+", "-", "@") else r[c]
                        for c in COLUMNS + ["added"]])
    with open(RESULTS / f"{name}.ris", "w", encoding="utf-8") as f:
        for r in rows:
            year = re.search(r"\b(?:19|20)\d\d\b", r["date"] or "")
            fields = [("TY", "JOUR"), ("TI", r["title"])]
            fields += [("AU", a) for a in (r["authors"] or "").split("; ")]
            fields += [("JO", r["journal"]), ("PY", year.group() if year else ""), ("DO", r["doi"]),
                       ("UR", r["url"]), ("AB", r["abstract"])]
            fields += [("KW", k) for k in (r["author_keywords"] or "").split("; ")]
            fields += [("DB", r["sources"]), ("N1", f"Relevance: {r['relevance']}")]
            f.write("".join(f"{t}  - {v}\n" for t, v in fields if v) + "ER  - \n\n")
    return RESULTS / f"{name}.csv"


def append_log(row):
    """Search log: the queries and counts needed to describe the methodology."""
    RESULTS.mkdir(exist_ok=True)
    path = RESULTS / "search_log.csv"
    is_new = not path.exists()
    with open(path, "a", newline="", encoding="utf-8-sig" if is_new else "utf-8") as f:
        w = csv.DictWriter(f, row.keys(), delimiter=";")
        if is_new:
            w.writeheader()
        w.writerow(row)


# ---------------------------------------------------------------------- MAIN


def collect(function, *args):
    """Fetch records; on an error keep those that have already arrived."""
    info, records = {"query": "", "hits": 0}, []
    try:
        for r in function(*args[:3], info, *args[3:]):
            if len(records) >= MAX_RECORDS:
                return records, info, f"limit of {MAX_RECORDS} records reached"
            records.append(r)
    except SourceError as e:
        return records, info, str(e)
    except (KeyError, TypeError, ValueError, AttributeError, IndexError) as e:
        return records, info, f"unexpected response format ({type(e).__name__}: {e})"
    return records, info, ""


def process(db, label, result, since, today, run, state_keys, trusted):
    records, info, error = result
    matched = new = 0
    for r in records:
        if not r["title"] or FRONT_MATTER.search(r["title"]):
            continue
        text = f"{r['title']} {r['abstract']} {r['author_keywords']}"
        found, certain = match_keywords(text, r["journal"])
        if not found and (not trusted or EXCLUDE.search(text)):
            continue
        r["matched_keywords"] = ", ".join(found)
        r["relevance"] = "certain" if certain else "to check"
        matched += 1
        new += save_article(db, r, r.pop("source", label), run)
    if not error:
        for key in state_keys:
            previous = last_run(db, key)
            # Do not move the date forward if --since left a gap in the coverage.
            if previous is None or since <= previous:
                db.execute("INSERT OR REPLACE INTO state VALUES (?, ?)", (key, today.isoformat()))
    db.commit()
    append_log({"time": run, "source": label, "from": since, "to": today,
                "hits_in_source": info["hits"], "fetched": len(records),
                "matched": matched, "new": new, "status": error or "OK",
                "query": info["query"]})
    print(f"  {label:<16} {f'since {since}' if since else 'from file'}   matched: {matched:>5}   new: {new:>5}"
          + (f"\n    ! {error}" if error else ""))


def main():
    p = argparse.ArgumentParser(description="Monitor of new scientific articles (RF, antennas, 4G-6G, RIS).")
    p.add_argument("--since", type=date.fromisoformat, metavar="YYYY-MM-DD", help="search from this date")
    p.add_argument("--conferences", action="store_true", help="include conference papers")
    p.add_argument("--import", dest="files", nargs="+", type=Path, metavar="FILE.ris",
                   help="add results exported from a database's website (without searching)")
    p.add_argument("--export-all", action="store_true", help="export the whole database and exit")
    args = p.parse_args()

    load_env()
    now, today = datetime.now(), date.today()
    if args.since and args.since > today:
        p.error("the --since date is in the future")
    for path in args.files or []:
        if not path.is_file():
            p.error(f"file not found: {path}")
    db = open_db()
    stamp = f"{now:%Y-%m-%d_%H%M%S}"
    if args.export_all:
        print(export(db, f"all_{stamp}") or "The database is empty.")
        return 0
    run = f"{now:%Y-%m-%d %H:%M:%S}"

    def start_date(key, overlap=OVERLAP_DAYS):
        previous = last_run(db, key)
        return args.since or (previous - timedelta(days=overlap) if previous
                              else today - timedelta(days=FIRST_RUN_DAYS))

    active = {n: s for n, s in SOURCES.items() if not s[1] or api_key(s[1])}
    fallback = [n for n in CROSSREF_PUBLISHERS if n not in active]
    skipped = [n for n in SOURCES if n not in active and n not in fallback]
    if args.files:
        active, fallback, skipped = {}, [], []
    problems = False
    print("Importing..." if args.files else "Searching (this may take a few minutes)...")
    try:
        for path in args.files or []:
            result = list(read_ris(path)), {"query": f"import: {path.name}", "hits": 0}, ""
            if not result[0]:
                result = [], result[1], "no records; is this a RIS file?"
                problems = True
            result[1]["hits"] = len(result[0])
            process(db, path.stem, result, "", today, run, [], True)
        with ThreadPoolExecutor(max_workers=len(SOURCES)) as pool:
            tasks = {}
            for n, (function, _, trusted) in active.items():
                key = state_key(n, args.conferences)
                since = start_date(key, OPENALEX_OVERLAP_DAYS if n == "OpenAlex" else OVERLAP_DAYS)
                tasks[n] = (pool.submit(collect, function, since, today, args.conferences), since, key, trusted)
            for n, (task, since, key, trusted) in tasks.items():
                result = task.result()
                process(db, n, result, since, today, run, [key], trusted)
                if result[2]:
                    problems = True
                    if n in CROSSREF_PUBLISHERS:
                        fallback.append(n)
        if fallback:
            print(f"  Via Crossref: {', '.join(fallback)}")
            keys = [state_key(f"Crossref:{n}", args.conferences) for n in fallback]
            since = min(map(start_date, keys))
            result = collect(crossref, since, today, args.conferences, fallback)
            process(db, "Crossref", result, since, today, run, keys, False)
            problems = problems or bool(result[2])
    finally:  # also after Ctrl+C: whatever is in the database goes to the file
        csv_file = export(db, f"new_{stamp}", "added = ?", (run,))
        if skipped:
            print(f"  No key, use a manual export and --import: {', '.join(skipped)}")
        counts = dict(db.execute("SELECT relevance, COUNT(*) FROM articles WHERE added = ? GROUP BY relevance",
                                 (run,)).fetchall())
        print(f"\nNew articles: {sum(counts.values())} (certain: {counts.get('certain', 0)}, "
              f"to check: {counts.get('to check', 0)})")
        if csv_file:
            print(f"Saved: {csv_file}\n       {csv_file.with_suffix('.ris')}")
        db.close()
    return 1 if problems else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit("\nInterrupted.")
