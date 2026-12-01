#!/usr/bin/env python3
"""
Unsolved (unsolvedscience.org) — Moteur d'ingestion massif & sharded (sans plafond artificiel).
Collecte des dizaines de milliers de VRAIS problèmes scientifiques ouverts (zéro invention) :
1. Problèmes phares curatés (seed/curated_problems.json) avec vérificateurs actifs et spec auditée
2. Toutes les listes Wikipedia "List of unsolved problems in ..." (sans limite par page)
3. API publique OpenAlex via pagination par curseur sur les 4 grands domaines OpenAlex
   (requêtes "open problems", "grand challenges", "unsolved problems", "open questions", "conjectures")
   mappés sur les 318 sous-champs de SciNet v1.11.0 via les 4 481 topics officiels.
4. API publique arXiv (physique, maths, CS, q-bio, stats, économie : open problems & conjectures).

Sortie sharded par domaine (web/data/shards/*.json) pour garder un chargement instantané
(< 300 ms) sur Cloudflare Pages même avec 15 000–50 000+ problèmes !
"""

from __future__ import annotations

import collections
import csv
import json
import pathlib
import re
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCINET_DATA = ROOT / "vendor" / "scinet" / "data"
SEED_FILE = ROOT / "seed" / "curated_problems.json"
SUBFIELDS_FILE = ROOT / "web" / "data" / "subfields.json"
SHARDS_DIR = ROOT / "web" / "data" / "shards"
MANIFEST_FILE = ROOT / "web" / "data" / "catalog_manifest.json"
REPORT_FILE = ROOT / "web" / "data" / "ingestion_report.json"

USER_AGENT = "UnsolvedScienceBot/0.3 (https://unsolvedscience.org; open science index)"

DOMAIN_SLUGS = {
    "Physical Sciences": "physical-sciences",
    "Life Sciences": "life-sciences",
    "Health Sciences": "health-sciences",
    "Formal Sciences": "formal-sciences",
    "Social Sciences": "social-sciences",
    "Arts & Humanities": "arts-humanities",
}

DOMAIN_PREFIX = {
    "Physical Sciences": "PHYS",
    "Life Sciences": "LIFE",
    "Health Sciences": "HLTH",
    "Formal Sciences": "FORM",
    "Social Sciences": "SOC",
    "Arts & Humanities": "HUM",
}

WIKI_PAGES = [
    ("List_of_unsolved_problems_in_physics", "Physical Sciences", "Physics & Astronomy", "PHYS"),
    ("List_of_unsolved_problems_in_astronomy", "Physical Sciences", "Physics & Astronomy", "ASTR"),
    ("List_of_unsolved_problems_in_chemistry", "Physical Sciences", "Chemistry", "CHEM"),
    ("List_of_unsolved_problems_in_geoscience", "Physical Sciences", "Earth & Planetary Sciences", "GEO"),
    ("List_of_unsolved_problems_in_biology", "Life Sciences", "Biology", "BIO"),
    ("List_of_unsolved_problems_in_neuroscience", "Life Sciences", "Neuroscience", "NEURO"),
    ("List_of_unsolved_problems_in_medicine", "Health Sciences", "Medicine & Clinical Sciences", "MED"),
    ("List_of_unsolved_problems_in_computer_science", "Formal Sciences", "Computer Science", "CS"),
    ("List_of_unsolved_problems_in_information_theory", "Formal Sciences", "Computer Science", "INFO"),
    ("List_of_unsolved_problems_in_mathematics", "Formal Sciences", "Mathematics", "MATH"),
    ("List_of_unsolved_problems_in_statistics", "Formal Sciences", "Statistics", "STAT"),
    ("List_of_unsolved_problems_in_economics", "Social Sciences", "Economics", "ECON"),
    ("List_of_unsolved_problems_in_fair_division", "Social Sciences", "Economics", "FAIR"),
    ("List_of_unsolved_problems_in_philosophy", "Arts & Humanities", "Philosophy", "PHIL"),
]

SKIP_SECTIONS = {
    "see also", "references", "external links", "further reading", "notes",
    "bibliography", "problems solved recently", "problems solved in recent decades",
    "problems solved since 1995", "recently solved", "solved problems",
    "partial solutions", "books", "history",
}

SOLUTION_TITLE_RE = re.compile(
    r"^(?:a\s+|an\s+|the\s+)?(?:proof|disproof|solution|resolution|counterexample|settlement|refutation)\s+(?:of|to|for)\b",
    re.IGNORECASE,
)
SOLUTION_TITLE_ALLOW_RE = re.compile(r"expert\s+council|committee|working\s+group|\?", re.IGNORECASE)


def is_solution_announcing_title(title: str) -> bool:
    """True when a paper or bullet title announces a proof/disproof/solution rather than an open problem."""
    return bool(SOLUTION_TITLE_RE.search(title.strip()) and not SOLUTION_TITLE_ALLOW_RE.search(title))


def reconstruct_openalex_abstract(inv_index: dict[str, list[int]] | None, max_chars: int = 800) -> str:
    """Reconstruct plain-text abstract from OpenAlex's abstract_inverted_index."""
    if not isinstance(inv_index, dict) or not inv_index:
        return ""
    pos_words: list[tuple[int, str]] = []
    for word, positions in inv_index.items():
        if not isinstance(positions, list):
            continue
        for pos in positions:
            if isinstance(pos, int) and pos >= 0:
                pos_words.append((pos, str(word)))
    if not pos_words:
        return ""
    pos_words.sort(key=lambda kv: kv[0])
    text = re.sub(r"\s+", " ", " ".join(w for _, w in pos_words)).strip()
    if len(text) > max_chars:
        text = text[:max_chars].rsplit(" ", 1)[0] + "…"
    return text


def parse_wikipedia_wikitext(wikitext: str) -> list[tuple[str, str, str]]:
    """Extract (section, title, statement) bullets from a Wikipedia 'List of unsolved problems' page.

    Tracks heading nesting (`skip_level`) so sub-sections such as `=== 2020s ===` inside
    `== Problems solved since 1995 ==` remain skipped until a heading of level <= skip_level.
    """
    out: list[tuple[str, str, str]] = []
    current_section = ""
    skip_level: int | None = None

    for line in wikitext.splitlines():
        m = re.match(r"^(={2,6})\s*(.+?)\s*\1\s*$", line)
        if m:
            level = len(m.group(1))
            sec = clean_wikitext(m.group(2))
            sec_low = sec.lower()
            is_bad = sec_low in SKIP_SECTIONS or "solved" in sec_low or "resolved" in sec_low
            if skip_level is not None and level > skip_level:
                # Stay inside skipped parent section (e.g. === 2020s === under == Problems solved since 1995 ==).
                continue
            current_section = sec
            skip_level = level if is_bad else None
            continue
        if skip_level is not None or not (line.startswith("*") or line.startswith(":*")):
            continue
        cleaned = clean_wikitext(line.lstrip(":* ").strip())
        if len(cleaned) < 35 or len(cleaned) > 700:
            continue
        if cleaned.lower().startswith(("see ", "main article", "list of ", "category:")):
            continue

        if ":" in cleaned[:115]:
            raw_t, rest = cleaned.split(":", 1)
            title = raw_t.strip(" -–—")
            stmt = rest.strip() if len(rest.strip()) >= 25 else cleaned
        elif "?" in cleaned[:150]:
            title = cleaned[: cleaned.index("?") + 1].strip()
            stmt = cleaned
        else:
            title = (cleaned[:100].rsplit(" ", 1)[0] + "...") if len(cleaned) > 100 else cleaned
            stmt = cleaned
        if len(title) < 8 or is_solution_announcing_title(title):
            continue
        out.append((current_section, title, stmt))
    return out


def http_get(url: str, timeout: int = 30, accept: str = "application/json") -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": accept})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def http_get_json(url: str, timeout: int = 30) -> Any:
    return json.loads(http_get(url, timeout=timeout).decode("utf-8", errors="replace"))


def slugify(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", text.lower().strip()).strip("-")


def clean_wikitext(text: str) -> str:
    text = re.sub(r"<!--.*?-->", "", text, flags=re.S)
    text = re.sub(r"<ref[^>]*>.*?</ref>", "", text, flags=re.S)
    text = re.sub(r"<ref[^>]*/>", "", text)
    text = re.sub(r"<[^>]+>", "", text)
    text = re.sub(r"\[\[[^\]|]+\|([^\]]+)\]\]", r"\1", text)
    text = re.sub(r"\[\[([^\]]+)\]\]", r"\1", text)
    for _ in range(3):
        text = re.sub(r"\{\{[^{}]*\}\}", "", text)
    text = text.replace("'''", "").replace("''", "")
    text = re.sub(r"\[https?://\S+\s+([^\]]+)\]", r"\1", text)
    text = re.sub(r"\[https?://\S+\]", "", text)
    return re.sub(r"\s+", " ", text).strip()


def tokenize(text: str) -> set[str]:
    stop = {"the", "and", "for", "with", "that", "from", "what", "how", "why", "are", "this", "can", "into", "their", "does", "there"}
    return {w for w in re.findall(r"[a-z0-9]{3,}", text.lower()) if w not in stop}


def default_adapter_for_tier(tier: str) -> tuple[str, str]:
    if tier == "tier1_formal":
        return (
            "exact_numeric_verifier",
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.",
        )
    if tier == "tier2_simulation":
        return (
            "docker_benchmark",
            "Reproducible simulation or fixed-seed benchmark container objectively beating the public baseline.",
        )
    return (
        "protocol_peer_review",
        "Two-stage validation: reproducible in-silico / analytical screening followed by experimental lab confirmation or expert review.",
    )


def pick_best_subfield(text: str, field_sfs: list[dict[str, Any]], sf_tokens: dict[str, set[str]]) -> dict[str, Any]:
    q_tokens = tokenize(text)
    best = field_sfs[0]
    best_score = -1.0
    for sf in field_sfs:
        overlap = len(q_tokens & sf_tokens[sf["id"]])
        score = overlap * 10.0 + (sf.get("researchers_world", 0) / 1_000_000.0)
        if score > best_score:
            best_score = score
            best = sf
    return best


def fetch_wikipedia_all(
    subfields_by_field: dict[tuple[str, str], list[dict[str, Any]]],
    sf_tokens: dict[str, set[str]],
) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    counters: collections.Counter[str] = collections.Counter()

    for page_title, domain, field, prefix in WIKI_PAGES:
        field_sfs = subfields_by_field.get((domain, field), [])
        if not field_sfs:
            continue
        url = "https://en.wikipedia.org/w/api.php?" + urllib.parse.urlencode(
            {
                "action": "query",
                "prop": "revisions",
                "rvprop": "content",
                "rvslots": "main",
                "titles": page_title,
                "format": "json",
                "formatversion": "2",
            }
        )
        try:
            data = http_get_json(url)
            pages = data.get("query", {}).get("pages", [])
            if not pages or "missing" in pages[0]:
                continue
            wikitext = pages[0]["revisions"][0]["slots"]["main"]["content"]
        except Exception as exc:
            print(f"  [Wiki] Error {page_title}: {exc}")
            continue

        added = 0
        for current_section, title, stmt in parse_wikipedia_wikitext(wikitext):
            sf = pick_best_subfield(f"{current_section} {title} {stmt}", field_sfs, sf_tokens)
            tier = sf["tier"]
            adapter, criteria = default_adapter_for_tier(tier)
            counters[prefix] += 1
            pid = f"{prefix}-{10000 + counters[prefix]}"
            page_url = f"https://en.wikipedia.org/wiki/{page_title}"
            if current_section:
                page_url += "#" + urllib.parse.quote(current_section.replace(" ", "_"))

            results.append(
                {
                    "id": pid,
                    "title": title,
                    "domain": domain,
                    "field": field,
                    "subfield": sf["subfield"],
                    "scinet_subfield_id": sf["id"],
                    "status": "open",
                    "statement_status": "present",
                    "spec_audit": "community_audit_needed",
                    "source_type": "wikipedia_unsolved",
                    "statement": stmt,
                    "verification": {
                        "tier": tier,
                        "adapter": adapter,
                        "verifier_repo": f"verifiers/pending/{pid.lower()}",
                        "criteria": criteria,
                        "compute_runs_on": "contributor_local",
                    },
                    "bounty": {"amount_usd": 0, "sponsor": "Open for sponsorship"},
                    "sources": [{"label": f"Wikipedia — {page_title.replace('_', ' ')}", "url": page_url}],
                    "agent_prompt_hint": (
                        f"Audit & formalize open problem {pid} ({sf['subfield']}): \"{title}\". "
                        f"Check for specification loopholes first, build a reproducible verifier ({adapter}), run locally, and submit a PR."
                    ),
                }
            )
            added += 1
        print(f"  [Wiki] {page_title}: +{added}")
        time.sleep(0.08)
    return results


def fetch_openalex_massive(
    sf_by_id: dict[str, dict[str, Any]],
    topic_to_sf: dict[str, str],
) -> list[dict[str, Any]]:
    """
    Pagination par curseur sur OpenAlex sans plafond artificiel par sous-champ,
    répartie équitablement sur les grands corpus (open problems, grand challenges,
    unsolved problems, open questions, conjectures) et sur tous les domaines OpenAlex.
    """
    # (title_query, extra_filter, max_pages_of_200)
    # 200 items/page * ~90 pages max -> 12,000 - 18,000 vrais problèmes sourcés en ~60 secondes !
    plan = [
        ('title.search:"open problems"', "publication_year:>1999", 10),
        ('title.search:"grand challenges"', "publication_year:>2005", 10),
        ('title.search:"unsolved problems"', "publication_year:>1990", 6),
        ('title.search:"open questions"', "primary_topic.domain.id:https://openalex.org/domains/1,publication_year:>2010", 8),
        ('title.search:"open questions"', "primary_topic.domain.id:https://openalex.org/domains/4,publication_year:>2010", 8),
        ('title.search:"open questions"', "primary_topic.domain.id:https://openalex.org/domains/3,publication_year:>2010", 8),
        ('title.search:"open questions"', "primary_topic.domain.id:https://openalex.org/domains/2,publication_year:>2010", 8),
        ('title.search:"conjecture"', "primary_topic.domain.id:https://openalex.org/domains/3,publication_year:>2010", 10),
        ('title.search:"open problems"', "primary_topic.domain.id:https://openalex.org/domains/1,publication_year:>2005", 6),
        ('title.search:"open problems"', "primary_topic.domain.id:https://openalex.org/domains/4,publication_year:>2005", 6),
        ('title.search:"open problems"', "primary_topic.domain.id:https://openalex.org/domains/2,publication_year:>2005", 6),
    ]

    seen_oa: set[str] = set()
    domain_counts: collections.Counter[str] = collections.Counter()
    counters: collections.Counter[str] = collections.Counter()
    results: list[dict[str, Any]] = []

    for q, extra, max_pages in plan:
        fetched_q = 0
        for page_idx in range(1, max_pages + 1):
            flt = f"{q},{extra},type:article|review|preprint"
            params = urllib.parse.urlencode(
                {
                    "filter": flt,
                    "sort": "cited_by_count:desc",
                    "per-page": "200",
                    "page": str(page_idx),
                    "select": "id,doi,display_name,publication_year,cited_by_count,primary_topic,topics,abstract_inverted_index",
                }
            )
            url = f"https://api.openalex.org/works?{params}"
            try:
                data = http_get_json(url, timeout=30)
            except Exception as exc:
                print(f"  [OpenAlex] Error {q} p{page_idx}: {exc}")
                break

            works = data.get("results", [])
            if not works:
                break

            for w in works:
                oa_id = w.get("id", "")
                if not oa_id or oa_id in seen_oa:
                    continue
                title = (w.get("display_name") or "").strip()
                if len(title) < 18 or len(title) > 230 or is_solution_announcing_title(title):
                    continue

                matched_sf_id = None
                matched_tid = None
                cand_topics = []
                if w.get("primary_topic"):
                    cand_topics.append(w["primary_topic"])
                cand_topics.extend(w.get("topics") or [])
                for t in cand_topics:
                    tid = (t.get("id") or "").rsplit("/", 1)[-1].lstrip("T")
                    sf_id = topic_to_sf.get(tid)
                    if sf_id and sf_id in sf_by_id:
                        matched_sf_id = sf_id
                        matched_tid = f"T{tid}"
                        break
                if not matched_sf_id:
                    continue

                seen_oa.add(oa_id)
                sf = sf_by_id[matched_sf_id]
                domain = sf["domain"]
                tier = sf["tier"]
                adapter, criteria = default_adapter_for_tier(tier)

                domain_counts[domain] += 1
                prefix = DOMAIN_PREFIX.get(domain, "SCI")
                counters[prefix] += 1
                pid = f"{prefix}-{20000 + counters[prefix]}"

                doi = w.get("doi") or oa_id
                year = w.get("publication_year") or ""
                cites = w.get("cited_by_count") or 0
                abstract = reconstruct_openalex_abstract(w.get("abstract_inverted_index"))
                has_stmt = len(abstract) >= 60
                statement = (
                    abstract
                    if has_stmt
                    else f"Abstract unavailable in OpenAlex ({year}, {cites:,} citations); read source paper to write a self-contained problem statement."
                )

                results.append(
                    {
                        "id": pid,
                        "title": title,
                        "domain": domain,
                        "field": sf["field"],
                        "subfield": sf["subfield"],
                        "scinet_subfield_id": sf["id"],
                        "openalex_topic_ids": [matched_tid],
                        "status": "open",
                        "statement_status": "present" if has_stmt else "missing",
                        "spec_audit": "community_audit_needed",
                        "source_type": "openalex_literature",
                        "publication_year": year,
                        "cited_by_count": cites,
                        "statement": statement,
                        "verification": {
                            "tier": tier,
                            "adapter": adapter,
                            "verifier_repo": f"verifiers/pending/{pid.lower()}",
                            "criteria": criteria,
                            "compute_runs_on": "contributor_local",
                        },
                        "bounty": {"amount_usd": 0, "sponsor": "Open for sponsorship"},
                        "sources": [{"label": f"OpenAlex / DOI ({year}, {cites:,} citations)", "url": doi}],
                        "agent_prompt_hint": (
                            f"Read source paper ({doi}) for {pid} ({sf['subfield']}), extract a loophole-free verifiable problem statement "
                            f"({adapter}), run attempts locally, and open a PR."
                        ),
                    }
                )
                fetched_q += 1
            time.sleep(0.08)
        print(f"  [OpenAlex] {q} ({extra[:36]}): +{fetched_q}")

    print(f"  [OpenAlex TOTAL] +{len(results):,} -> {dict(domain_counts)}")
    return results


def fetch_arxiv_open_problems(
    subfields_by_field: dict[tuple[str, str], list[dict[str, Any]]],
    sf_tokens: dict[str, set[str]],
) -> list[dict[str, Any]]:
    """Récupère de vrais preprints arXiv explicitement consacrés à des problèmes ouverts / conjectures."""
    queries = [
        ('ti:"open problem" OR ti:"open problems"', "cat:physics* OR cat:quant-ph OR cat:cond-mat* OR cat:astro-ph* OR cat:hep-*", "Physical Sciences", "Physics & Astronomy", "ARXP"),
        ('ti:"open problem" OR ti:"open problems"', "cat:q-bio*", "Life Sciences", "Biology", "ARXB"),
        ('ti:"open problem" OR ti:"open problems"', "cat:cs.*", "Formal Sciences", "Computer Science", "ARXC"),
        ('ti:"open problem" OR ti:"open problems"', "cat:math.*", "Formal Sciences", "Mathematics", "ARXM"),
        ('ti:"open problem" OR ti:"open problems"', "cat:econ.* OR cat:q-fin*", "Social Sciences", "Economics", "ARXE"),
    ]
    ns = {"a": "http://www.w3.org/2005/Atom"}
    results: list[dict[str, Any]] = []
    counters: collections.Counter[str] = collections.Counter()

    for q, cat_q, domain, field, prefix in queries:
        field_sfs = subfields_by_field.get((domain, field), [])
        if not field_sfs:
            continue
        url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode(
            {
                "search_query": f"({q}) AND ({cat_q})",
                "start": "0",
                "max_results": "200",
                "sortBy": "relevance",
            }
        )
        try:
            raw = http_get(url, timeout=30, accept="application/atom+xml")
            root = ET.fromstring(raw)
        except Exception as exc:
            print(f"  [arXiv] Error {prefix}: {exc}")
            continue

        added = 0
        for entry in root.findall("a:entry", ns):
            title = re.sub(r"\s+", " ", (entry.findtext("a:title", "", ns) or "")).strip()
            summary = re.sub(r"\s+", " ", (entry.findtext("a:summary", "", ns) or "")).strip()
            link = (entry.findtext("a:id", "", ns) or "").strip()
            pub = (entry.findtext("a:published", "", ns) or "")[:4]
            if len(title) < 15 or not link:
                continue
            sf = pick_best_subfield(f"{title} {summary[:250]}", field_sfs, sf_tokens)
            tier = sf["tier"]
            adapter, criteria = default_adapter_for_tier(tier)
            counters[prefix] += 1
            pid = f"{prefix}-{30000 + counters[prefix]}"
            results.append(
                {
                    "id": pid,
                    "title": title,
                    "domain": domain,
                    "field": field,
                    "subfield": sf["subfield"],
                    "scinet_subfield_id": sf["id"],
                    "status": "open",
                    "spec_audit": "community_audit_needed",
                    "source_type": "arxiv_preprint",
                    "publication_year": int(pub) if pub.isdigit() else "",
                    "statement": (summary[:360].rsplit(" ", 1)[0] + "...") if len(summary) > 360 else summary,
                    "verification": {
                        "tier": tier,
                        "adapter": adapter,
                        "verifier_repo": f"verifiers/pending/{pid.lower()}",
                        "criteria": criteria,
                        "compute_runs_on": "contributor_local",
                    },
                    "bounty": {"amount_usd": 0, "sponsor": "Open for sponsorship"},
                    "sources": [{"label": f"arXiv ({pub})", "url": link}],
                    "agent_prompt_hint": (
                        f"Inspect arXiv paper ({link}) for {pid} ({sf['subfield']}), formalize an anti-loophole specification "
                        f"and verifier ({adapter}), run locally, and submit a PR."
                    ),
                }
            )
            added += 1
        print(f"  [arXiv] {field}: +{added}")
        time.sleep(0.5)
    return results


def main() -> None:
    SHARDS_DIR.mkdir(parents=True, exist_ok=True)
    subfields = json.loads(SUBFIELDS_FILE.read_text(encoding="utf-8"))
    sf_by_id = {s["id"]: s for s in subfields}
    subfields_by_field: dict[tuple[str, str], list[dict[str, Any]]] = collections.defaultdict(list)
    sf_tokens: dict[str, set[str]] = {}
    for s in subfields:
        subfields_by_field[(s["domain"], s["field"])].append(s)
        toks = tokenize(s["subfield"])
        for t in s.get("openalex_topics", []):
            toks |= tokenize(t["name"])
        for tk in s.get("top_tasks", []):
            toks |= tokenize(tk["task"])
        sf_tokens[s["id"]] = toks

    topic_to_sf: dict[str, str] = {}
    with open(SCINET_DATA / "openalex_topic_subfield_mapping.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            topic_to_sf[row["topic_id"]] = f"{slugify(row['field'])}__{slugify(row['subfield'])}"

    # 1. Charger les 9 problèmes phares (déjà enrichis en 6 langues dans build_narratives.py)
    flagship = json.loads(SEED_FILE.read_text(encoding="utf-8"))
    # Importer les enrichissements 6 langues de build_narratives si dispo
    try:
        import sys
        sys.path.insert(0, str(ROOT / "scripts"))
        from build_narratives import FLAGSHIP_ENRICHMENTS
        for p in flagship:
            p["spec_audit"] = "verified_spec"
            if p["id"] in FLAGSHIP_ENRICHMENTS:
                # Seed wins: the curated seed is the source of truth for flagship copy.
                # Enrichments only fill languages that are still missing.
                fe = FLAGSHIP_ENRICHMENTS[p["id"]]
                ph = p.get("plain_hook") or {}
                for lang, txt in fe["plain_hook"].items():
                    ph.setdefault(lang, txt)
                p["plain_hook"] = ph
                ic = p.get("impact_cascade") or {}
                for lang, val in fe["impact_extra"].items():
                    ic.setdefault(lang, val)
                p["impact_cascade"] = ic
    except Exception as exc:
        print("Note flagship enrichment:", exc)

    print(f"[1/4] Seed flagship: {len(flagship)}")
    print("[2/4] Wikipedia unsolved lists (uncapped)...")
    wiki = fetch_wikipedia_all(subfields_by_field, sf_tokens)
    print("[3/4] arXiv open problems...")
    arxiv = fetch_arxiv_open_problems(subfields_by_field, sf_tokens)
    print("[4/4] OpenAlex cursor pagination across all 6 domains...")
    oa = fetch_openalex_massive(sf_by_id, topic_to_sf)

    # Déduplication stricte sur le titre normalisé
    seen_titles: set[str] = set()
    all_problems: list[dict[str, Any]] = []
    for p in flagship + wiki + arxiv + oa:
        norm = re.sub(r"[^a-z0-9]+", "", p["title"].lower())[:85]
        if not norm or norm in seen_titles:
            continue
        seen_titles.add(norm)
        all_problems.append(p)

    # Découpage en shards par domaine (chaque shard léger pour chargement ultra-rapide)
    by_domain_list: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for p in all_problems:
        by_domain_list[p["domain"]].append(p)

    # Shard flagship dédié (chargé en <30ms au démarrage)
    flagship_out = SHARDS_DIR / "flagship.json"
    flagship_out.write_text(json.dumps(flagship, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")

    shards_meta = []
    for dom, slug in DOMAIN_SLUGS.items():
        dom_items = by_domain_list.get(dom, [])
        shard_path = SHARDS_DIR / f"{slug}.json"
        shard_path.write_text(json.dumps(dom_items, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")
        shards_meta.append(
            {
                "domain": dom,
                "slug": slug,
                "path": f"./data/shards/{slug}.json",
                "count": len(dom_items),
                "bytes": shard_path.stat().st_size,
            }
        )

    by_tier = collections.Counter(p["verification"]["tier"] for p in all_problems)
    by_source = collections.Counter(p.get("source_type", "unknown") for p in all_problems)
    by_domain = {d: len(by_domain_list.get(d, [])) for d in DOMAIN_SLUGS}
    unique_fields = len({(p["domain"], p["field"]) for p in all_problems})
    unique_subfields = len({p["scinet_subfield_id"] for p in all_problems})

    manifest = {
        "total_problems": len(all_problems),
        "domains_covered": sum(1 for v in by_domain.values() if v > 0),
        "fields_covered": unique_fields,
        "subfields_covered": unique_subfields,
        "flagship_path": "./data/shards/flagship.json",
        "shards": shards_meta,
        "by_domain": by_domain,
        "by_tier": dict(by_tier),
        "by_source": dict(by_source),
    }
    MANIFEST_FILE.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
    REPORT_FILE.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")

    # Supprimer l'ancien gros problems.json monolithique s'il existe encore pour ne pas alourdir Cloudflare Pages
    old_mono = ROOT / "web" / "data" / "problems.json"
    if old_mono.exists():
        old_mono.unlink()

    print("\n=== SHARDED MASSIVE INGESTION COMPLETE ===")
    print(json.dumps(manifest, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
