#!/usr/bin/env python3
"""Deterministic multi-tier credibility ranking engine for Unsolved Science.

Tiers are ALWAYS computed from verifiable evidence, never self-declared:
  T0 Claimed                (0.0x) - unverified solution claim
  T1 Machine-verified       (1.0x) - passes Lean 4 or registered machine verifier
  T2 Documented             (1.5x) - T1 + write-up (.md/.pdf) passing automated checklist & no overclaims
  T3 Attributed             (2.0x) - T2 + valid ORCID iD (ISO 7064 Mod 11-2 checksum + read-only lookup)
  T4 Independently reviewed (3.0x) - T3 + approved independent review from web/data/reviewers.json (not author)
  T5 Published              (4.0x) - T4 + verified DOI (Zenodo registry or doi.org/Crossref resolving & matching)

Multipliers live in ONE config file: web/data/tiers.json.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from typing import Any, Callable

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEB_DATA = ROOT / "web" / "data"
TIERS_PATH = WEB_DATA / "tiers.json"
REVIEWERS_PATH = WEB_DATA / "reviewers.json"
STATEMENT_REVIEWS_PATH = WEB_DATA / "statement_reviews.json"
DOIS_PATH = WEB_DATA / "dois.json"

sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

ORCID_RE = re.compile(r"^[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]$")
DOI_RE = re.compile(r"^10\.[0-9]{4,9}/[-._;()/:A-Za-z0-9]+$")
FAKE_DOI_PREFIXES = ("10.0000/", "10.1234/", "10.9999/", "10.5555/fake", "10.5555/test")

DEFAULT_TIERS: list[dict[str, Any]] = [
    {"id": "T0", "rank": 0, "label": "Claimed", "multiplier": 0.0},
    {"id": "T1", "rank": 1, "label": "Machine-verified", "multiplier": 1.0},
    {"id": "T2", "rank": 2, "label": "Documented", "multiplier": 1.5},
    {"id": "T3", "rank": 3, "label": "Attributed", "multiplier": 2.0},
    {"id": "T4", "rank": 4, "label": "Independently reviewed", "multiplier": 3.0},
    {"id": "T5", "rank": 5, "label": "Published", "multiplier": 4.0},
]

# Automated T2 write-up checklist patterns
CHECKLIST_PATTERNS: dict[str, re.Pattern[str]] = {
    "statement": re.compile(r"\b(?:statement|problem\s+statement|conjecture|theorem\s+statement|goal|question)\b", re.I),
    "method": re.compile(r"\b(?:method|methodology|approach|proof\s+strategy|proof\s+sketch|construction|algorithm|derivation)\b", re.I),
    "limitations": re.compile(r"\b(?:limitation|limitations|caveat|caveats|scope|assumptions?|special\s+case|does\s+not\s+prove|partial)\b", re.I),
    "reproduction": re.compile(r"(?:```|python3?\s+|lake\s+|lean_check|unsolved\.py|reproduc(?:e|tion|ibility)\s+(?:command|steps|instructions))", re.I),
    "references": re.compile(r"(?:\b(?:references?|bibliography)\b|arxiv:\d|doi:|10\.\d{4,9}/|https?://|\[\d+\])", re.I),
}

# Overclaim phrases disallowed when the verified scope is partial/milestone/known/benchmark
OVERCLAIM_RE = re.compile(
    r"\b(?:completely\s+solves?|fully\s+solves?|full\s+solution\s+to|completely\s+resolves?|"
    r"we\s+(?:have\s+)?proven?\s+the\s+(?:full|entire|complete)\s+(?:conjecture|problem|theorem)|"
    r"problem\s+is\s+(?:now\s+)?(?:completely\s+)?solved|settles?\s+the\s+entire\s+(?:open\s+)?problem)\b",
    re.I,
)

APPROVED_REVIEW_VERDICTS = frozenset({"faithful", "faithful_partial", "approved", "independent", "confirmed", "verified"})
DISPUTED_REVIEW_VERDICTS = frozenset({"disputed", "not_faithful", "trivialized", "overstated", "mismatched", "vacuous"})
PARTIAL_OR_NONFULL_TRIAGE = frozenset(
    {"supporting_lemmas", "partial_progress", "dev_set_benchmark", "formalized_known_result", "claimed_unverified", "retracted"}
)


def load_tier_config(path: pathlib.Path | None = None) -> dict[str, dict[str, Any]]:
    """Load tier definitions and multipliers from web/data/tiers.json."""
    target = path or TIERS_PATH
    items = DEFAULT_TIERS
    if target.is_file():
        try:
            raw = json.loads(target.read_text(encoding="utf-8"))
            if isinstance(raw, dict) and isinstance(raw.get("tiers"), list):
                items = raw["tiers"]
        except (OSError, json.JSONDecodeError):
            items = DEFAULT_TIERS
    return {str(t["id"]): dict(t) for t in items if isinstance(t, dict) and t.get("id")}


def load_registered_reviewers(path: pathlib.Path | None = None) -> frozenset[str]:
    """Load lowercase handles of registered independent reviewers from web/data/reviewers.json."""
    target = path or REVIEWERS_PATH
    if not target.is_file():
        return frozenset()
    try:
        raw = json.loads(target.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return frozenset()
    rows = raw.get("reviewers") if isinstance(raw, dict) else raw
    if not isinstance(rows, list):
        return frozenset()
    out: set[str] = set()
    for row in rows:
        if isinstance(row, str) and row.strip():
            out.add(row.strip().lower())
        elif isinstance(row, dict):
            h = str(row.get("handle") or row.get("github_handle") or "").strip().lower()
            if h:
                out.add(h)
    return frozenset(out)


def load_statement_reviews_map(path: pathlib.Path | None = None) -> dict[str, list[dict[str, Any]]]:
    """Load statement reviews grouped by normalized submission_path."""
    target = path or STATEMENT_REVIEWS_PATH
    if not target.is_file():
        return {}
    try:
        raw = json.loads(target.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}
    rows = raw.get("reviews") if isinstance(raw, dict) else raw
    if not isinstance(rows, list):
        return {}
    out: dict[str, list[dict[str, Any]]] = {}
    for row in rows:
        if not isinstance(row, dict):
            continue
        sp = str(row.get("submission_path") or "").strip().replace("\\", "/")
        if sp:
            out.setdefault(sp, []).append(row)
    return out


def load_known_dois(path: pathlib.Path | None = None) -> dict[str, str]:
    """Map normalized submission_path -> verified DOI from web/data/dois.json."""
    target = path or DOIS_PATH
    if not target.is_file():
        return {}
    try:
        raw = json.loads(target.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}
    entries = raw.get("entries") if isinstance(raw, dict) else raw
    out: dict[str, str] = {}
    if isinstance(entries, dict):
        for k, v in entries.items():
            doi = v.get("doi") if isinstance(v, dict) else (v if isinstance(v, str) else "")
            if doi:
                out[str(k).replace("\\", "/")] = str(doi).strip()
    elif isinstance(entries, list):
        for item in entries:
            if isinstance(item, dict) and item.get("submission_path") and item.get("doi"):
                out[str(item["submission_path"]).replace("\\", "/")] = str(item["doi"]).strip()
    return out


# --------------------------------------------------------------------------- ORCID (T3)
def validate_orcid_checksum(orcid: str) -> bool:
    """Validate ORCID iD format and ISO 7064 Mod 11-2 check digit."""
    s = str(orcid or "").strip()
    if not ORCID_RE.match(s):
        return False
    digits = s.replace("-", "")
    total = 0
    for ch in digits[:-1]:
        total = (total + int(ch)) * 2
    remainder = total % 11
    result = (12 - remainder) % 11
    expected = "X" if result == 10 else str(result)
    return digits[-1] == expected


def _default_http_get(url: str, accept: str = "application/json", timeout: int = 10) -> tuple[int, str]:
    req = urllib.request.Request(
        url,
        headers={"Accept": accept, "User-Agent": "unsolved-science-tiers/1.0"},
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return int(resp.status), resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as exc:
        return int(exc.code), exc.read().decode("utf-8", errors="replace")


def check_orcid(
    orcid: str | None,
    *,
    offline: bool = True,
    cache: dict[str, tuple[bool, str]] | None = None,
    fetcher: Callable[[str, str], tuple[int, str]] | None = None,
) -> tuple[bool, str]:
    """Validate ORCID format, ISO 7064 Mod 11-2 checksum, and optional public ORCID API lookup."""
    s = str(orcid or "").strip()
    if not s:
        return False, "no ORCID provided"
    if not validate_orcid_checksum(s):
        return False, f"invalid ORCID format or checksum: {s}"
    if offline:
        return True, "ORCID format and ISO 7064 Mod 11-2 checksum valid (offline)"

    if cache is not None and s in cache:
        return cache[s]

    http_get = fetcher or (lambda u, a: _default_http_get(u, accept=a))
    url = f"https://pub.orcid.org/v3.0/{urllib.parse.quote(s)}/record"
    try:
        status, _body = http_get(url, "application/json")
    except Exception:
        res = (True, "ORCID checksum valid (API unreachable; skipped gracefully)")
    else:
        if status == 200:
            res = (True, "ORCID verified via pub.orcid.org")
        elif status == 404:
            res = (False, f"ORCID {s} not found on pub.orcid.org")
        elif status == 429 or status >= 500:
            res = (True, f"ORCID checksum valid (API HTTP {status}; skipped gracefully)")
        else:
            res = (False, f"ORCID lookup rejected (HTTP {status})")
    if cache is not None:
        cache[s] = res
    return res


# --------------------------------------------------------------------------- Paper write-up (T2)
def _read_writeup_text(path: pathlib.Path) -> str:
    if path.suffix.lower() == ".pdf":
        raw = path.read_bytes()
        # Extract printable text segments from PDF without external dependencies
        return " ".join(re.findall(rb"[A-Za-z0-9_.,:;()\[\]/@#\-+='\"` ]{6,}", raw)).decode("ascii", errors="ignore")
    return path.read_text(encoding="utf-8", errors="replace")


def resolve_paper_path(sub_path: pathlib.Path, data: dict[str, Any]) -> pathlib.Path | None:
    """Resolve optional `paper` write-up inside the submission folder's artifacts/."""
    rel = str(data.get("paper") or "").strip()
    if not rel:
        return None
    target = (sub_path.parent / rel).resolve()
    try:
        target.relative_to(sub_path.parent.resolve())
    except ValueError:
        return None
    if not target.is_file() or target.suffix.lower() not in {".md", ".markdown", ".pdf"}:
        return None
    return target


def check_paper_checklist(
    paper_path: pathlib.Path | None,
    *,
    allow_full_solved_claim: bool,
) -> tuple[bool, dict[str, bool], list[str]]:
    """Run automated T2 write-up checklist (statement, method, limitations, reproduction, references, no overclaims)."""
    checks = {k: False for k in CHECKLIST_PATTERNS}
    checks["no_overclaim"] = True
    reasons: list[str] = []

    if paper_path is None or not paper_path.is_file():
        return False, checks, ["no paper write-up attached"]

    text = _read_writeup_text(paper_path)
    if len(text.strip()) < 120:
        return False, checks, ["write-up is too short (< 120 characters)"]

    for key, pattern in CHECKLIST_PATTERNS.items():
        if pattern.search(text):
            checks[key] = True
        else:
            reasons.append(f"write-up missing required section/signal: {key}")

    if not allow_full_solved_claim and OVERCLAIM_RE.search(text):
        checks["no_overclaim"] = False
        reasons.append("write-up overclaims full solution/proof beyond the verified scope")

    ok = all(checks.values())
    return ok, checks, reasons


# --------------------------------------------------------------------------- Independent review (T4)
def check_independent_review(
    sub_rel: str,
    submitter_handle: str,
    reviews_by_path: dict[str, list[dict[str, Any]]],
    registered_reviewers: frozenset[str],
) -> tuple[bool, str]:
    """Require at least one approved review from web/data/reviewers.json (never the submitter)."""
    submitter = str(submitter_handle or "").strip().lower()
    approved_by: list[str] = []
    for rec in reviews_by_path.get(sub_rel, []):
        reviewer = str(rec.get("reviewer") or "").strip().lower()
        if not reviewer:
            continue
        if submitter and reviewer == submitter:
            continue  # Self-review is strictly ignored.
        verdict = str(rec.get("status") or rec.get("verdict") or "").strip().lower()
        if verdict in DISPUTED_REVIEW_VERDICTS:
            return False, f"disputed by independent reviewer @{reviewer}"
        if verdict in APPROVED_REVIEW_VERDICTS:
            if reviewer in registered_reviewers:
                approved_by.append(reviewer)
    if approved_by:
        return True, f"approved by registered reviewer(s): {', '.join(sorted(set(approved_by)))}"
    return False, "no approved review from a registered independent reviewer"


# --------------------------------------------------------------------------- DOI verification (T5)
def _tokenize(text: str) -> set[str]:
    stop = {"the", "and", "for", "with", "from", "that", "this", "into", "over", "under", "about", "using"}
    return {w for w in re.findall(r"[a-z0-9]{4,}", str(text or "").lower()) if w not in stop}


def check_doi(
    doi: str | None,
    *,
    expected_title: str = "",
    expected_author: str = "",
    registry_doi: str | None = None,
    offline: bool = True,
    cache: dict[str, tuple[bool, str]] | None = None,
    fetcher: Callable[[str, str], tuple[int, str]] | None = None,
) -> tuple[bool, str]:
    """Verify DOI format and resolution via Zenodo registry or doi.org/Crossref (read-only, cached)."""
    s = str(doi or registry_doi or "").strip()
    if not s:
        return False, "no DOI provided"
    if not DOI_RE.match(s) or any(s.lower().startswith(p) for p in FAKE_DOI_PREFIXES):
        return False, f"invalid or placeholder DOI: {s}"

    # Repo-minted Zenodo DOI in web/data/dois.json is already verified.
    if registry_doi and s.lower() == registry_doi.lower() and offline:
        return True, f"verified DOI from repo registry: {s}"

    if offline:
        return False, "unregistered DOI cannot be resolved in offline mode"

    cache_key = f"{s.lower()}|{expected_title.lower()[:40]}|{expected_author.lower()}"
    if cache is not None and cache_key in cache:
        return cache[cache_key]

    http_get = fetcher or (lambda u, a: _default_http_get(u, accept=a))
    url = f"https://doi.org/{urllib.parse.quote(s, safe='/')}"
    try:
        status, body = http_get(url, "application/vnd.citationstyles.csl+json")
    except Exception:
        res = (False, "DOI lookup failed (network unreachable)")
    else:
        if status == 404 or status == 400:
            res = (False, f"DOI {s} does not resolve (HTTP {status})")
        elif status == 429 or status >= 500:
            res = (False, f"DOI lookup rate-limited/unavailable (HTTP {status})")
        elif status == 200:
            try:
                meta = json.loads(body)
            except json.JSONDecodeError:
                res = (False, "DOI response is not valid CSL JSON")
            else:
                meta_title = str(meta.get("title") or "")
                authors_raw = meta.get("author") or []
                author_blob = " ".join(
                    f"{a.get('given', '')} {a.get('family', '')} {a.get('literal', '')}"
                    for a in authors_raw
                    if isinstance(a, dict)
                )
                title_ok = bool(_tokenize(expected_title) & _tokenize(meta_title)) if expected_title else True
                author_ok = bool(expected_author and expected_author.lower() in author_blob.lower()) if expected_author else False
                if title_ok or author_ok:
                    res = (True, f"DOI {s} resolved via doi.org and matched metadata")
                else:
                    res = (False, f"DOI {s} resolved but title/author did not match submission")
        else:
            res = (False, f"DOI lookup returned HTTP {status}")

    if cache is not None:
        cache[cache_key] = res
    return res


# --------------------------------------------------------------------------- Main tier computation
def compute_submission_tier(
    sub_path: pathlib.Path,
    data: dict[str, Any],
    *,
    kind: str | None,
    problem_title: str = "",
    tiers_cfg: dict[str, dict[str, Any]] | None = None,
    reviews_by_path: dict[str, list[dict[str, Any]]] | None = None,
    registered_reviewers: frozenset[str] | None = None,
    known_dois: dict[str, str] | None = None,
    offline: bool = True,
    orcid_cache: dict[str, tuple[bool, str]] | None = None,
    doi_cache: dict[str, tuple[bool, str]] | None = None,
    fetcher: Callable[[str, str], tuple[int, str]] | None = None,
) -> dict[str, Any]:
    """Compute canonical credibility tier (T0..T5) for one submission."""
    cfg = tiers_cfg or load_tier_config()
    try:
        sub_rel = sub_path.resolve().relative_to(ROOT.resolve()).as_posix()
    except ValueError:
        sub_rel = sub_path.as_posix()

    ctype = data.get("contribution_type")
    is_machine_checked = kind in ("lean4", "machine")

    def _pack(tid: str, checks: dict[str, Any], reasons: list[str]) -> dict[str, Any]:
        meta = cfg.get(tid) or next(t for t in DEFAULT_TIERS if t["id"] == tid)
        return {
            "tier": tid,
            "rank": int(meta["rank"]),
            "label": str(meta["label"]),
            "multiplier": float(meta["multiplier"]),
            "checks": checks,
            "reasons": reasons,
        }

    # T0: unverified solution claim (or retracted) -> 0 points
    triage_status = str(((data.get("triage") or {}) if isinstance(data.get("triage"), dict) else {}).get("status") or "")
    if not is_machine_checked:
        if ctype == "solution":
            return _pack("T0", {"machine_verified": False}, ["not backed by a passing machine check"])
        # Non-solution community contributions (spec_audit, dead_end, reduction, wet_lab, etc.) keep base 1.0x
        return _pack("T1", {"machine_verified": False, "base_contribution": True}, ["standard non-solution contribution"])

    # Hard constraint: never retro-lower anyone below T1 once machine-verified.
    checks: dict[str, Any] = {"machine_verified": True}
    reasons: list[str] = [f"machine-verified ({kind})"]

    # T2: Documented write-up passing automated checklist + no overclaims
    allow_full = ctype == "solution" and triage_status not in PARTIAL_OR_NONFULL_TRIAGE
    paper_path = resolve_paper_path(sub_path, data)
    t2_ok, paper_checks, paper_reasons = check_paper_checklist(paper_path, allow_full_solved_claim=allow_full)
    checks["documented"] = t2_ok
    checks["paper_checklist"] = paper_checks
    if not t2_ok:
        return _pack("T1", checks, reasons + paper_reasons)
    reasons.append("write-up passed automated T2 checklist")

    # T3: Attributed ORCID
    t3_ok, orcid_msg = check_orcid(data.get("orcid"), offline=offline, cache=orcid_cache, fetcher=fetcher)
    checks["attributed_orcid"] = t3_ok
    if not t3_ok:
        return _pack("T2", checks, reasons + [orcid_msg])
    reasons.append(orcid_msg)

    # T4: Independently reviewed by a registered reviewer (not the author)
    reviews_map = load_statement_reviews_map() if reviews_by_path is None else reviews_by_path
    reg_revs = load_registered_reviewers() if registered_reviewers is None else registered_reviewers
    submitter = str(data.get("github_handle") or "").strip()
    t4_ok, rev_msg = check_independent_review(sub_rel, submitter, reviews_map, reg_revs)
    checks["independently_reviewed"] = t4_ok
    if not t4_ok:
        return _pack("T3", checks, reasons + [rev_msg])
    reasons.append(rev_msg)

    # T5: Published DOI resolving via doi.org/Crossref (or repo Zenodo registry)
    dois_map = load_known_dois() if known_dois is None else known_dois
    reg_doi = dois_map.get(sub_rel)
    expected_title = f"{problem_title} {data.get('summary') or ''}".strip()
    t5_ok, doi_msg = check_doi(
        data.get("doi"),
        expected_title=expected_title,
        expected_author=submitter,
        registry_doi=reg_doi,
        offline=offline,
        cache=doi_cache,
        fetcher=fetcher,
    )
    checks["published_doi"] = t5_ok
    if not t5_ok:
        return _pack("T4", checks, reasons + [doi_msg])
    reasons.append(doi_msg)

    return _pack("T5", checks, reasons)


def main() -> int:
    ap = argparse.ArgumentParser(description="Compute multi-tier credibility rankings for all /verified entries.")
    ap.add_argument("--offline", action="store_true", help="Skip live ORCID/doi.org HTTP requests")
    ap.add_argument("--summary", action="store_true", help="Print tier distribution summary only")
    args = ap.parse_args()

    import build_community as bc  # noqa: E402

    tiers_cfg = load_tier_config()
    reviews_map = load_statement_reviews_map()
    reg_revs = load_registered_reviewers()
    known_dois = load_known_dois()
    orcid_cache: dict[str, tuple[bool, str]] = {}
    doi_cache: dict[str, tuple[bool, str]] = {}

    showcase = bc.verified_showcase()
    counts: Counter[str] = Counter()
    results: list[dict[str, Any]] = []
    for entry in showcase["entries"]:
        sub_path = ROOT / entry["submission_path"]
        try:
            data = json.loads(sub_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        info = compute_submission_tier(
            sub_path,
            data,
            kind=entry["kind"],
            problem_title=entry.get("title", ""),
            tiers_cfg=tiers_cfg,
            reviews_by_path=reviews_map,
            registered_reviewers=reg_revs,
            known_dois=known_dois,
            offline=args.offline,
            orcid_cache=orcid_cache,
            doi_cache=doi_cache,
        )
        counts[info["tier"]] += 1
        results.append({"submission_path": entry["submission_path"], "problem_id": entry["problem_id"], **info})

    dist = {f"T{i}": counts.get(f"T{i}", 0) for i in range(6)}
    if args.summary:
        print(f"Computed credibility tiers for {len(results)} /verified entries: {dist}")
    else:
        print(json.dumps({"counts": dist, "entries": results}, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
