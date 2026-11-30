#!/usr/bin/env python3
"""Validate community problem proposals, dedupe them against the catalog, and open a review PR.

Triggered by `.github/workflows/propose-problem.yml` on issues labeled `new-problem`.
Nothing is auto-merged: the PR only touches `web/data/` (outside `submissions/`).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass, field
from difflib import SequenceMatcher
from pathlib import Path
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_REPO = os.environ.get("GITHUB_REPOSITORY", "Okidoki9903/unsolved-science")
API_ROOT = "https://api.github.com"
MARKER = "<!-- unsolved-propose-problem -->"
BRANCH_PREFIX = "propose-problem/issue-"
GIT_AUTHOR_NAME = "Unsolved Maintainer"
GIT_AUTHOR_EMAIL = "maintainers@unsolved.science"
COMMUNITY_ID_BASE = 50000
SOURCE_TYPE = "community_proposal"
NEW_PROBLEM_LABEL = "new-problem"
DUPLICATE_LABEL = "duplicate-candidate"
SUGGEST_FORM_URL = (
    "https://github.com/Okidoki9903/unsolved-science/issues/new?template=propose-problem.yml"
)

DOMAINS = [
    "Arts & Humanities",
    "Formal Sciences",
    "Health Sciences",
    "Life Sciences",
    "Physical Sciences",
    "Social Sciences",
]

DOMAIN_PREFIX = {
    "Physical Sciences": "PHYS",
    "Life Sciences": "LIFE",
    "Health Sciences": "HLTH",
    "Formal Sciences": "FORM",
    "Social Sciences": "SOC",
    "Arts & Humanities": "HUM",
}

DOMAIN_DEFAULT_FIELD = {
    "Physical Sciences": "Physics & Astronomy",
    "Life Sciences": "Biology",
    "Health Sciences": "Medicine & Clinical Sciences",
    "Formal Sciences": "Mathematics",
    "Social Sciences": "Sociology",
    "Arts & Humanities": "Philosophy",
}

TIER_OPTIONS = {
    "lean 4 / formal proof": "lean4",
    "lean 4": "lean4",
    "formal proof": "lean4",
    "tier1_formal": "lean4",
    "code / computational verifier": "code",
    "code": "code",
    "computational verifier": "code",
    "tier2_simulation": "code",
    "hybrid / wet lab": "hybrid",
    "hybrid": "hybrid",
    "wet lab": "hybrid",
    "tier3_hybrid_lab": "hybrid",
}

TIER_SPEC = {
    "lean4": {
        "tier": "tier1_formal",
        "adapter": "lean4",
        "criteria": (
            "Formal proof in Lean 4 (no sorry / admit / axiom; only standard axioms) "
            "or an exact algebraic/numeric certificate, submitted via reproducible PR."
        ),
    },
    "code": {
        "tier": "tier2_simulation",
        "adapter": "python_simulator",
        "criteria": (
            "Reproducible code or fixed-seed computational verifier that objectively "
            "establishes the claimed result against a public baseline or explicit criterion."
        ),
    },
    "hybrid": {
        "tier": "tier3_hybrid_lab",
        "adapter": "protocol_peer_review",
        "criteria": (
            "In-silico or protocol package plus a documented lab / peer-review path "
            "that would confirm the result; machine checks are a filter, not a final proof."
        ),
    },
}

FORM_FIELD_ALIASES = {
    "problem title": "title",
    "title": "title",
    "domain": "domain",
    "field": "field",
    "subfield": "subfield",
    "exact problem statement": "statement",
    "problem statement": "statement",
    "statement": "statement",
    "verification tier": "verification_tier",
    "verification": "verification_tier",
    "authoritative source": "source",
    "source": "source",
    "optional notes / known partial progress": "notes",
    "optional notes": "notes",
    "known partial progress": "notes",
    "notes": "notes",
}

EMPTY_FIELD_VALUES = {"", "_no response_", "n/a", "na", "none", "null"}
STOPWORDS = frozenset(
    {
        "a", "an", "and", "as", "at", "by", "for", "from", "in", "into", "of", "on",
        "or", "the", "to", "via", "with", "without", "over", "under", "about",
        "between", "its", "it", "is", "are", "be", "vs",
    }
)
MIN_TITLE_LEN = 8
MAX_TITLE_LEN = 220
MIN_STATEMENT_CHARS = 80
MIN_STATEMENT_WORDS = 8
DUPLICATE_RATIO = 0.88
DUPLICATE_JACCARD = 0.75
DUPLICATE_MIN_SHARED = 3

DOI_RE = re.compile(r"\b10\.\d{4,9}/[-._;()/:A-Z0-9]+", re.I)
ARXIV_RE = re.compile(
    r"(?:arxiv\.org/(?:abs|pdf)/|arxiv\s*:?\s*)([a-z\-]+(?:\.[A-Z]{2})?/\d{7}|\d{4}\.\d{4,5})(?:v\d+)?",
    re.I,
)
URL_RE = re.compile(r"https?://[^\s\]>)\"']+", re.I)
YEAR_RE = re.compile(r"\b(1[89]\d{2}|20\d{2})\b")
WORD_RE = re.compile(r"[a-z0-9]+", re.I)
HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*$", re.M)
ID_RE = re.compile(r"^[A-Z]{2,5}-\d{4,}$")
PROBLEM_ID_NUM_RE = re.compile(r"^([A-Z]{2,5})-(\d+)$")


# ---------------------------------------------------------------------------
# Issue-form parsing
# ---------------------------------------------------------------------------

def _clean_value(raw: str) -> str:
    text = raw.replace("\r\n", "\n").replace("\r", "\n").strip()
    text = re.sub(r"<!--.*?-->", "", text, flags=re.S).strip()
    if text.startswith("```") and text.endswith("```"):
        lines = text.split("\n")
        text = "\n".join(lines[1:-1]).strip()
    lowered = text.strip().lower()
    if lowered in EMPTY_FIELD_VALUES:
        return ""
    return text.strip()


def parse_issue_form(body: str | None) -> dict[str, str]:
    """Parse a GitHub Issue Form body into canonical field names."""
    text = (body or "").replace("\r\n", "\n").replace("\r", "\n")
    matches = list(HEADING_RE.finditer(text))
    fields: dict[str, str] = {}
    if not matches:
        return fields
    for i, match in enumerate(matches):
        heading = match.group(2).strip().rstrip(":").strip()
        key = FORM_FIELD_ALIASES.get(heading.lower())
        start = match.end()
        end = matches[i + 1].start() if i + 1 < len(matches) else len(text)
        value = _clean_value(text[start:end])
        if key and key not in fields:
            fields[key] = value
    return fields


def parse_field_selection(value: str) -> tuple[str | None, str | None]:
    """Return (domain, field) from a 'Domain / Field' dropdown or a bare field name."""
    text = (value or "").strip()
    if not text:
        return None, None
    if " / " in text:
        left, right = text.split(" / ", 1)
        return left.strip() or None, right.strip() or None
    return None, text


# ---------------------------------------------------------------------------
# Taxonomy, sources, IDs, catalog
# ---------------------------------------------------------------------------

@dataclass
class Taxonomy:
    subfields: list[dict[str, str]]
    by_id: dict[str, dict[str, str]]
    fields_by_domain: dict[str, list[str]]
    entries: list[tuple[str, str, str, str]]  # domain, field, subfield, id

    @classmethod
    def load(cls, root: Path) -> "Taxonomy":
        path = root / "web" / "data" / "subfields.json"
        data = json.loads(path.read_text(encoding="utf-8"))
        fields_by_domain: dict[str, list[str]] = {}
        entries: list[tuple[str, str, str, str]] = []
        by_id: dict[str, dict[str, str]] = {}
        for row in data:
            domain, field, subfield, sid = row["domain"], row["field"], row["subfield"], row["id"]
            by_id[sid] = row
            bucket = fields_by_domain.setdefault(domain, [])
            if field not in bucket:
                bucket.append(field)
            entries.append((domain, field, subfield, sid))
        return cls(subfields=data, by_id=by_id, fields_by_domain=fields_by_domain, entries=entries)

    def fields(self, domain: str) -> list[str]:
        return list(self.fields_by_domain.get(domain, []))

    def resolve(
        self, domain: str, field: str | None, subfield: str | None
    ) -> dict[str, str] | None:
        candidates = [
            (d, f, s, sid) for d, f, s, sid in self.entries if d == domain
        ]
        if field:
            field_matches = [c for c in candidates if c[1].lower() == field.lower()]
            if not field_matches:
                return None
            candidates = field_matches
        if subfield:
            needle = normalize_text(subfield)
            if needle:
                scored: list[tuple[float, tuple]] = []
                for c in candidates:
                    other = normalize_text(c[2])
                    if other == needle:
                        scored.append((1.0, c))
                        continue
                    jac, shared = token_jaccard(subfield, c[2])
                    contained = needle in other or other in needle
                    if jac >= 0.75 or contained:
                        scored.append((max(jac, 0.85 if contained else 0.0), c))
                if scored:
                    scored.sort(key=lambda item: item[0], reverse=True)
                    candidates = [item[1] for item in scored]
        if not candidates:
            return None
        # Prefer a resolved field; if only domain was given, use the default field.
        if not field:
            preferred = DOMAIN_DEFAULT_FIELD.get(domain)
            preferred_matches = [c for c in candidates if c[1] == preferred]
            if preferred_matches:
                candidates = preferred_matches
        d, f, s, sid = candidates[0]
        return {"domain": d, "field": f, "subfield": s, "scinet_subfield_id": sid}


def load_catalog(root: Path) -> list[dict[str, Any]]:
    manifest = json.loads((root / "web" / "data" / "catalog_manifest.json").read_text(encoding="utf-8"))
    problems: list[dict[str, Any]] = []
    for shard in manifest.get("shards") or []:
        path = root / "web" / str(shard["path"]).lstrip("./")
        problems.extend(json.loads(path.read_text(encoding="utf-8")))
    return problems


def shard_path_for(root: Path, domain: str) -> Path:
    manifest = json.loads((root / "web" / "data" / "catalog_manifest.json").read_text(encoding="utf-8"))
    for shard in manifest.get("shards") or []:
        if shard.get("domain") == domain:
            return root / "web" / str(shard["path"]).lstrip("./")
    raise ValueError(f"No catalog shard for domain {domain!r}")


def dump_shard(path: Path, problems: list[dict[str, Any]]) -> None:
    path.write_text(
        json.dumps(problems, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )


def update_manifest_for_new_problem(root: Path, problem: dict[str, Any], shard: Path) -> None:
    path = root / "web" / "data" / "catalog_manifest.json"
    manifest = json.loads(path.read_text(encoding="utf-8"))
    manifest["total_problems"] = int(manifest.get("total_problems") or 0) + 1
    domain = problem["domain"]
    for shard_meta in manifest.get("shards") or []:
        if shard_meta.get("domain") == domain:
            shard_meta["count"] = int(shard_meta.get("count") or 0) + 1
            shard_meta["bytes"] = shard.stat().st_size
            break
    by_domain = manifest.setdefault("by_domain", {})
    by_domain[domain] = int(by_domain.get(domain) or 0) + 1
    by_tier = manifest.setdefault("by_tier", {})
    tier = problem["verification"]["tier"]
    by_tier[tier] = int(by_tier.get(tier) or 0) + 1
    by_source = manifest.setdefault("by_source", {})
    by_source[SOURCE_TYPE] = int(by_source.get(SOURCE_TYPE) or 0) + 1
    by_impact = manifest.setdefault("by_impact", {})
    rank = problem.get("impact_rank") or "frontier"
    by_impact[rank] = int(by_impact.get(rank) or 0) + 1
    rwi = manifest.setdefault("by_real_world_impact", {})
    rwi["other"] = int(rwi.get("other") or 0) + 1
    path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def add_problem_to_catalog(root: Path, problem: dict[str, Any]) -> Path:
    path = shard_path_for(root, problem["domain"])
    problems = json.loads(path.read_text(encoding="utf-8"))
    if any(p.get("id") == problem["id"] for p in problems):
        raise ValueError(f"{problem['id']} already exists in {path}")
    problems.append(problem)
    dump_shard(path, problems)
    update_manifest_for_new_problem(root, problem, path)
    return path


def assign_community_id(
    prefix: str, existing_ids: Iterable[str], issue_number: int | None = None
) -> str:
    existing = set(existing_ids)
    if issue_number is not None:
        n = COMMUNITY_ID_BASE + int(issue_number)
    else:
        nums = []
        for pid in existing:
            m = PROBLEM_ID_NUM_RE.match(pid)
            if m and m.group(1) == prefix and int(m.group(2)) >= COMMUNITY_ID_BASE:
                nums.append(int(m.group(2)))
        n = (max(nums) if nums else COMMUNITY_ID_BASE) + 1
    while True:
        candidate = f"{prefix}-{n}"
        if candidate not in existing:
            if not ID_RE.match(candidate):
                raise ValueError(f"Generated invalid problem id: {candidate}")
            return candidate
        n += 1


# ---------------------------------------------------------------------------
# Normalization, sources, validation, dedupe
# ---------------------------------------------------------------------------

def normalize_text(value: str) -> str:
    text = unicodedata.normalize("NFKD", value or "")
    text = "".join(ch for ch in text if not unicodedata.combining(ch))
    text = text.lower()
    text = re.sub(r"[^a-z0-9\s]+", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def significant_tokens(value: str) -> set[str]:
    return {tok for tok in normalize_text(value).split() if tok not in STOPWORDS and len(tok) > 2}


def title_similarity(a: str, b: str) -> float:
    na, nb = normalize_text(a), normalize_text(b)
    if not na or not nb:
        return 0.0
    if na == nb:
        return 1.0
    return SequenceMatcher(None, na, nb).ratio()


def token_jaccard(a: str, b: str) -> tuple[float, int]:
    ta, tb = significant_tokens(a), significant_tokens(b)
    if not ta or not tb:
        return 0.0, 0
    shared = ta & tb
    return len(shared) / len(ta | tb), len(shared)


def strip_url_junk(url: str) -> str:
    return url.rstrip(").,];'\"")


def scholar_url(citation: str) -> str:
    return "https://scholar.google.com/scholar?q=" + urllib.parse.quote_plus(citation.strip())


def doi_url(doi: str) -> str:
    return "https://doi.org/" + doi.strip()


def arxiv_url(arxiv_id: str) -> str:
    return "https://arxiv.org/abs/" + arxiv_id.strip().removesuffix(".pdf")


def looks_like_citation(text: str) -> bool:
    compact = " ".join((text or "").split())
    if len(compact) < 16:
        return False
    has_year = bool(YEAR_RE.search(compact))
    has_words = len(WORD_RE.findall(compact)) >= 3
    textbook = bool(
        re.search(r"\b(ed\.|edition|press|university|pp\.|vol\.|isbn|journal|proceedings)\b", compact, re.I)
    )
    return has_words and (has_year or textbook)


def extract_sources(raw: str) -> list[dict[str, str]]:
    text = (raw or "").strip()
    if not text:
        return []
    sources: list[dict[str, str]] = []
    seen: set[str] = set()

    def add(label: str, url: str) -> None:
        url = strip_url_junk(url)
        if url in seen:
            return
        seen.add(url)
        sources.append({"label": label.strip()[:200] or url, "url": url})

    for match in URL_RE.finditer(text):
        url = strip_url_junk(match.group(0))
        lower = url.lower()
        if "doi.org/" in lower:
            doi = url.split("doi.org/", 1)[1]
            add(f"DOI {doi}", doi_url(doi))
        elif "arxiv.org/" in lower:
            m = ARXIV_RE.search(url)
            add(f"arXiv {m.group(1)}" if m else "arXiv", url.replace("http://", "https://"))
        else:
            add(url, url)

    for doi in DOI_RE.findall(text):
        add(f"DOI {doi}", doi_url(doi))

    for match in ARXIV_RE.finditer(text):
        add(f"arXiv {match.group(1)}", arxiv_url(match.group(1)))

    if not sources and looks_like_citation(text):
        citation = " ".join(text.split())
        add(citation, scholar_url(citation))

    return sources


def normalize_tier(value: str) -> str | None:
    return TIER_OPTIONS.get((value or "").strip().lower())


def validate_proposal(
    fields: dict[str, str],
    taxonomy: Taxonomy,
) -> tuple[list[str], dict[str, Any]]:
    """Return (errors, normalized payload). Payload is incomplete if errors is non-empty."""
    errors: list[str] = []
    title = (fields.get("title") or "").strip()
    if len(title) < MIN_TITLE_LEN:
        errors.append(f"Please give a more specific problem title (at least {MIN_TITLE_LEN} characters).")
    elif len(title) > MAX_TITLE_LEN:
        errors.append(f"The title is too long (max {MAX_TITLE_LEN} characters).")

    domain = (fields.get("domain") or "").strip()
    field_domain, field_name = parse_field_selection(fields.get("field") or "")
    if domain not in DOMAINS:
        errors.append("Please pick a valid SciNet domain from the dropdown.")
        domain = ""
    if field_domain and domain and field_domain != domain:
        errors.append(
            f"The selected field is in {field_domain}, which doesn't match the chosen domain ({domain})."
        )
    if not field_name and domain:
        field_name = DOMAIN_DEFAULT_FIELD.get(domain)
    if domain and field_name and field_name not in taxonomy.fields(domain):
        errors.append(f"{field_name!r} is not a SciNet field in {domain}.")
        field_name = None

    statement = (fields.get("statement") or "").strip()
    words = WORD_RE.findall(statement)
    if len(statement) < MIN_STATEMENT_CHARS or len(words) < MIN_STATEMENT_WORDS:
        errors.append(
            "The problem statement needs to be self-contained and falsifiable "
            f"(at least {MIN_STATEMENT_WORDS} words, ~{MIN_STATEMENT_CHARS} characters). "
            "A one-liner isn't enough."
        )

    tier_key = normalize_tier(fields.get("verification_tier") or "")
    if not tier_key:
        errors.append("Please pick a verification tier (Lean 4 / formal proof, Code, or Hybrid / wet lab).")

    sources = extract_sources(fields.get("source") or "")
    if not sources:
        errors.append(
            "Please include an authoritative source: an arXiv link, a DOI, a paper URL, "
            "or a textbook/paper citation with a year."
        )

    notes = (fields.get("notes") or "").strip()
    subfield_hint = None
    if notes:
        # Allow "Subfield: X" hints; otherwise keep notes as notes.
        m = re.search(r"(?im)^\s*subfield\s*[:\-]\s*(.+)$", notes)
        if m:
            subfield_hint = m.group(1).strip()
    taxonomy_row = None
    if domain and not errors:
        taxonomy_row = taxonomy.resolve(domain, field_name, subfield_hint)
        if field_name and taxonomy_row is None:
            errors.append(f"Could not resolve a SciNet subfield for {domain} / {field_name}.")
        elif taxonomy_row is None:
            errors.append(f"Could not resolve SciNet taxonomy for {domain}.")

    payload = {
        "title": title,
        "domain": domain,
        "field": (taxonomy_row or {}).get("field") or field_name,
        "subfield": (taxonomy_row or {}).get("subfield"),
        "scinet_subfield_id": (taxonomy_row or {}).get("scinet_subfield_id"),
        "statement": statement,
        "tier_key": tier_key,
        "sources": sources,
        "notes": notes,
        "taxonomy": taxonomy_row,
    }
    return errors, payload


@dataclass
class DuplicateHit:
    problem_id: str
    title: str
    score: float
    reason: str


def find_duplicates(
    title: str,
    statement: str,
    catalog: Iterable[dict[str, Any]],
    *,
    limit: int = 3,
) -> list[DuplicateHit]:
    hits: list[DuplicateHit] = []
    for problem in catalog:
        other_title = problem.get("title") or ""
        other_id = problem.get("id") or ""
        if not other_title or not other_id:
            continue
        ratio = title_similarity(title, other_title)
        jac, shared = token_jaccard(title, other_title)
        reason = ""
        score = 0.0
        norm_a, norm_b = normalize_text(title), normalize_text(other_title)
        if norm_a and norm_a == norm_b:
            score, reason = 1.0, "identical title"
        elif ratio >= DUPLICATE_RATIO:
            score, reason = ratio, f"title similarity {ratio:.2f}"
        elif jac >= DUPLICATE_JACCARD and shared >= DUPLICATE_MIN_SHARED:
            score, reason = jac, f"token overlap {jac:.2f} ({shared} shared)"
        elif (
            norm_a
            and norm_b
            and min(len(norm_a), len(norm_b)) >= 20
            and (norm_a in norm_b or norm_b in norm_a)
            and ratio >= 0.72
        ):
            score, reason = max(ratio, 0.9), "one title contains the other"
        if score:
            hits.append(DuplicateHit(other_id, other_title, score, reason))
    hits.sort(key=lambda h: h.score, reverse=True)
    return hits[:limit]


def build_problem(
    payload: dict[str, Any],
    problem_id: str,
    *,
    issue_number: int | None = None,
    author: str | None = None,
) -> dict[str, Any]:
    spec = TIER_SPEC[payload["tier_key"]]
    slug = problem_id.lower()
    source_url = payload["sources"][0]["url"]
    hint = (
        f"Audit & formalize open problem {problem_id} ({payload['subfield']}): "
        f"{payload['title']!r}. Start from {source_url}, check for specification "
        f"loopholes, build a reproducible verifier ({spec['adapter']}), run locally, and submit a PR."
    )
    notes = payload.get("notes") or ""
    statement = payload["statement"]
    if notes and "subfield" not in notes.lower()[:40]:
        statement = f"{statement.rstrip()}\n\nCommunity notes: {notes.strip()}"
    problem: dict[str, Any] = {
        "id": problem_id,
        "title": payload["title"],
        "domain": payload["domain"],
        "field": payload["field"],
        "subfield": payload["subfield"],
        "scinet_subfield_id": payload["scinet_subfield_id"],
        "status": "open",
        "spec_audit": "community_audit_needed",
        "source_type": SOURCE_TYPE,
        "statement": statement,
        "verification": {
            "tier": spec["tier"],
            "adapter": spec["adapter"],
            "verifier_repo": f"verifiers/pending/{slug}",
            "criteria": spec["criteria"],
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for sponsorship"},
        "sources": payload["sources"],
        "agent_prompt_hint": hint,
        "impact_rank": "frontier",
    }
    if issue_number is not None:
        problem["proposed_in_issue"] = issue_number
    if author:
        problem["proposed_by"] = author
    return problem


# ---------------------------------------------------------------------------
# Comments & PR copy
# ---------------------------------------------------------------------------

def catalog_url(problem_id: str) -> str:
    return f"https://unsolvedscience.org/problems/#{urllib.parse.quote(problem_id)}"


def format_duplicate_comment(hits: list[DuplicateHit]) -> str:
    lines = [
        MARKER,
        "Thanks for the proposal — this looks very close to a problem already in the catalog, so I'm not opening a pull request yet.",
        "",
        "Closest matches:",
    ]
    for hit in hits:
        lines.append(
            f"- [{hit.problem_id}]({catalog_url(hit.problem_id)}) — {hit.title} ({hit.reason})"
        )
    lines.extend(
        [
            "",
            "If this is genuinely a different open problem, please tighten the title/statement to make the difference explicit and mention why it's distinct, then update the issue.",
            f"You can also browse the catalog first: https://unsolvedscience.org/problems/",
        ]
    )
    return "\n".join(lines)


def format_invalid_comment(errors: list[str]) -> str:
    bullets = "\n".join(f"- {err}" for err in errors)
    return (
        f"{MARKER}\n"
        "Thanks for the proposal — I couldn't turn this into a catalog entry yet:\n\n"
        f"{bullets}\n\n"
        "Please edit the issue (this form is re-checked on every update) and I'll try again.\n"
        f"Form: {SUGGEST_FORM_URL}"
    )


def format_pr_comment(pr_url: str, problem_id: str) -> str:
    return (
        f"{MARKER}\n"
        f"Thanks — this looks like a unique, well-sourced open problem. I opened a review pull request to add **{problem_id}** to the catalog:\n\n"
        f"{pr_url}\n\n"
        "A maintainer will review the taxonomy, statement, and source before merge. Nothing is auto-merged from this form."
    )


def pr_title(problem: dict[str, Any]) -> str:
    return f"[New problem] {problem['id']}: {problem['title']}"


def pr_body(problem: dict[str, Any], issue_number: int) -> str:
    pretty = json.dumps(problem, indent=2, ensure_ascii=False)
    return (
        f"{MARKER}\n"
        f"Community proposal from #{issue_number}.\n\n"
        f"Adds **{problem['id']}** (`{problem['source_type']}`) to the "
        f"`{problem['domain']}` shard. This PR is for **human review** and must not be auto-merged "
        f"(it is outside `submissions/`).\n\n"
        f"Closes #{issue_number}\n\n"
        f"- Domain / field / subfield: {problem['domain']} / {problem['field']} / {problem['subfield']}\n"
        f"- Verification: {problem['verification']['tier']} · {problem['verification']['adapter']}\n"
        f"- Source: {problem['sources'][0]['url']}\n\n"
        f"<details>\n<summary>Proposed catalog entry</summary>\n\n```json\n{pretty}\n```\n\n</details>\n"
    )


# ---------------------------------------------------------------------------
# GitHub API client (used only by --commit-and-pr)
# ---------------------------------------------------------------------------

class GitHubError(RuntimeError):
    def __init__(self, status: int, message: str) -> None:
        super().__init__(f"GitHub API {status}: {message}")
        self.status = status
        self.message = message


class GitHubClient:
    def __init__(self, repo: str, token: str) -> None:
        self.repo = repo
        self.token = token

    def _request(
        self,
        method: str,
        path: str,
        body: dict[str, Any] | None = None,
        *,
        ok: tuple[int, ...] = (200, 201, 202, 204),
    ) -> Any:
        url = path if path.startswith("http") else f"{API_ROOT}{path}"
        data = None if body is None else json.dumps(body).encode("utf-8")
        req = urllib.request.Request(url, data=data, method=method)
        req.add_header("Accept", "application/vnd.github+json")
        req.add_header("X-GitHub-Api-Version", "2022-11-28")
        req.add_header("User-Agent", "unsolved-science-propose-problem")
        if self.token:
            req.add_header("Authorization", f"Bearer {self.token}")
        if data is not None:
            req.add_header("Content-Type", "application/json")
        try:
            with urllib.request.urlopen(req, timeout=45) as resp:
                raw = resp.read()
                return json.loads(raw.decode("utf-8")) if raw else {}
        except urllib.error.HTTPError as exc:
            raw = exc.read().decode("utf-8", errors="replace")
            if exc.code not in ok:
                raise GitHubError(exc.code, raw[:800]) from exc
            return json.loads(raw) if raw else {}

    def get_issue(self, number: int) -> dict[str, Any]:
        return self._request("GET", f"/repos/{self.repo}/issues/{number}")

    def list_issue_comments(self, number: int) -> list[dict[str, Any]]:
        comments: list[dict[str, Any]] = []
        page = 1
        while True:
            batch = self._request(
                "GET",
                f"/repos/{self.repo}/issues/{number}/comments?per_page=100&page={page}",
            )
            if not isinstance(batch, list) or not batch:
                break
            comments.extend(batch)
            if len(batch) < 100:
                break
            page += 1
        return comments

    def upsert_issue_comment(self, number: int, body: str) -> dict[str, Any]:
        for comment in self.list_issue_comments(number):
            if MARKER in (comment.get("body") or ""):
                return self._request(
                    "PATCH",
                    f"/repos/{self.repo}/issues/comments/{comment['id']}",
                    {"body": body},
                )
        return self._request(
            "POST",
            f"/repos/{self.repo}/issues/{number}/comments",
            {"body": body},
        )

    def add_label(self, number: int, label: str) -> None:
        self._request(
            "POST",
            f"/repos/{self.repo}/issues/{number}/labels",
            {"labels": [label]},
        )

    def remove_label(self, number: int, label: str) -> None:
        encoded = urllib.parse.quote(label)
        try:
            self._request(
                "DELETE",
                f"/repos/{self.repo}/issues/{number}/labels/{encoded}",
                ok=(200, 204, 404),
            )
        except GitHubError as exc:
            if exc.status != 404:
                raise

    def ensure_label(self, name: str, color: str, description: str) -> None:
        try:
            self._request("GET", f"/repos/{self.repo}/labels/{urllib.parse.quote(name)}")
            return
        except GitHubError as exc:
            if exc.status != 404:
                raise
        try:
            self._request(
                "POST",
                f"/repos/{self.repo}/labels",
                {"name": name, "color": color, "description": description},
                ok=(200, 201, 422),
            )
        except GitHubError as exc:
            if exc.status != 422:
                raise

    def find_open_pr(self, head_branch: str) -> dict[str, Any] | None:
        owner = self.repo.split("/")[0]
        q = urllib.parse.urlencode({"head": f"{owner}:{head_branch}", "state": "open"})
        prs = self._request("GET", f"/repos/{self.repo}/pulls?{q}")
        return prs[0] if prs else None

    def create_pr(self, *, title: str, body: str, head: str, base: str) -> dict[str, Any]:
        return self._request(
            "POST",
            f"/repos/{self.repo}/pulls",
            {"title": title, "body": body, "head": head, "base": base},
        )

    def update_pr(self, number: int, *, title: str, body: str) -> dict[str, Any]:
        return self._request(
            "PATCH",
            f"/repos/{self.repo}/pulls/{number}",
            {"title": title, "body": body, "state": "open"},
        )

    def close_pr(self, number: int, comment: str | None = None) -> None:
        self._request("PATCH", f"/repos/{self.repo}/pulls/{number}", {"state": "closed"})
        if comment:
            self._request("POST", f"/repos/{self.repo}/issues/{number}/comments", {"body": comment})

    def dispatch_workflow(self, workflow: str, ref: str) -> None:
        try:
            self._request(
                "POST",
                f"/repos/{self.repo}/actions/workflows/{workflow}/dispatches",
                {"ref": ref},
                ok=(204, 200, 201),
            )
        except GitHubError as exc:
            print(f"warning: could not dispatch {workflow} on {ref}: {exc}", file=sys.stderr)


# ---------------------------------------------------------------------------
# Git helpers
# ---------------------------------------------------------------------------

def run_git(args: list[str], *, cwd: Path, check: bool = True) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["GIT_AUTHOR_NAME"] = GIT_AUTHOR_NAME
    env["GIT_AUTHOR_EMAIL"] = GIT_AUTHOR_EMAIL
    env["GIT_COMMITTER_NAME"] = GIT_AUTHOR_NAME
    env["GIT_COMMITTER_EMAIL"] = GIT_AUTHOR_EMAIL
    return subprocess.run(
        ["git", *args],
        cwd=cwd,
        check=check,
        text=True,
        capture_output=True,
        env=env,
    )


def commit_and_push_problem(
    root: Path,
    problem: dict[str, Any],
    issue_number: int,
    base_branch: str,
) -> str:
    branch = f"{BRANCH_PREFIX}{issue_number}"
    run_git(["fetch", "origin", base_branch], cwd=root)
    run_git(["checkout", "-B", branch, f"origin/{base_branch}"], cwd=root)
    shard = add_problem_to_catalog(root, problem)
    manifest = root / "web" / "data" / "catalog_manifest.json"
    run_git(["add", "--", str(shard.relative_to(root)), str(manifest.relative_to(root))], cwd=root)
    status = run_git(["status", "--porcelain"], cwd=root)
    if not status.stdout.strip():
        # Identical entry already on the branch; still push to be safe.
        run_git(["push", "-u", "origin", f"HEAD:{branch}"], cwd=root, check=False)
        return branch
    message = f"Propose {problem['id']}: {problem['title']} (closes #{issue_number})"
    run_git(["commit", "-m", message], cwd=root)
    push = run_git(["push", "--force-with-lease", "-u", "origin", f"HEAD:{branch}"], cwd=root, check=False)
    if push.returncode != 0:
        # First push of a new branch has no remote to lease against.
        run_git(["push", "-u", "origin", f"HEAD:{branch}"], cwd=root)
    return branch


# ---------------------------------------------------------------------------
# Main issue processor
# ---------------------------------------------------------------------------

@dataclass
class ProcessResult:
    status: str
    comment: str
    problem: dict[str, Any] | None = None
    duplicates: list[DuplicateHit] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)
    pr_url: str | None = None
    problem_id: str | None = None


def evaluate_issue(
    body: str | None,
    *,
    root: Path,
    issue_number: int | None = None,
    author: str | None = None,
    catalog: list[dict[str, Any]] | None = None,
    taxonomy: Taxonomy | None = None,
) -> ProcessResult:
    taxonomy = taxonomy or Taxonomy.load(root)
    catalog = catalog if catalog is not None else load_catalog(root)
    fields = parse_issue_form(body)
    if not fields:
        return ProcessResult(
            status="invalid",
            errors=["I couldn't find the structured form fields in this issue."],
            comment=format_invalid_comment(
                ["I couldn't find the structured form fields in this issue. Please use the Propose a problem form."]
            ),
        )
    errors, payload = validate_proposal(fields, taxonomy)
    if errors:
        return ProcessResult(status="invalid", errors=errors, comment=format_invalid_comment(errors))

    hits = find_duplicates(payload["title"], payload["statement"], catalog)
    if hits:
        return ProcessResult(
            status="duplicate",
            duplicates=hits,
            comment=format_duplicate_comment(hits),
        )

    existing_ids = [p.get("id") or "" for p in catalog]
    prefix = DOMAIN_PREFIX[payload["domain"]]
    problem_id = assign_community_id(prefix, existing_ids, issue_number)
    problem = build_problem(payload, problem_id, issue_number=issue_number, author=author)
    return ProcessResult(
        status="propose",
        problem=problem,
        problem_id=problem_id,
        comment=format_pr_comment("(pull request will appear here)", problem_id),
    )


def process_issue(
    *,
    root: Path,
    issue_number: int,
    repo: str,
    token: str,
    commit_and_pr: bool,
    base_branch: str = "main",
) -> ProcessResult:
    client = GitHubClient(repo, token)
    client.ensure_label(
        NEW_PROBLEM_LABEL, "1D76DB", "Community proposal for a new catalog problem"
    )
    client.ensure_label(
        DUPLICATE_LABEL, "D4C5F9", "This proposed problem may already exist in the catalog"
    )
    issue = client.get_issue(issue_number)
    labels = {lab.get("name") for lab in issue.get("labels") or [] if isinstance(lab, dict)}
    if NEW_PROBLEM_LABEL not in labels:
        return ProcessResult(status="skipped", comment="issue is not labeled new-problem")
    if issue.get("state") != "open":
        return ProcessResult(status="skipped", comment="issue is not open")

    author = ((issue.get("user") or {}).get("login")) or None
    result = evaluate_issue(
        issue.get("body") or "",
        root=root,
        issue_number=issue_number,
        author=author,
    )

    if result.status == "invalid":
        client.upsert_issue_comment(issue_number, result.comment)
        client.remove_label(issue_number, DUPLICATE_LABEL)
        return result

    if result.status == "duplicate":
        client.upsert_issue_comment(issue_number, result.comment)
        client.add_label(issue_number, DUPLICATE_LABEL)
        if commit_and_pr:
            existing = client.find_open_pr(f"{BRANCH_PREFIX}{issue_number}")
            if existing:
                client.close_pr(
                    existing["number"],
                    f"{MARKER}\nClosing this review PR because the issue now looks like a duplicate of "
                    f"{result.duplicates[0].problem_id}.",
                )
        return result

    assert result.problem is not None and result.problem_id
    client.remove_label(issue_number, DUPLICATE_LABEL)
    if not commit_and_pr:
        return result

    branch = commit_and_push_problem(root, result.problem, issue_number, base_branch)
    existing = client.find_open_pr(branch)
    if existing:
        pr = client.update_pr(
            existing["number"],
            title=pr_title(result.problem),
            body=pr_body(result.problem, issue_number),
        )
    else:
        pr = client.create_pr(
            title=pr_title(result.problem),
            body=pr_body(result.problem, issue_number),
            head=branch,
            base=base_branch,
        )
    pr_url = pr.get("html_url") or existing and existing.get("html_url")
    result.pr_url = pr_url
    result.comment = format_pr_comment(pr_url or branch, result.problem_id)
    client.upsert_issue_comment(issue_number, result.comment)
    # GITHUB_TOKEN pushes do not trigger pull_request workflows; dispatch CI on this branch.
    client.dispatch_workflow("verify-pr.yml", branch)
    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--repo", default=DEFAULT_REPO)
    parser.add_argument("--issue", type=int, help="GitHub issue number")
    parser.add_argument("--body-file", type=Path, help="Read issue body from a file (no API)")
    parser.add_argument("--commit-and-pr", action="store_true", help="Create/update the review PR")
    parser.add_argument("--base-branch", default="main")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args(argv)

    root = args.root.resolve()
    if args.body_file is not None:
        body = args.body_file.read_text(encoding="utf-8")
        result = evaluate_issue(body, root=root, issue_number=args.issue)
        print(json.dumps({
            "status": result.status,
            "errors": result.errors,
            "problem_id": result.problem_id,
            "duplicates": [hit.__dict__ for hit in result.duplicates],
            "problem": result.problem,
        }, indent=2, ensure_ascii=False))
        return 0 if result.status in {"propose", "duplicate"} or result.status == "invalid" else 1

    if not args.issue:
        parser.error("--issue is required unless --body-file is set")

    if args.dry_run or not args.commit_and_pr:
        token = os.environ.get("GITHUB_TOKEN", "")
        if not token:
            parser.error("GITHUB_TOKEN is required to load the issue")
        client = GitHubClient(args.repo, token)
        issue = client.get_issue(args.issue)
        result = evaluate_issue(
            issue.get("body") or "",
            root=root,
            issue_number=args.issue,
            author=((issue.get("user") or {}).get("login")),
        )
        print(json.dumps({
            "status": result.status,
            "errors": result.errors,
            "problem_id": result.problem_id,
            "duplicates": [hit.__dict__ for hit in result.duplicates],
            "problem": result.problem,
        }, indent=2, ensure_ascii=False))
        return 0

    token = os.environ.get("GITHUB_TOKEN", "")
    if not token:
        parser.error("GITHUB_TOKEN is required for --commit-and-pr")
    result = process_issue(
        root=root,
        issue_number=args.issue,
        repo=args.repo,
        token=token,
        commit_and_pr=True,
        base_branch=args.base_branch,
    )
    print(json.dumps({
        "status": result.status,
        "errors": result.errors,
        "problem_id": result.problem_id,
        "pr_url": result.pr_url,
        "duplicates": [hit.__dict__ for hit in result.duplicates],
    }, indent=2, ensure_ascii=False))
    return 0 if result.status in {"propose", "duplicate", "invalid", "skipped"} else 1


if __name__ == "__main__":
    sys.exit(main())
