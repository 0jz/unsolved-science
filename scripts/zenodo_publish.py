#!/usr/bin/env python3
"""Package verified Unsolved Science proofs and deposit them on Zenodo.

Build a deterministic zip + Zenodo metadata for one verified problem, or for
every entry in web/data/verified.json (a GitHub release snapshot). A dry run
writes and validates the bundle locally with no network calls. A live run
creates a Zenodo draft by default; --publish mints the permanent DOI.

Examples
  python scripts/zenodo_publish.py --problem-id PHYS-0005 --dry-run
  python scripts/zenodo_publish.py --problem-id PHYS-0005 --sandbox --draft-only
  python scripts/zenodo_publish.py --all-verified-release --release-tag v1.0.0 --sandbox
  python scripts/zenodo_publish.py --sync-missing --dry-run
  python scripts/zenodo_publish.py --sync-missing --publish --commit-registry
"""
from __future__ import annotations

import argparse
import hashlib
import html
import io
import json
import os
import re
import subprocess
import sys
import time
import zipfile
from pathlib import Path
from typing import Any, Callable, Iterable
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen

import doi_registry as dois  # noqa: E402

ROOT_DEFAULT = Path(__file__).resolve().parent.parent
VERIFIED_REL = Path("web/data/verified.json")
SITE = "https://unsolvedscience.org"
REPO_URL = "https://github.com/Okidoki9903/unsolved-science"
COLLECTIVE_NAME = "Unsolved Science Collective"
COLLECTIVE_AFFILIATION = "Unsolved Science"
CONTRIBUTOR_AFFILIATION = "Independent contributor"
LICENSE_ID = "cc-by-4.0"
LICENSE_URL = "https://creativecommons.org/licenses/by/4.0/"
VERIFIED_URL = f"{SITE}/verified/"
ZENODO_PROD = "https://zenodo.org/api/deposit/depositions"
ZENODO_SANDBOX = "https://sandbox.zenodo.org/api/deposit/depositions"
ZIP_EPOCH = (2000, 1, 1, 0, 0, 0)
TOKEN_ENV = "ZENODO_TOKEN"
MISSING_TOKEN_MESSAGE = (
    "ZENODO_TOKEN is not set. Add a repository secret named ZENODO_TOKEN "
    "(a Zenodo personal access token with deposit:write scope), or re-run "
    "with --dry-run to package and validate the bundle locally without "
    "contacting Zenodo."
)
SYNC_SKIP_TOKEN_MESSAGE = (
    "ZENODO_TOKEN is not set; skipping DOI sync. Add a repository secret "
    "named ZENODO_TOKEN (deposit:write) to mint DOIs for newly verified results."
)
REGISTRY_COMMITTER_NAME = "Unsolved Maintainer"
REGISTRY_COMMITTER_EMAIL = "maintainers@unsolved.science"
REGISTRY_SKIP_MARKER = "[skip zenodo]"
ZENODO_RECORDS_PROD = "https://zenodo.org/api/records"
ZENODO_RECORDS_SANDBOX = "https://sandbox.zenodo.org/api/records"

HttpRequest = Callable[..., tuple[int, Any]]


class ZenodoPublishError(Exception):
    """User-facing failure (missing data, bad metadata, or a Zenodo API error)."""


def load_verified(root: Path) -> dict[str, Any]:
    path = root / VERIFIED_REL
    if not path.is_file():
        raise ZenodoPublishError(f"Verified feed not found: {path}")
    payload = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(payload, dict) or not isinstance(payload.get("entries"), list):
        raise ZenodoPublishError(f"Invalid verified feed (expected an entries list): {path}")
    return payload


def select_entries(payload: dict[str, Any], problem_id: str | None, all_verified: bool) -> list[dict[str, Any]]:
    entries = list(payload["entries"])
    if all_verified:
        if not entries:
            raise ZenodoPublishError("web/data/verified.json has no entries to package.")
        return entries
    assert problem_id is not None
    wanted = problem_id.strip()
    matched = [e for e in entries if e.get("problem_id") == wanted]
    if not matched:
        known = ", ".join(sorted({str(e.get("problem_id")) for e in entries}))
        raise ZenodoPublishError(
            f"{wanted} is not in web/data/verified.json. Only machine-verified "
            f"Lean 4 / registered-verifier results can be packaged. See {VERIFIED_URL}. "
            f"Known IDs include: {known}."
        )
    return matched


def git_commit_sha(root: Path, override: str | None = None) -> str:
    if override:
        sha = override.strip()
        if not re.fullmatch(r"[0-9a-fA-F]{7,40}", sha):
            raise ZenodoPublishError(f"Invalid --commit SHA: {override!r}")
        return sha.lower()
    result = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=root,
        check=False,
        capture_output=True,
        text=True,
    )
    if result.returncode != 0:
        raise ZenodoPublishError(
            "Could not determine the git commit SHA (not a git checkout?). Pass --commit."
        )
    return result.stdout.strip()


def _submission_dir(root: Path, entry: dict[str, Any]) -> Path:
    rel = entry.get("submission_path")
    if not rel:
        raise ZenodoPublishError(f"Verified entry {entry.get('problem_id')} is missing submission_path.")
    path = root / rel
    if not path.is_file():
        raise ZenodoPublishError(f"Submission record not found: {rel}")
    return path.parent


def load_submission(root: Path, entry: dict[str, Any]) -> dict[str, Any]:
    path = root / entry["submission_path"]
    return json.loads(path.read_text(encoding="utf-8"))


def _safe_under(root: Path, path: Path) -> bool:
    try:
        path.resolve().relative_to(root.resolve())
        return True
    except ValueError:
        return False


def collect_entry_files(root: Path, entry: dict[str, Any]) -> list[tuple[str, bytes]]:
    """Return (arcname, bytes) for one verified entry: record + its artifacts only."""
    sub_path = root / entry["submission_path"]
    sub_dir = sub_path.parent
    submission = load_submission(root, entry)
    stem = sub_path.stem
    files: list[tuple[Path, Path]] = [(sub_path, Path(sub_path.name))]

    artifact_targets: list[Path] = []
    slug_dir = sub_dir / "artifacts" / stem
    if slug_dir.is_dir():
        artifact_targets.append(slug_dir)
    for key in ("artifact_file", "proof_file"):
        rel = submission.get(key)
        if rel:
            artifact_targets.append((sub_dir / rel).resolve())
    if entry.get("proof_path"):
        artifact_targets.append((root / entry["proof_path"]).resolve())

    seen_src: set[Path] = {sub_path.resolve()}
    artifacts_root = (sub_dir / "artifacts").resolve()
    slug_root = slug_dir.resolve() if slug_dir.is_dir() else None

    def arcname_for(path: Path) -> Path:
        resolved = path.resolve()
        # Flatten artifacts/<submission-stem>/... so a single-entry zip matches
        # the on-disk proof filenames (PHYS0005SharpWall.lean at the zip root).
        if slug_root is not None:
            try:
                return resolved.relative_to(slug_root)
            except ValueError:
                pass
        try:
            return resolved.relative_to(artifacts_root)
        except ValueError:
            return Path(path.name)

    for target in artifact_targets:
        path = target if target.is_absolute() else (root / target)
        if not path.exists():
            continue
        if not _safe_under(root, path):
            continue
        if path.is_dir():
            for child in sorted(path.rglob("*")):
                if child.is_file() and child.resolve() not in seen_src:
                    if child.name == ".DS_Store" or "__pycache__" in child.parts:
                        continue
                    seen_src.add(child.resolve())
                    files.append((child, arcname_for(child)))
        elif path.is_file() and path.resolve() not in seen_src:
            if not _safe_under(artifacts_root, path) and path.resolve() != sub_path.resolve():
                # Allow a proof/artifact living under the problem folder even if
                # not inside artifacts/, but never climb out of the problem dir.
                if not _safe_under(sub_dir, path):
                    continue
            seen_src.add(path.resolve())
            files.append((path, arcname_for(path)))

    # Flatten to unique arcnames (preserve relative path when a basename clashes).
    used: set[str] = set()
    out: list[tuple[str, bytes]] = []
    for src, rel in files:
        name = rel.as_posix().lstrip("./")
        if name in used:
            # Already added (same relative path) — skip exact dupes.
            continue
        used.add(name)
        out.append((name, src.read_bytes()))
    return out


def _entry_handle(entry: dict[str, Any], submission: dict[str, Any] | None = None) -> str:
    handle = (entry.get("handle") or (submission or {}).get("github_handle") or "").strip()
    if not handle:
        raise ZenodoPublishError(f"Verified entry {entry.get('problem_id')} is missing a contributor handle.")
    return handle


def _entry_title(entry: dict[str, Any]) -> str:
    title = (entry.get("title") or "").strip()
    return title or str(entry.get("problem_id"))


def _payload(submission: dict[str, Any]) -> dict[str, Any]:
    payload = submission.get("payload") or {}
    return payload if isinstance(payload, dict) else {}


def _references_of(entry: dict[str, Any], submission: dict[str, Any]) -> list[str]:
    refs: list[str] = []
    for source in (submission.get("references") or [], _payload(submission).get("references") or []):
        if isinstance(source, list):
            for item in source:
                if isinstance(item, str) and item.strip() and item.strip() not in refs:
                    refs.append(item.strip())
    return refs


def related_identifier_from_reference(ref: str) -> dict[str, str] | None:
    value = ref.strip()
    if not value:
        return None
    doi = None
    lower = value.lower()
    for prefix in ("https://doi.org/", "http://doi.org/", "https://dx.doi.org/", "http://dx.doi.org/"):
        if lower.startswith(prefix):
            doi = value[len(prefix):].strip()
            break
    if doi is None and re.match(r"^10\.\d{4,}/\S+$", value):
        doi = value
    if doi:
        return {
            "identifier": doi,
            "relation": "cites",
            "scheme": "doi",
            "resource_type": "publication-article",
        }
    arxiv = None
    for prefix in ("https://arxiv.org/abs/", "http://arxiv.org/abs/", "https://arxiv.org/pdf/", "http://arxiv.org/pdf/"):
        if lower.startswith(prefix):
            arxiv = value[len(prefix):].removesuffix(".pdf").strip()
            break
    if arxiv is None:
        match = re.match(r"^(?:arXiv:)?((?:\d{4}\.\d{4,5})|(?:[a-z-]+(?:\.[A-Za-z-]+)?/\d{7}))(?:v\d+)?$", value, re.I)
        if match:
            arxiv = match.group(1)
    if arxiv:
        return {
            "identifier": f"arXiv:{arxiv}",
            "relation": "cites",
            "scheme": "arxiv",
            "resource_type": "publication-article",
        }
    if lower.startswith("https://") or lower.startswith("http://"):
        return {
            "identifier": value,
            "relation": "cites",
            "scheme": "url",
            "resource_type": "other",
        }
    return None


def commit_url(sha: str) -> str:
    return f"{REPO_URL}/commit/{sha}"


def problem_url(problem_id: str) -> str:
    return f"{SITE}/problems/#{problem_id}"


def blob_url(sha: str, rel: str) -> str:
    return f"{REPO_URL}/blob/{sha}/{rel}"


def _html_paragraphs(chunks: Iterable[str]) -> str:
    parts = []
    for chunk in chunks:
        text = " ".join(chunk.split())
        if text:
            parts.append(f"<p>{_inline_html(text)}</p>")
    return "".join(parts)


def _inline_html(text: str) -> str:
    # Escape, then restore simple markdown-like ticks as <code>.
    escaped = html.escape(text, quote=False)
    return re.sub(r"`([^`]+)`", lambda m: f"<code>{m.group(1)}</code>", escaped)


def _keywords(entries: list[dict[str, Any]]) -> list[str]:
    keys: list[str] = []

    def add(value: str | None) -> None:
        if value and value not in keys:
            keys.append(value)

    for entry in entries:
        add(entry.get("problem_id"))
        add(entry.get("field"))
        add(entry.get("subfield"))
        add(entry.get("domain"))
        if entry.get("kind") == "lean4":
            add("Lean 4")
            add("formal verification")
        elif entry.get("kind") == "machine":
            add("machine verification")
    add("Unsolved Science")
    add("reproducible research")
    return keys


def _creators(entries: list[dict[str, Any]], submissions: list[dict[str, Any]]) -> list[dict[str, str]]:
    handles: list[str] = []
    for entry, submission in zip(entries, submissions):
        handle = _entry_handle(entry, submission)
        if handle not in handles:
            handles.append(handle)
    creators = [{"name": handle, "affiliation": CONTRIBUTOR_AFFILIATION} for handle in handles]
    creators.append({"name": COLLECTIVE_NAME, "affiliation": COLLECTIVE_AFFILIATION})
    return creators


def _related_identifiers(
    entries: list[dict[str, Any]],
    submissions: list[dict[str, Any]],
    sha: str,
    release_tag: str | None,
) -> list[dict[str, str]]:
    items: list[dict[str, str]] = [
        {
            "identifier": VERIFIED_URL,
            "relation": "isDocumentedBy",
            "scheme": "url",
            "resource_type": "other",
        },
        {
            "identifier": commit_url(sha),
            "relation": "isDerivedFrom",
            "scheme": "url",
            "resource_type": "software",
        },
    ]
    if release_tag:
        items.append(
            {
                "identifier": f"{REPO_URL}/releases/tag/{quote(release_tag, safe='')}",
                "relation": "isDerivedFrom",
                "scheme": "url",
                "resource_type": "software",
            }
        )
    problem_ids = []
    for entry in entries:
        pid = entry["problem_id"]
        if pid not in problem_ids:
            problem_ids.append(pid)
            items.append(
                {
                    "identifier": problem_url(pid),
                    "relation": "isSupplementTo",
                    "scheme": "url",
                    "resource_type": "other",
                }
            )
    seen = {(i["scheme"], i["identifier"]) for i in items}
    for entry, submission in zip(entries, submissions):
        for ref in _references_of(entry, submission):
            item = related_identifier_from_reference(ref)
            if item and (item["scheme"], item["identifier"]) not in seen:
                seen.add((item["scheme"], item["identifier"]))
                items.append(item)
    return items


def metadata_title(entries: list[dict[str, Any]], all_verified: bool, release_tag: str | None, sha: str) -> str:
    if all_verified:
        label = release_tag or sha[:12]
        count = len(entries)
        problems = len({e["problem_id"] for e in entries})
        return f"Unsolved Science verified breakthroughs ({label}, {count} results across {problems} problems)"
    entry = entries[0]
    pid = entry["problem_id"]
    title = _entry_title(entry)
    if len(entries) == 1:
        return f"{title} ({pid})"
    return f"{title} ({pid}, {len(entries)} verified contributions)"


def build_metadata(
    entries: list[dict[str, Any]],
    submissions: list[dict[str, Any]],
    *,
    sha: str,
    all_verified: bool,
    release_tag: str | None,
) -> dict[str, Any]:
    title = metadata_title(entries, all_verified, release_tag, sha)
    if all_verified:
        description_bits = [
            "Reproducible snapshot of every machine-verified breakthrough listed on "
            f"{VERIFIED_URL} at GitHub commit {sha}"
            + (f" (release {release_tag})" if release_tag else "")
            + f". The archive contains {len(entries)} Lean 4 or registered-verifier "
            f"results across {len({e['problem_id'] for e in entries})} open problems, "
            "with original submission records and artifacts so anyone can inspect or reproduce them.",
            "Prepared by the Unsolved Science Collective. Original credit belongs to each listed contributor.",
        ]
        upload_type = "dataset"
        publication_type = None
    else:
        entry = entries[0]
        submission = submissions[0]
        payload = _payload(submission)
        result = (payload.get("result") or entry.get("summary") or "").strip()
        lead = result or _entry_title(entry)
        if lead and not lead.endswith((".", "!", "?")):
            lead += "."
        description_bits = [
            f"Reproducible technical report for the Unsolved Science verified breakthrough {entry['problem_id']}: "
            f"{lead}",
        ]
        if payload.get("scope"):
            description_bits.append(f"Scope: {payload['scope']}")
        handles = ", ".join(_entry_handle(e, s) for e, s in zip(entries, submissions))
        description_bits.append(
            f"Original contributor{'s' if len(entries) > 1 else ''}: {handles}. "
            f"Prepared by the {COLLECTIVE_NAME}. Source: {VERIFIED_URL} and GitHub commit {sha}."
        )
        upload_type = "publication"
        publication_type = "technicalnote"

    metadata: dict[str, Any] = {
        "title": title,
        "upload_type": upload_type,
        "description": _html_paragraphs(description_bits),
        "creators": _creators(entries, submissions),
        "access_right": "open",
        "license": LICENSE_ID,
        "keywords": _keywords(entries),
        "related_identifiers": _related_identifiers(entries, submissions, sha, release_tag),
        "language": "eng",
        "version": release_tag.lstrip("v") if release_tag else "1.0.0",
        "notes": (
            f"Canonical source: {commit_url(sha)}. "
            f"Credit the original contributor GitHub handle(s) together with the {COLLECTIVE_NAME}."
        ),
    }
    if publication_type:
        metadata["publication_type"] = publication_type
    return metadata


FORBIDDEN_ATTRIBUTION = (
    "maintainers@unsolved.science",
    "unsolved maintainer",
    "modibo",
    "okidoki9903@",
)


def validate_metadata(metadata: dict[str, Any]) -> None:
    required = ("title", "upload_type", "description", "creators", "access_right", "license")
    missing = [key for key in required if not metadata.get(key)]
    if missing:
        raise ZenodoPublishError(f"Zenodo metadata is missing required fields: {', '.join(missing)}")
    if metadata["license"] != LICENSE_ID:
        raise ZenodoPublishError(f"Zenodo license must be {LICENSE_ID}, got {metadata['license']!r}.")
    if metadata["access_right"] != "open":
        raise ZenodoPublishError("Zenodo access_right must be 'open'.")
    creators = metadata["creators"]
    if not isinstance(creators, list) or not creators:
        raise ZenodoPublishError("Zenodo metadata needs at least one creator.")
    names = [c.get("name", "") for c in creators]
    if COLLECTIVE_NAME not in names:
        raise ZenodoPublishError(f"Zenodo creators must include {COLLECTIVE_NAME!r}.")
    if len(names) < 2:
        raise ZenodoPublishError("Zenodo creators must credit the original contributor and the Collective.")
    blob = json.dumps(metadata, ensure_ascii=False).lower()
    for needle in FORBIDDEN_ATTRIBUTION:
        if needle in blob:
            raise ZenodoPublishError("Zenodo metadata must not include personal maintainer names or emails.")
    related = metadata.get("related_identifiers") or []
    identifiers = {item.get("identifier") for item in related}
    if VERIFIED_URL not in identifiers:
        raise ZenodoPublishError("Zenodo metadata must link to https://unsolvedscience.org/verified/.")
    if not any(isinstance(i, str) and "/commit/" in i for i in identifiers):
        raise ZenodoPublishError("Zenodo metadata must link the exact source commit SHA.")


def build_readme(
    entries: list[dict[str, Any]],
    submissions: list[dict[str, Any]],
    *,
    sha: str,
    all_verified: bool,
    release_tag: str | None,
    title: str,
    files_by_entry: list[list[str]],
) -> str:
    lines: list[str] = [f"# {title}", ""]
    if all_verified:
        label = release_tag or sha[:12]
        lines += [
            "Reproducible snapshot of every machine-verified breakthrough listed on "
            f"[unsolvedscience.org/verified]({VERIFIED_URL}).",
            "",
            f"- Showcase: {VERIFIED_URL}",
            f"- Source commit: [`{sha}`]({commit_url(sha)})",
        ]
        if release_tag:
            lines.append(f"- GitHub release: [{release_tag}]({REPO_URL}/releases/tag/{release_tag})")
        lines += [
            f"- Maintained by: {COLLECTIVE_NAME}",
            f"- License: [CC BY 4.0]({LICENSE_URL})",
            "",
            "Original credit belongs to each listed contributor. This package is prepared for a Zenodo deposit so the snapshot can receive an official DOI.",
            "",
            "## Contents",
            "",
            f"{len(entries)} verified results across {len({e['problem_id'] for e in entries})} problems (label: {label}).",
            "",
            "| Problem | Contributor | Kind | Title |",
            "|---|---|---|---|",
        ]
        for entry, submission in zip(entries, submissions):
            handle = _entry_handle(entry, submission)
            title_cell = _entry_title(entry).replace("|", "/")
            lines.append(
                f"| [{entry['problem_id']}]({problem_url(entry['problem_id'])}) | "
                f"[{handle}](https://github.com/{handle}) | {entry.get('kind', '')} | {title_cell} |"
            )
        lines += [
            "",
            "Each problem directory contains the original submission record, proof or verifier artifacts, and a short README.",
            "",
            "## How to reproduce",
            "",
            f"Clone [{REPO_URL}]({REPO_URL}) at commit `{sha}` (or a later `main` that contains this snapshot) and follow the `how_to_reproduce` commands in each submission record. Lean 4 proofs can also be checked with `python tools/lean_check.py`.",
            "",
        ]
    else:
        entry = entries[0]
        submission = submissions[0]
        payload = _payload(submission)
        handle = _entry_handle(entry, submission)
        lines += [
            f"Reproducible technical report for the Unsolved Science verified breakthrough **{entry['problem_id']}**.",
            "",
            f"- Problem: [{entry['problem_id']} · {_entry_title(entry)}]({problem_url(entry['problem_id'])})",
            f"- Showcase: {VERIFIED_URL}",
            f"- Original contributor: [{handle}](https://github.com/{handle})",
            f"- Maintained by: {COLLECTIVE_NAME}",
            f"- Proof commit (canonical): [`{sha}`]({commit_url(sha)})",
            f"- License: [CC BY 4.0]({LICENSE_URL})",
            "",
            "This package is prepared for a Zenodo deposit so the result can receive an official DOI.",
            "",
            "## Result",
            "",
            (payload.get("result") or entry.get("summary") or "").strip() or "_See the submission record._",
            "",
        ]
        if payload.get("method"):
            lines += ["## Method", "", str(payload["method"]).strip(), ""]
        if payload.get("scope"):
            lines += ["## Scope", "", str(payload["scope"]).strip(), ""]
        key_numbers = payload.get("key_numbers")
        if isinstance(key_numbers, dict) and key_numbers:
            lines += ["## Key numbers", "", "| Check | Value |", "|---|---|"]
            for key, value in key_numbers.items():
                lines.append(f"| `{html.escape(str(key), quote=False)}` | {value} |")
            lines.append("")
        commands = payload.get("how_to_reproduce")
        lines += [
            "## How to reproduce",
            "",
            f"From a clone of [{REPO_URL}]({REPO_URL}) at commit `{sha}` or later `main`:",
            "",
        ]
        if isinstance(commands, list) and commands:
            lines.append("```bash")
            lines.extend(str(cmd) for cmd in commands)
            lines.append("```")
            lines.append("")
        else:
            if entry.get("proof_path"):
                lines += [
                    "```bash",
                    f"python tools/lean_check.py {entry['proof_path']}",
                    "```",
                    "",
                ]
            else:
                lines += [
                    f"See the submission record (`{Path(entry['submission_path']).name}`) for the verifier payload and follow the problem's registered verifier.",
                    "",
                ]
        lines += ["## Package contents", ""]
        for name in files_by_entry[0]:
            lines.append(f"- `{name}`")
        lines += [
            "- `README.md` — this report",
            "- `metadata.json` — Zenodo metadata used to mint the DOI",
            "- `verified-entry.json` — the `/verified` feed record for this result",
            "",
            "## Citation",
            "",
            "Until a DOI is minted, cite:",
            "",
            "```bibtex",
            f"@misc{{unsolvedscience_{entry['problem_id']}_{handle}_{entry.get('date', '')[:4] or '2026'},",
            f"  author       = {{{{{handle}}}}},",
            f"  title        = {{{{{entry['problem_id']}: {_entry_title(entry)}}}}},",
            f"  year         = {{{(entry.get('date') or '2026')[:4]}}},",
            "  howpublished = {{Unsolved Science}},",
            f"  url          = {{{VERIFIED_URL}}},",
            f"  note         = {{Verified contribution. Contributor: @{handle}. Source commit: {sha}.}}",
            "}",
            "```",
            "",
            "After the Zenodo upload, replace this with the DOI citation returned by Zenodo.",
            "",
        ]
        refs = _references_of(entry, submission)
        if refs:
            lines += ["## References", ""]
            for ref in refs:
                lines.append(f"- {ref}")
            lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def write_deterministic_zip(path: Path, files: dict[str, bytes], prefix: str) -> str:
    """Write a reproducible zip and return its SHA-256 hex digest."""
    path.parent.mkdir(parents=True, exist_ok=True)
    prefix = prefix.strip("/")
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for arcname in sorted(files):
            data = files[arcname]
            full = f"{prefix}/{arcname}" if prefix else arcname
            info = zipfile.ZipInfo(full, date_time=ZIP_EPOCH)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o644 << 16
            zf.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    raw = buf.getvalue()
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def dump_json(data: Any) -> bytes:
    return (json.dumps(data, indent=2, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8")


def bundle_slug(
    entries: list[dict[str, Any]],
    *,
    all_verified: bool,
    release_tag: str | None,
    sha: str,
) -> str:
    if all_verified:
        label = release_tag or sha[:12]
        safe = re.sub(r"[^A-Za-z0-9._-]+", "-", label).strip("-") or sha[:12]
        return f"unsolved-science-verified-{safe}"
    entry = entries[0]
    if len(entries) == 1:
        stem = Path(entry["submission_path"]).stem
        return f"{entry['problem_id']}-{stem}"
    return f"{entry['problem_id']}-verified"


def build_bundle(
    root: Path,
    entries: list[dict[str, Any]],
    *,
    sha: str,
    all_verified: bool,
    release_tag: str | None,
    output_dir: Path,
) -> dict[str, Any]:
    submissions = [load_submission(root, entry) for entry in entries]
    metadata = build_metadata(
        entries, submissions, sha=sha, all_verified=all_verified, release_tag=release_tag
    )
    validate_metadata(metadata)
    slug = bundle_slug(entries, all_verified=all_verified, release_tag=release_tag, sha=sha)
    title = metadata["title"]

    files: dict[str, bytes] = {}
    files_by_entry: list[list[str]] = []
    if all_verified or len(entries) > 1:
        for entry, submission in zip(entries, submissions):
            stem = Path(entry["submission_path"]).stem
            folder = f"{entry['problem_id']}/{stem}"
            collected = collect_entry_files(root, entry)
            names = []
            for arcname, data in collected:
                dest = f"{folder}/{arcname}"
                files[dest] = data
                names.append(dest)
            files[f"{folder}/verified-entry.json"] = dump_json(entry)
            names.append(f"{folder}/verified-entry.json")
            files_by_entry.append(names)
        files["verified.json"] = dump_json(
            {
                "updated_at": sha,
                "source_commit": sha,
                "release_tag": release_tag,
                "note": "Snapshot of web/data/verified.json entries packaged for this deposit.",
                "entries": entries,
            }
        )
    else:
        collected = collect_entry_files(root, entries[0])
        names = []
        for arcname, data in collected:
            files[arcname] = data
            names.append(arcname)
        files["verified-entry.json"] = dump_json(entries[0])
        names.append("verified-entry.json")
        files_by_entry.append(names)

    readme = build_readme(
        entries,
        submissions,
        sha=sha,
        all_verified=all_verified,
        release_tag=release_tag,
        title=title,
        files_by_entry=files_by_entry,
    )
    files["README.md"] = readme.encode("utf-8")
    files["metadata.json"] = dump_json({"metadata": metadata})

    output_dir.mkdir(parents=True, exist_ok=True)
    zip_path = output_dir / f"{slug}.zip"
    digest = write_deterministic_zip(zip_path, files, slug)
    metadata_path = output_dir / "metadata.json"
    metadata_path.write_bytes(files["metadata.json"])
    readme_path = output_dir / "README.md"
    readme_path.write_text(readme, encoding="utf-8")
    return {
        "slug": slug,
        "title": title,
        "zip_path": str(zip_path),
        "metadata_path": str(metadata_path),
        "readme_path": str(readme_path),
        "sha256": digest,
        "file_count": len(files),
        "files": sorted(files),
        "metadata": metadata,
        "entries": [
            {
                "problem_id": e["problem_id"],
                "handle": _entry_handle(e, s),
                "kind": e.get("kind"),
                "submission_path": e["submission_path"],
            }
            for e, s in zip(entries, submissions)
        ],
        "source_commit": sha,
        "release_tag": release_tag,
    }


def redact(text: str, token: str | None) -> str:
    if not token:
        return text
    return text.replace(token, "***")


def default_http_request(
    method: str,
    url: str,
    *,
    headers: dict[str, str] | None = None,
    body: bytes | None = None,
    content_type: str | None = None,
    token: str | None = None,
    timeout: int = 60,
) -> tuple[int, Any]:
    req_headers = dict(headers or {})
    if token:
        req_headers["Authorization"] = f"Bearer {token}"
    if content_type:
        req_headers["Content-Type"] = content_type
    request = Request(url, data=body, headers=req_headers, method=method.upper())
    try:
        with urlopen(request, timeout=timeout) as response:
            raw = response.read()
            status = getattr(response, "status", 200)
    except HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace") if exc.fp else ""
        raise ZenodoPublishError(
            redact(
                f"Zenodo API {method.upper()} {url} failed with HTTP {exc.code}: {err_body or exc.reason}",
                token,
            )
        ) from exc
    except URLError as exc:
        raise ZenodoPublishError(redact(f"Zenodo API request failed: {exc.reason}", token)) from exc
    if not raw:
        return status, {}
    try:
        return status, json.loads(raw.decode("utf-8"))
    except json.JSONDecodeError:
        return status, raw.decode("utf-8", errors="replace")


def deposit_on_zenodo(
    bundle: dict[str, Any],
    *,
    token: str,
    sandbox: bool,
    publish: bool,
    http_request: HttpRequest = default_http_request,
) -> dict[str, Any]:
    base = ZENODO_SANDBOX if sandbox else ZENODO_PROD
    status, created = http_request("POST", base, body=b"{}", content_type="application/json", token=token)
    if not isinstance(created, dict) or "id" not in created:
        raise ZenodoPublishError(f"Zenodo did not return a deposition id (HTTP {status}): {created!r}")
    dep_id = created["id"]
    links = created.get("links") or {}
    bucket = links.get("bucket")
    if not bucket:
        raise ZenodoPublishError(f"Zenodo deposition {dep_id} is missing a bucket upload URL.")
    zip_path = Path(bundle["zip_path"])
    filename = zip_path.name
    upload_url = f"{bucket.rstrip('/')}/{quote(filename)}"
    http_request(
        "PUT",
        upload_url,
        body=zip_path.read_bytes(),
        content_type="application/octet-stream",
        token=token,
    )
    status, updated = http_request(
        "PUT",
        f"{base.rstrip('/')}/{dep_id}",
        body=json.dumps({"metadata": bundle["metadata"]}, ensure_ascii=False).encode("utf-8"),
        content_type="application/json",
        token=token,
    )
    record = updated if isinstance(updated, dict) else created
    if publish:
        status, record = http_request(
            "POST",
            f"{base.rstrip('/')}/{dep_id}/actions/publish",
            token=token,
        )
        if not isinstance(record, dict):
            raise ZenodoPublishError(f"Zenodo publish returned an unexpected body (HTTP {status}).")
    doi = _extract_doi(record)
    url = _extract_url(record, sandbox=sandbox, dep_id=dep_id, published=publish)
    return {
        "deposition_id": dep_id,
        "doi": doi,
        "url": url,
        "published": publish,
        "sandbox": sandbox,
        "environment": "sandbox" if sandbox else "production",
        "record": {
            "id": dep_id,
            "doi": doi,
            "links": (record.get("links") if isinstance(record, dict) else None),
        },
    }


def _extract_doi(record: dict[str, Any]) -> str | None:
    if not isinstance(record, dict):
        return None
    if isinstance(record.get("doi"), str) and record["doi"]:
        return record["doi"]
    metadata = record.get("metadata") or {}
    if isinstance(metadata.get("doi"), str) and metadata["doi"]:
        return metadata["doi"]
    reserved = metadata.get("prereserve_doi") or record.get("prereserve_doi") or {}
    if isinstance(reserved, dict) and reserved.get("doi"):
        return str(reserved["doi"])
    return None


def _extract_url(record: dict[str, Any], *, sandbox: bool, dep_id: Any, published: bool) -> str:
    links = (record.get("links") if isinstance(record, dict) else None) or {}
    for key in ("latest_html", "record_html", "html"):
        if links.get(key):
            return str(links[key])
    host = "https://sandbox.zenodo.org" if sandbox else "https://zenodo.org"
    if published:
        return f"{host}/records/{dep_id}"
    return f"{host}/uploads/{dep_id}"


def append_github_summary(result: dict[str, Any]) -> None:
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not path:
        return
    mode = "dry-run" if result.get("dry_run") else (
        f"{result.get('environment', 'production')} "
        + ("published" if result.get("published") else "draft")
    )
    lines = [
        "## Zenodo deposit",
        "",
        f"- **Mode:** {mode}",
        f"- **Title:** {result.get('title', '')}",
        f"- **Bundle:** `{result.get('zip_path', '')}`",
        f"- **SHA-256:** `{result.get('sha256', '')}`",
        f"- **Source commit:** `{result.get('source_commit', '')}`",
    ]
    if result.get("doi"):
        lines.append(f"- **DOI:** `{result['doi']}`")
        lines.append(f"- **DOI URL:** https://doi.org/{result['doi']}")
    if result.get("url"):
        lines.append(f"- **Zenodo URL:** {result['url']}")
    if result.get("dry_run"):
        lines.append("- No network calls were made.")
    if result.get("skipped"):
        lines.append(f"- Skipped: {result['skipped']}")
    Path(path).write_text("\n".join(lines) + "\n", encoding="utf-8") if not Path(path).exists() else Path(path).open("a", encoding="utf-8").write("\n".join(lines) + "\n")


def format_console_report(result: dict[str, Any]) -> str:
    if result.get("dry_run"):
        lines = [
            "Dry run complete (no network calls).",
            f"  Title:  {result['title']}",
            f"  Bundle: {result['zip_path']}",
            f"  SHA-256: {result['sha256']}",
            f"  Metadata: {result['metadata_path']}",
            f"  Source commit: {result['source_commit']}",
            f"  Entries: {len(result.get('entries') or [])}",
        ]
    else:
        state = "published" if result.get("published") else "draft"
        env = result.get("environment", "production")
        lines = [
            f"Zenodo deposit created ({env}, {state}).",
            f"  Title:  {result['title']}",
            f"  Bundle: {result['zip_path']}",
            f"  SHA-256: {result['sha256']}",
        ]
        if result.get("url"):
            lines.append(f"  Zenodo URL: {result['url']}")
        if result.get("doi"):
            lines.append(f"  DOI: {result['doi']}")
            lines.append(f"  DOI URL: https://doi.org/{result['doi']}")
        if not result.get("published"):
            lines.append("  The deposition is a draft. Open the Zenodo URL and click Publish to mint the permanent DOI, or re-run with --publish.")
    return "\n".join(lines)


def verified_entries_for_sync(root: Path) -> list[dict[str, Any]]:
    """Prefer a live showcase scan when `root` is this repository; else the committed feed."""
    try:
        import build_community as bc
    except ImportError:
        bc = None
    if bc is not None and root.resolve() == Path(bc.ROOT).resolve():
        payload = bc.verified_showcase()
        entries = list(payload.get("entries") or [])
        if entries:
            return entries
    payload = load_verified(root)
    return list(payload["entries"])


def _record_hits(body: Any) -> list[dict[str, Any]]:
    if isinstance(body, list):
        return [item for item in body if isinstance(item, dict)]
    if not isinstance(body, dict):
        return []
    hits = body.get("hits")
    if isinstance(hits, dict) and isinstance(hits.get("hits"), list):
        return [item for item in hits["hits"] if isinstance(item, dict)]
    if isinstance(body.get("hits"), list):
        return [item for item in body["hits"] if isinstance(item, dict)]
    if "doi" in body or "metadata" in body or "id" in body:
        return [body]
    return []


def _record_mentions_problem(record: dict[str, Any], problem_id: str, problem_href: str) -> bool:
    blob = json.dumps(record, ensure_ascii=False)
    if problem_href in blob:
        return True
    # Problem IDs are token-like (PHYS-0005); require a boundary-ish match.
    return re.search(rf"(?<![A-Za-z0-9-]){re.escape(problem_id)}(?![A-Za-z0-9-])", blob) is not None


def existing_zenodo_doi(
    problem_id: str,
    *,
    token: str | None,
    sandbox: bool,
    http_request: HttpRequest,
) -> dict[str, Any] | None:
    """Return a published (or prereserved) DOI already filed on Zenodo for this problem, if any."""
    records_base = ZENODO_RECORDS_SANDBOX if sandbox else ZENODO_RECORDS_PROD
    deposit_base = ZENODO_SANDBOX if sandbox else ZENODO_PROD
    problem_href = problem_url(problem_id)
    queries = (
        f'related.identifier:"{problem_href}"',
        f'"{problem_id}" AND "unsolvedscience.org"',
    )
    for query in queries:
        url = f"{records_base}?q={quote(query)}&size=20&all_versions=false"
        try:
            _status, body = http_request("GET", url, token=token or None)
        except ZenodoPublishError:
            continue
        for record in _record_hits(body):
            if not _record_mentions_problem(record, problem_id, problem_href):
                continue
            doi = _extract_doi(record)
            if not doi:
                continue
            rec_url = _extract_url(record, sandbox=sandbox, dep_id=record.get("id"), published=True)
            return {
                "doi": doi,
                "url": rec_url,
                "deposition_id": record.get("id"),
                "source": "records",
                "published": True,
            }
    if not token:
        return None
    url = f"{deposit_base}?q={quote(problem_id)}&size=25"
    try:
        _status, body = http_request("GET", url, token=token)
    except ZenodoPublishError:
        return None
    for record in _record_hits(body):
        if not _record_mentions_problem(record, problem_id, problem_href):
            continue
        doi = _extract_doi(record)
        if not doi:
            continue
        # Prefer a published deposition; otherwise keep looking, then accept a draft DOI.
        published = bool(record.get("submitted") or record.get("doi") or (record.get("state") == "done"))
        rec_url = _extract_url(record, sandbox=sandbox, dep_id=record.get("id"), published=published)
        if published:
            return {
                "doi": doi,
                "url": rec_url,
                "deposition_id": record.get("id"),
                "source": "depositions",
                "published": True,
            }
    return None


def _git_env() -> dict[str, str]:
    env = os.environ.copy()
    env.update(
        {
            "GIT_AUTHOR_NAME": REGISTRY_COMMITTER_NAME,
            "GIT_AUTHOR_EMAIL": REGISTRY_COMMITTER_EMAIL,
            "GIT_COMMITTER_NAME": REGISTRY_COMMITTER_NAME,
            "GIT_COMMITTER_EMAIL": REGISTRY_COMMITTER_EMAIL,
        }
    )
    return env


def _run_git(args: list[str], *, root: Path, env: dict[str, str] | None = None, check: bool = False) -> subprocess.CompletedProcess[str]:
    return subprocess.run(args, cwd=root, env=env or os.environ.copy(), check=check, capture_output=True, text=True)


def commit_registry_update(
    root: Path,
    new_records: dict[str, dict[str, Any]],
    message: str,
    *,
    retries: int = 4,
    git_run=None,
    sleep: Callable[[float], None] | None = None,
) -> bool:
    """Commit and push new DOI records as Unsolved Maintainer.

    Re-reads `origin/main` on every attempt so a busy auto-merge queue cannot
    reject the push. New records are merged into the latest registry on main
    (they never overwrite an existing problem_id). Returns True if a commit
    was pushed.
    """
    if not new_records:
        return False
    run = git_run or (lambda args, **kw: _run_git(args, root=root, **kw))
    pause = sleep or time.sleep
    env = _git_env()
    if REGISTRY_SKIP_MARKER not in message:
        message = message.rstrip() + f"\n\n{REGISTRY_SKIP_MARKER}"
    last_err = ""
    for attempt in range(max(1, retries)):
        fetched = run(["git", "fetch", "origin", "main"], env=env)
        if fetched.returncode != 0:
            last_err = fetched.stderr or fetched.stdout
            pause(2 + attempt)
            continue
        checked = run(["git", "checkout", "--detach", "origin/main"], env=env)
        if checked.returncode != 0:
            last_err = checked.stderr or checked.stdout
            pause(2 + attempt)
            continue
        registry = dois.load_doi_registry(root)
        changed = False
        for pid, rec in new_records.items():
            if dois.has_doi(registry, pid):
                continue
            dois.record_doi(
                registry,
                pid,
                doi=str(rec["doi"]),
                doi_url=str(rec.get("doi_url") or rec.get("url") or ""),
                published=str(rec.get("published") or dois.utc_today()),
                record_id=rec.get("record_id"),
                concept_doi=rec.get("concept_doi"),
                environment=rec.get("environment"),
            )
            changed = True
        if not changed:
            return False
        dois.save_doi_registry(root, registry)
        rel = dois.DOI_REL.as_posix()
        added = run(["git", "add", "--", rel], env=env)
        if added.returncode != 0:
            last_err = added.stderr or added.stdout
            pause(2 + attempt)
            continue
        staged = run(["git", "diff", "--cached", "--quiet"], env=env)
        if staged.returncode == 0:
            return False
        committed = run(["git", "commit", "-m", message], env=env)
        if committed.returncode != 0:
            last_err = committed.stderr or committed.stdout
            pause(2 + attempt)
            continue
        pushed = run(["git", "push", "origin", "HEAD:main"], env=env)
        if pushed.returncode == 0:
            return True
        last_err = pushed.stderr or pushed.stdout
        pause(2 + attempt)
    raise ZenodoPublishError(
        f"Recorded DOIs locally but failed to push the registry update after {retries} attempts: {last_err}"
    )


def sync_missing_dois(
    root: Path,
    *,
    sha: str,
    output_dir: Path,
    dry_run: bool,
    sandbox: bool,
    publish: bool,
    max_per_run: int,
    commit_registry: bool,
    token: str | None,
    http_request: HttpRequest,
) -> dict[str, Any]:
    if max_per_run < 1:
        raise ZenodoPublishError("--max-per-run must be at least 1")
    registry = dois.load_doi_registry(root)
    entries = verified_entries_for_sync(root)
    missing = dois.missing_problem_ids(entries, registry)
    planned = missing[:max_per_run]
    leftover = missing[max_per_run:]
    actions: list[dict[str, Any]] = []
    minted = 0
    reused = 0
    errors: list[str] = []

    if dry_run:
        result = {
            "sync_missing": True,
            "dry_run": True,
            "published": False,
            "sandbox": sandbox,
            "environment": "sandbox" if sandbox else "production",
            "doi": None,
            "url": None,
            "title": "DOI registry sync (dry run)",
            "missing": missing,
            "planned": planned,
            "deferred": leftover,
            "actions": [{"problem_id": pid, "action": "would-mint"} for pid in planned],
            "minted": 0,
            "reused": 0,
            "registry_updated": False,
            "committed": False,
            "source_commit": sha,
            "zip_path": "",
            "sha256": "",
            "metadata_path": "",
            "entries": [e for e in entries if e.get("problem_id") in set(planned)],
        }
        return result

    assert token, "token is required when not dry-running sync-missing"
    for pid in planned:
        if dois.has_doi(registry, pid):
            actions.append({"problem_id": pid, "action": "skipped-already-recorded"})
            continue
        try:
            existing = existing_zenodo_doi(
                pid, token=token, sandbox=sandbox, http_request=http_request
            )
        except ZenodoPublishError as exc:
            existing = None
            errors.append(f"{pid}: lookup failed: {exc}")
        if existing and existing.get("doi") and existing.get("published"):
            rec = dois.record_doi(
                registry,
                pid,
                doi=str(existing["doi"]),
                doi_url=str(existing.get("url") or ""),
                published=dois.utc_today(),
                environment="sandbox" if sandbox else "production",
            )
            reused += 1
            actions.append(
                {
                    "problem_id": pid,
                    "action": "reused",
                    "doi": rec["doi"],
                    "url": rec["doi_url"],
                    "source": existing.get("source"),
                }
            )
            continue
        try:
            matched = select_entries({"entries": entries}, pid, False)
            bundle = build_bundle(
                root,
                matched,
                sha=sha,
                all_verified=False,
                release_tag=None,
                output_dir=output_dir / pid,
            )
            deposited = deposit_on_zenodo(
                bundle,
                token=token,
                sandbox=sandbox,
                publish=publish,
                http_request=http_request,
            )
            doi = deposited.get("doi")
            if not doi:
                raise ZenodoPublishError(f"Zenodo did not return a DOI for {pid}")
            # Only published DOIs are recorded in the official registry, so a
            # draft cannot block a later permanent mint.
            if not publish:
                actions.append(
                    {
                        "problem_id": pid,
                        "action": "drafted",
                        "doi": doi,
                        "url": deposited.get("url"),
                        "deposition_id": deposited.get("deposition_id"),
                        "zip_path": bundle.get("zip_path"),
                    }
                )
                continue
            rec = dois.record_doi(
                registry,
                pid,
                doi=str(doi),
                doi_url=str(deposited.get("url") or ""),
                published=dois.utc_today(),
                record_id=deposited.get("deposition_id"),
                environment="sandbox" if sandbox else "production",
            )
            minted += 1
            actions.append(
                {
                    "problem_id": pid,
                    "action": "published",
                    "doi": rec["doi"],
                    "url": rec["doi_url"],
                    "deposition_id": deposited.get("deposition_id"),
                    "zip_path": bundle.get("zip_path"),
                }
            )
        except ZenodoPublishError as exc:
            errors.append(f"{pid}: {exc}")
            actions.append({"problem_id": pid, "action": "error", "error": str(exc)})

    registry_updated = bool(minted or reused)
    committed = False
    if registry_updated:
        dois.save_doi_registry(root, registry)
        dois.patch_verified_feed_dois(root, registry)
        if commit_registry:
            new_records = {
                pid: rec
                for pid, rec in (registry.get("entries") or {}).items()
                if any(a.get("problem_id") == pid and a.get("doi") and a.get("action") in {"published", "reused"} for a in actions)
            }
            committed = commit_registry_update(
                root,
                new_records,
                "Record Zenodo DOIs for newly verified results.",
            )

    result = {
        "sync_missing": True,
        "dry_run": False,
        "published": bool(publish and minted),
        "sandbox": sandbox,
        "environment": "sandbox" if sandbox else "production",
        "doi": actions[-1]["doi"] if actions and actions[-1].get("doi") else None,
        "url": actions[-1]["url"] if actions and actions[-1].get("url") else None,
        "title": "DOI registry sync",
        "missing": missing,
        "planned": planned,
        "deferred": leftover,
        "actions": actions,
        "minted": minted,
        "reused": reused,
        "errors": errors,
        "registry_updated": registry_updated,
        "committed": committed,
        "source_commit": sha,
        "zip_path": next((a.get("zip_path") for a in reversed(actions) if a.get("zip_path")), ""),
        "sha256": "",
        "metadata_path": "",
        "entries": [e for e in entries if e.get("problem_id") in set(planned)],
    }
    return result


def format_sync_report(result: dict[str, Any]) -> str:
    lines = []
    if result.get("dry_run"):
        lines.append("DOI sync dry run (no network calls, registry not written).")
    else:
        env = result.get("environment", "production")
        lines.append(f"DOI registry sync complete ({env}).")
    planned = result.get("planned") or []
    missing = result.get("missing") or []
    deferred = result.get("deferred") or []
    lines.append(f"  Missing verified problem IDs: {len(missing)}")
    if planned:
        lines.append(f"  Planned this run (max cap): {', '.join(planned)}")
    else:
        lines.append("  Nothing to mint: every verified problem already has a DOI, or the feed is empty.")
    if deferred:
        lines.append(f"  Deferred to a later run: {', '.join(deferred)}")
    for action in result.get("actions") or []:
        pid = action.get("problem_id", "?")
        kind = action.get("action", "?")
        if action.get("doi"):
            lines.append(f"  - {pid}: {kind} -> {action['doi']}")
        elif action.get("error"):
            lines.append(f"  - {pid}: {kind} ({action['error']})")
        else:
            lines.append(f"  - {pid}: {kind}")
    if result.get("registry_updated"):
        lines.append("  Registry: web/data/dois.json updated.")
    if result.get("committed"):
        lines.append("  Registry commit pushed as Unsolved Maintainer.")
    if result.get("errors"):
        lines.append(f"  Errors: {len(result['errors'])}")
    return "\n".join(lines)


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Package verified Unsolved Science proofs and deposit them on Zenodo."
    )
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--problem-id", help="Verified problem ID to package, e.g. PHYS-0005")
    source.add_argument(
        "--all-verified-release",
        action="store_true",
        help="Package every entry in web/data/verified.json (GitHub release snapshot)",
    )
    source.add_argument(
        "--sync-missing",
        action="store_true",
        help=(
            "Mint (or record existing) Zenodo DOIs for verified problem IDs not yet in "
            "web/data/dois.json, at most --max-per-run per invocation"
        ),
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Build and validate the bundle locally with zero network calls",
    )
    parser.add_argument(
        "--sandbox",
        action="store_true",
        help="Use https://sandbox.zenodo.org instead of production Zenodo",
    )
    publish = parser.add_mutually_exclusive_group()
    publish.add_argument(
        "--draft-only",
        action="store_true",
        help="Create a Zenodo draft for review (default; does not mint the permanent DOI)",
    )
    publish.add_argument(
        "--publish",
        action="store_true",
        help="Publish the deposition and mint the permanent DOI",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path("zenodo-out"),
        help="Directory for the zip, metadata.json, README.md and result JSON (default: zenodo-out)",
    )
    parser.add_argument("--commit", help="Canonical source commit SHA (default: git rev-parse HEAD)")
    parser.add_argument("--release-tag", help="GitHub release tag to record in the metadata")
    parser.add_argument(
        "--max-per-run",
        type=int,
        default=dois.DEFAULT_SYNC_LIMIT,
        help=f"Maximum new DOIs to mint during --sync-missing (default: {dois.DEFAULT_SYNC_LIMIT})",
    )
    parser.add_argument(
        "--commit-registry",
        action="store_true",
        help="Commit and push web/data/dois.json as Unsolved Maintainer after --sync-missing updates",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT_DEFAULT,
        help="Repository root (default: the repo that contains this script)",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None, *, http_request: HttpRequest | None = None) -> int:
    args = parse_args(argv)
    root = args.root.resolve()
    output_dir = args.output_dir if args.output_dir.is_absolute() else (Path.cwd() / args.output_dir)
    try:
        sha = git_commit_sha(root, args.commit)
        if args.sync_missing:
            token = os.environ.get(TOKEN_ENV, "").strip()
            if not args.dry_run and not token:
                print(SYNC_SKIP_TOKEN_MESSAGE)
                result = {
                    "sync_missing": True,
                    "dry_run": False,
                    "skipped": "missing ZENODO_TOKEN",
                    "published": False,
                    "sandbox": bool(args.sandbox),
                    "environment": "sandbox" if args.sandbox else "production",
                    "doi": None,
                    "url": None,
                    "title": "DOI registry sync skipped",
                    "missing": [],
                    "planned": [],
                    "actions": [],
                    "minted": 0,
                    "reused": 0,
                    "registry_updated": False,
                    "committed": False,
                    "source_commit": sha,
                    "zip_path": "",
                    "sha256": "",
                    "metadata_path": "",
                }
                output_dir.mkdir(parents=True, exist_ok=True)
                result_path = output_dir / "zenodo-result.json"
                result_path.write_bytes(dump_json(result))
                result["result_path"] = str(result_path)
                print(format_sync_report(result))
                append_github_summary(result)
                return 0
            # Automatic sync mints permanent DOIs unless the caller asked for a draft or a dry run.
            publish = bool(args.publish or (not args.draft_only and not args.dry_run))
            result = sync_missing_dois(
                root,
                sha=sha,
                output_dir=output_dir,
                dry_run=bool(args.dry_run),
                sandbox=bool(args.sandbox),
                publish=publish and not args.dry_run,
                max_per_run=int(args.max_per_run),
                commit_registry=bool(args.commit_registry) and not args.dry_run,
                token=token or None,
                http_request=http_request or default_http_request,
            )
            output_dir.mkdir(parents=True, exist_ok=True)
            result_path = output_dir / "zenodo-result.json"
            serializable = {k: v for k, v in result.items() if k != "record"}
            result_path.write_bytes(dump_json(serializable))
            result["result_path"] = str(result_path)
            print(format_sync_report(result))
            append_github_summary(result)
            if result.get("errors"):
                for err in result["errors"]:
                    print(f"error: {err}", file=sys.stderr)
                return 1
            return 0

        payload = load_verified(root)
        entries = select_entries(payload, args.problem_id, args.all_verified_release)
        bundle = build_bundle(
            root,
            entries,
            sha=sha,
            all_verified=args.all_verified_release,
            release_tag=args.release_tag,
            output_dir=output_dir,
        )
        result = {
            **bundle,
            "dry_run": bool(args.dry_run),
            "published": False,
            "sandbox": bool(args.sandbox),
            "environment": "sandbox" if args.sandbox else "production",
            "doi": None,
            "url": None,
        }
        if not args.dry_run:
            token = os.environ.get(TOKEN_ENV, "").strip()
            if not token:
                raise ZenodoPublishError(MISSING_TOKEN_MESSAGE)
            deposited = deposit_on_zenodo(
                bundle,
                token=token,
                sandbox=bool(args.sandbox),
                publish=bool(args.publish),
                http_request=http_request or default_http_request,
            )
            result.update(deposited)
            result["dry_run"] = False
        result_path = output_dir / "zenodo-result.json"
        # Do not persist the full metadata twice in a huge result; keep it inspectable.
        serializable = {k: v for k, v in result.items() if k != "record"}
        result_path.write_bytes(dump_json(serializable))
        result["result_path"] = str(result_path)
        report = format_console_report(result)
        print(report)
        append_github_summary(result)
        return 0
    except ZenodoPublishError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
