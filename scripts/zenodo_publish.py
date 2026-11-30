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
import zipfile
from pathlib import Path
from typing import Any, Callable, Iterable
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen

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
        result: dict[str, Any] = {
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
        if "metadata" in serializable:
            # metadata is already written to metadata.json; keep a copy in the result too.
            pass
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
