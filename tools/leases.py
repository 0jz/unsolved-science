#!/usr/bin/env python3
"""Soft, GitHub-native work-in-progress leases for Unsolved Science.

Leases are ordinary GitHub Issues labeled ``lease`` with title ``[LEASE] <ID>``.
They are advisory only: they never hard-block a valid pull request, they last a
short TTL (default 2 hours, max 6 hours), and a scheduled workflow closes them
when they expire or when a solution for that problem has already been merged.

Used by ``python tools/unsolved.py claims|claim|release`` and by
``.github/workflows/expire-leases.yml`` (``python tools/leases.py expire``).

Standard library only. Talks to GitHub via ``gh`` or the REST API (urllib).
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from typing import Any, Iterable

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_REPO = "Okidoki9903/unsolved-science"

LEASE_LABEL = "lease"
LEASE_LABEL_COLOR = "FBCA04"
LEASE_LABEL_DESCRIPTION = (
    "Soft, time-limited work-in-progress lease. Advisory only; auto-expires."
)
DEFAULT_TTL_MINUTES = 120
MIN_TTL_MINUTES = 1
MAX_TTL_MINUTES = 360

PROBLEM_ID_RE = re.compile(r"^[A-Z]{2,8}-\d{4,5}$")
PROBLEM_ID_TOKEN_RE = re.compile(r"([A-Za-z]{2,8}-\d{4,5})")
LEASE_TITLE_RE = re.compile(r"^\[LEASE\]\s*([A-Za-z]{2,8}-\d{4,5})\b", re.IGNORECASE)
PR_TITLE_ID_RE = re.compile(r"^\s*\[([A-Za-z]{2,8}-\d{4,5})\]")
PR_BRANCH_ID_RE = re.compile(
    r"^(?:submit|graveyard|lease)/([A-Za-z]{2,8}-\d{4,5})(?:-|$)", re.IGNORECASE
)
JSON_FENCE_RE = re.compile(r"```(?:json)?\s*(\{.*?\})\s*```", re.DOTALL | re.IGNORECASE)

USER_AGENT = "unsolved-science-leases/1.0"


# --------------------------------------------------------------------------- time & ids


def utcnow() -> datetime:
    return datetime.now(timezone.utc).replace(microsecond=0)


def format_utc(dt: datetime) -> str:
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    dt = dt.astimezone(timezone.utc).replace(microsecond=0)
    return dt.strftime("%Y-%m-%dT%H:%M:%SZ")


def parse_utc(value: str | None) -> datetime | None:
    text = str(value or "").strip()
    if not text:
        return None
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(text)
    except ValueError:
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def clamp_ttl(ttl_minutes: int | float | str | None) -> int:
    try:
        value = int(ttl_minutes)  # type: ignore[arg-type]
    except (TypeError, ValueError):
        return DEFAULT_TTL_MINUTES
    return max(MIN_TTL_MINUTES, min(MAX_TTL_MINUTES, value))


def compute_expiry(claimed_at: datetime, ttl_minutes: int) -> datetime:
    return claimed_at + timedelta(minutes=clamp_ttl(ttl_minutes))


def normalize_problem_id(value: str | None) -> str | None:
    text = str(value or "").strip().upper()
    if PROBLEM_ID_RE.fullmatch(text):
        return text
    match = PROBLEM_ID_TOKEN_RE.search(str(value or ""))
    if not match:
        return None
    candidate = match.group(1).upper()
    return candidate if PROBLEM_ID_RE.fullmatch(candidate) else None


# --------------------------------------------------------------------------- lease documents


def lease_title(problem_id: str) -> str:
    pid = normalize_problem_id(problem_id)
    if not pid:
        raise ValueError(f"invalid problem id: {problem_id!r}")
    return f"[LEASE] {pid}"


def parse_lease_title(title: str | None) -> str | None:
    match = LEASE_TITLE_RE.match(str(title or "").strip())
    return normalize_problem_id(match.group(1)) if match else None


def format_lease_body(
    problem_id: str,
    ttl_minutes: int = DEFAULT_TTL_MINUTES,
    claimed_at: datetime | None = None,
    note: str = "",
    expires_at: datetime | None = None,
) -> str:
    pid = normalize_problem_id(problem_id)
    if not pid:
        raise ValueError(f"invalid problem id: {problem_id!r}")
    ttl = clamp_ttl(ttl_minutes)
    claimed = claimed_at or utcnow()
    expires = expires_at or compute_expiry(claimed, ttl)
    payload: dict[str, Any] = {
        "problem_id": pid,
        "ttl_minutes": ttl,
        "claimed_at": format_utc(claimed),
        "expires_at": format_utc(expires),
    }
    cleaned_note = str(note or "").strip()
    if cleaned_note:
        payload["note"] = cleaned_note
    blob = json.dumps(payload, indent=2, ensure_ascii=False)
    return (
        "This is a **soft lease**: advisory only. It never blocks a valid pull "
        "request from someone else, and it auto-expires so problems cannot be squatted.\n\n"
        f"```json\n{blob}\n```\n\n"
        f"To release early: `python tools/unsolved.py release {pid}`\n"
    )


def _extract_json_object(body: str) -> dict[str, Any] | None:
    text = str(body or "")
    fenced = JSON_FENCE_RE.search(text)
    candidates = [fenced.group(1)] if fenced else []
    start = text.find("{")
    end = text.rfind("}")
    if start != -1 and end > start:
        candidates.append(text[start : end + 1])
    for raw in candidates:
        try:
            data = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if isinstance(data, dict):
            return data
    return None


def parse_lease_body(body: str | None, *, title: str = "", created_at: str = "") -> dict[str, Any] | None:
    """Parse lease metadata from an issue body.

    Missing ``expires_at`` falls back to ``claimed_at`` (or the issue
    ``created_at``) plus the default TTL so a malformed issue cannot squat.
    Returns None only when no problem id can be recovered at all.
    """
    data = _extract_json_object(str(body or "")) or {}
    pid = normalize_problem_id(data.get("problem_id")) or parse_lease_title(title)
    if not pid:
        return None
    ttl = clamp_ttl(data.get("ttl_minutes", DEFAULT_TTL_MINUTES))
    claimed = parse_utc(data.get("claimed_at")) or parse_utc(created_at) or utcnow()
    expires = parse_utc(data.get("expires_at")) or compute_expiry(claimed, ttl)
    note = str(data.get("note") or "").strip()
    return {
        "problem_id": pid,
        "ttl_minutes": ttl,
        "claimed_at": format_utc(claimed),
        "expires_at": format_utc(expires),
        "note": note,
    }


def is_expired(lease: dict[str, Any], now: datetime | None = None) -> bool:
    moment = now or utcnow()
    expires = parse_utc(lease.get("expires_at"))
    if expires is None:
        return True
    return moment >= expires


def minutes_left(lease: dict[str, Any], now: datetime | None = None) -> int:
    moment = now or utcnow()
    expires = parse_utc(lease.get("expires_at"))
    if expires is None:
        return 0
    remaining = int((expires - moment).total_seconds() // 60)
    return max(0, remaining)


# --------------------------------------------------------------------------- PRs & solved set


def extract_problem_id_from_pr(
    title: str = "",
    head_ref: str = "",
    filenames: Iterable[str] | None = None,
) -> str | None:
    """Best-effort problem id for an open PR (title convention, then branch, then paths)."""
    match = PR_TITLE_ID_RE.match(title or "")
    if match:
        pid = normalize_problem_id(match.group(1))
        if pid:
            return pid
    branch = PR_BRANCH_ID_RE.match((head_ref or "").strip())
    if branch:
        pid = normalize_problem_id(branch.group(1))
        if pid:
            return pid
    for name in filenames or ():
        parts = pathlib.PurePosixPath(str(name)).parts
        if (
            len(parts) >= 3
            and parts[0] == "submissions"
            and parts[1] in {"solutions", "graveyard"}
        ):
            pid = normalize_problem_id(parts[2])
            if pid:
                return pid
    return None


def merged_solution_ids(root: pathlib.Path | None = None) -> set[str]:
    """Problem ids that already have a merged ``solution`` submission on disk."""
    base = (root or ROOT) / "submissions" / "solutions"
    solved: set[str] = set()
    if not base.exists():
        return solved
    for path in base.glob("*/*.json"):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            continue
        if isinstance(data, dict) and data.get("contribution_type") == "solution":
            pid = normalize_problem_id(data.get("problem_id")) or normalize_problem_id(path.parent.name)
            if pid:
                solved.add(pid)
    return solved


# --------------------------------------------------------------------------- decision / filtering (pure)


@dataclass
class LeaseIssue:
    number: int
    title: str
    body: str = ""
    url: str = ""
    author: str = ""
    created_at: str = ""
    metadata: dict[str, Any] = field(default_factory=dict)

    @property
    def problem_id(self) -> str | None:
        return self.metadata.get("problem_id") or parse_lease_title(self.title)

    @property
    def expires_at(self) -> str:
        return str(self.metadata.get("expires_at") or "")


@dataclass
class OpenPR:
    number: int
    title: str
    url: str = ""
    author: str = ""
    head_ref: str = ""
    filenames: list[str] = field(default_factory=list)

    @property
    def problem_id(self) -> str | None:
        return extract_problem_id_from_pr(self.title, self.head_ref, self.filenames)


def issue_from_raw(raw: dict[str, Any]) -> LeaseIssue | None:
    if raw.get("pull_request"):
        return None
    title = str(raw.get("title") or "")
    body = str(raw.get("body") or "")
    created = str(raw.get("created_at") or raw.get("createdAt") or "")
    meta = parse_lease_body(body, title=title, created_at=created)
    if not meta:
        return None
    author = ""
    user = raw.get("user") or raw.get("author") or {}
    if isinstance(user, dict):
        author = str(user.get("login") or "")
    elif isinstance(user, str):
        author = user
    number = int(raw.get("number") or 0)
    url = str(raw.get("html_url") or raw.get("url") or "")
    return LeaseIssue(
        number=number,
        title=title,
        body=body,
        url=url,
        author=author,
        created_at=created,
        metadata=meta,
    )


def pr_from_raw(raw: dict[str, Any]) -> OpenPR:
    user = raw.get("user") or raw.get("author") or {}
    author = str(user.get("login") or "") if isinstance(user, dict) else str(user or "")
    head = raw.get("head") or {}
    head_ref = str(raw.get("headRefName") or (head.get("ref") if isinstance(head, dict) else "") or "")
    files = raw.get("files") or raw.get("filenames") or []
    names: list[str] = []
    for item in files:
        if isinstance(item, str):
            names.append(item)
        elif isinstance(item, dict):
            names.append(str(item.get("path") or item.get("filename") or ""))
    return OpenPR(
        number=int(raw.get("number") or 0),
        title=str(raw.get("title") or ""),
        url=str(raw.get("html_url") or raw.get("url") or ""),
        author=author,
        head_ref=head_ref,
        filenames=[n for n in names if n],
    )


def active_leases(issues: Iterable[LeaseIssue], now: datetime | None = None) -> list[LeaseIssue]:
    moment = now or utcnow()
    out: list[LeaseIssue] = []
    for issue in issues:
        if issue.problem_id and not is_expired(issue.metadata, moment):
            out.append(issue)
    return out


def expired_or_solved_leases(
    issues: Iterable[LeaseIssue],
    now: datetime | None = None,
    solved_ids: Iterable[str] | None = None,
) -> list[tuple[LeaseIssue, str]]:
    moment = now or utcnow()
    solved = {normalize_problem_id(s) for s in (solved_ids or [])}
    solved.discard(None)
    out: list[tuple[LeaseIssue, str]] = []
    for issue in issues:
        pid = issue.problem_id
        if pid and pid in solved:
            out.append((issue, "solved"))
        elif is_expired(issue.metadata, moment):
            out.append((issue, "expired"))
    return out


@dataclass
class ClaimDecision:
    action: str  # "claim" | "already_yours" | "blocked"
    reasons: list[str] = field(default_factory=list)
    own_lease: LeaseIssue | None = None
    other_leases: list[LeaseIssue] = field(default_factory=list)
    open_prs: list[OpenPR] = field(default_factory=list)
    already_solved: bool = False


def evaluate_claim(
    problem_id: str,
    *,
    solved_ids: Iterable[str] | None = None,
    open_prs: Iterable[OpenPR] | None = None,
    leases: Iterable[LeaseIssue] | None = None,
    caller: str = "",
    force: bool = False,
    now: datetime | None = None,
) -> ClaimDecision:
    pid = normalize_problem_id(problem_id)
    if not pid:
        return ClaimDecision(action="blocked", reasons=[f"invalid problem id: {problem_id!r}"])

    moment = now or utcnow()
    solved = {s for s in (normalize_problem_id(x) for x in (solved_ids or [])) if s}
    matching_prs = [pr for pr in (open_prs or []) if pr.problem_id == pid]
    live = active_leases((issue for issue in (leases or []) if issue.problem_id == pid), moment)
    caller_l = (caller or "").lstrip("@").lower()
    own = next((issue for issue in live if issue.author.lower() == caller_l and caller_l), None)
    others = [issue for issue in live if issue is not own]

    decision = ClaimDecision(
        action="claim",
        own_lease=own,
        other_leases=others,
        open_prs=matching_prs,
        already_solved=pid in solved,
    )
    if own:
        decision.action = "already_yours"
        decision.reasons.append(
            f"you already hold an active soft lease on {pid} until {own.expires_at}"
        )
        return decision

    if decision.already_solved:
        decision.reasons.append(
            f"{pid} already has a merged solution in submissions/solutions/{pid}/"
        )
    if others:
        holders = ", ".join(f"@{i.author or 'unknown'} until {i.expires_at}" for i in others)
        decision.reasons.append(f"{pid} already has an active soft lease ({holders})")
    if matching_prs:
        listed = ", ".join(f"#{pr.number} {pr.title}" for pr in matching_prs)
        decision.reasons.append(f"{pid} already has an open pull request ({listed})")

    if decision.reasons and not force:
        decision.action = "blocked"
    else:
        decision.action = "claim"
    return decision


def inflight_items(
    leases: Iterable[LeaseIssue],
    open_prs: Iterable[OpenPR],
    *,
    problem_id: str | None = None,
    now: datetime | None = None,
) -> list[dict[str, Any]]:
    """Unified in-flight list used by ``claims`` (human and --json)."""
    wanted = normalize_problem_id(problem_id) if problem_id else None
    moment = now or utcnow()
    items: list[dict[str, Any]] = []
    for issue in active_leases(leases, moment):
        pid = issue.problem_id
        if not pid or (wanted and pid != wanted):
            continue
        items.append({
            "problem_id": pid,
            "kind": "lease",
            "number": issue.number,
            "url": issue.url,
            "author": issue.author,
            "claimed_at": issue.metadata.get("claimed_at"),
            "expires_at": issue.expires_at,
            "ttl_minutes": issue.metadata.get("ttl_minutes"),
            "minutes_left": minutes_left(issue.metadata, moment),
            "note": issue.metadata.get("note") or "",
        })
    for pr in open_prs:
        pid = pr.problem_id
        if not pid or (wanted and pid != wanted):
            continue
        items.append({
            "problem_id": pid,
            "kind": "open_pr",
            "number": pr.number,
            "url": pr.url,
            "author": pr.author,
            "title": pr.title,
            "head_ref": pr.head_ref,
        })
    items.sort(key=lambda it: (it["problem_id"], 0 if it["kind"] == "lease" else 1, it["number"]))
    return items


def inflight_problem_ids(items: Iterable[dict[str, Any]]) -> list[str]:
    seen: list[str] = []
    for item in items:
        pid = item.get("problem_id")
        if pid and pid not in seen:
            seen.append(pid)
    return seen


# --------------------------------------------------------------------------- GitHub I/O


def upstream_repo() -> str:
    return (
        os.environ.get("UNSOLVED_UPSTREAM_REPO")
        or os.environ.get("GITHUB_REPOSITORY")
        or DEFAULT_REPO
    )


def _token() -> str:
    return os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or ""


def _gh_path() -> str | None:
    override = os.environ.get("UNSOLVED_GH")
    if override is not None:
        return override if override and pathlib.Path(override).exists() else None
    return shutil.which("gh")


def _gh_ready(gh: str | None) -> bool:
    if not gh:
        return False
    proc = subprocess.run([gh, "auth", "status"], capture_output=True, text=True)
    return proc.returncode == 0


def _api_error(status: int, body: str, path: str) -> RuntimeError:
    return RuntimeError(f"GitHub API {status} on {path}: {body.strip() or 'no body'}")


def api_request(method: str, path: str, payload: dict[str, Any] | None = None) -> Any:
    """GET/POST/PATCH/DELETE ``/repos/...`` or a rooted API path.

    Prefers ``GH_TOKEN``/``GITHUB_TOKEN`` (Actions), then ``gh api``, then
    unauthenticated urllib for GET-only public reads.
    """
    method = method.upper()
    rel = path if path.startswith("/") else "/" + path
    token = _token()
    if token:
        return _urllib_request(method, rel, payload, token)
    gh = _gh_path()
    if _gh_ready(gh):
        return _gh_api(gh, method, rel, payload)
    if method != "GET":
        raise RuntimeError(
            "GitHub authentication required (install GitHub CLI and run `gh auth login`, "
            "or set GH_TOKEN)."
        )
    return _urllib_request(method, rel, payload, token="")


def _urllib_request(method: str, rel: str, payload: dict[str, Any] | None, token: str) -> Any:
    url = "https://api.github.com" + rel
    data = None if payload is None else json.dumps(payload).encode("utf-8")
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": USER_AGENT,
        "X-GitHub-Api-Version": "2022-11-28",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            raw = resp.read()
            return json.loads(raw.decode("utf-8")) if raw else None
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8", errors="replace")
        raise _api_error(exc.code, body, rel) from exc


def _gh_api(gh: str, method: str, rel: str, payload: dict[str, Any] | None) -> Any:
    args = [gh, "api", "-X", method, rel.lstrip("/")]
    if payload is not None:
        args.extend(["--input", "-"])
    proc = subprocess.run(
        args,
        input=json.dumps(payload) if payload is not None else None,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh api {method} {rel} failed: {proc.stderr.strip() or proc.stdout.strip()}")
    text = proc.stdout.strip()
    return json.loads(text) if text else None


def api_paginate(path: str, params: dict[str, Any] | None = None) -> list[Any]:
    query = dict(params or {})
    query.setdefault("per_page", 100)
    out: list[Any] = []
    page = 1
    while True:
        query["page"] = page
        rel = path + ("&" if "?" in path else "?") + urllib.parse.urlencode(query)
        chunk = api_request("GET", rel) or []
        if not isinstance(chunk, list):
            raise RuntimeError(f"expected a list from {rel}")
        out.extend(chunk)
        if len(chunk) < int(query["per_page"]):
            break
        page += 1
        if page > 50:
            break
    return out


def current_login() -> str:
    data = api_request("GET", "/user")
    if not isinstance(data, dict) or not data.get("login"):
        raise RuntimeError("could not determine the authenticated GitHub login")
    return str(data["login"])


def fetch_open_lease_issues(repo: str | None = None) -> list[LeaseIssue]:
    owner_repo = repo or upstream_repo()
    raw = api_paginate(f"/repos/{owner_repo}/issues", {"state": "open", "labels": LEASE_LABEL})
    issues: list[LeaseIssue] = []
    for item in raw:
        if not isinstance(item, dict):
            continue
        parsed = issue_from_raw(item)
        if parsed:
            issues.append(parsed)
    return issues


def fetch_open_prs(repo: str | None = None) -> list[OpenPR]:
    owner_repo = repo or upstream_repo()
    raw = api_paginate(f"/repos/{owner_repo}/pulls", {"state": "open"})
    return [pr_from_raw(item) for item in raw if isinstance(item, dict)]


def ensure_lease_label(repo: str | None = None) -> None:
    owner_repo = repo or upstream_repo()
    payload = {
        "name": LEASE_LABEL,
        "color": LEASE_LABEL_COLOR,
        "description": LEASE_LABEL_DESCRIPTION,
    }
    try:
        api_request("POST", f"/repos/{owner_repo}/labels", payload)
        return
    except RuntimeError as exc:
        msg = str(exc)
        # 422 = already exists; try an update so color/description stay correct.
        if "422" not in msg and "already_exists" not in msg.lower():
            raise
    try:
        api_request("PATCH", f"/repos/{owner_repo}/labels/{LEASE_LABEL}", payload)
    except RuntimeError:
        pass


def create_lease_issue(
    problem_id: str,
    ttl_minutes: int = DEFAULT_TTL_MINUTES,
    note: str = "",
    repo: str | None = None,
    claimed_at: datetime | None = None,
) -> dict[str, Any]:
    owner_repo = repo or upstream_repo()
    ensure_lease_label(owner_repo)
    body = format_lease_body(problem_id, ttl_minutes=ttl_minutes, claimed_at=claimed_at, note=note)
    data = api_request(
        "POST",
        f"/repos/{owner_repo}/issues",
        {"title": lease_title(problem_id), "body": body, "labels": [LEASE_LABEL]},
    )
    if not isinstance(data, dict):
        raise RuntimeError("GitHub did not return the created issue")
    return data


def comment_on_issue(number: int, body: str, repo: str | None = None) -> None:
    owner_repo = repo or upstream_repo()
    api_request("POST", f"/repos/{owner_repo}/issues/{int(number)}/comments", {"body": body})


def close_issue(number: int, repo: str | None = None) -> None:
    owner_repo = repo or upstream_repo()
    api_request("PATCH", f"/repos/{owner_repo}/issues/{int(number)}", {"state": "closed"})


def close_lease(issue: LeaseIssue, reason: str, repo: str | None = None) -> None:
    pid = issue.problem_id or "this problem"
    if reason == "solved":
        comment = (
            f"Lease closed: a solution for `{pid}` has already been merged, "
            "so this soft lease is no longer needed."
        )
    else:
        comment = (
            "Lease expired. This soft lease has passed its TTL and is now closed "
            "so the problem is free to claim again."
        )
    comment_on_issue(issue.number, comment, repo=repo)
    close_issue(issue.number, repo=repo)


# --------------------------------------------------------------------------- CLI used by unsolved.py and the expire workflow


def _print_inflight(items: list[dict[str, Any]], problem_id: str | None) -> None:
    if not items:
        if problem_id:
            print(f"{problem_id} is free to claim (no active lease, no open PR).")
        else:
            print("Nothing in flight (no active leases, no open problem PRs).")
        return
    ids = inflight_problem_ids(items)
    print(f"In flight ({len(ids)} problem{'s' if len(ids) != 1 else ''}):\n")
    current = ""
    for item in items:
        pid = item["problem_id"]
        prefix = f"  {pid:12s}" if pid != current else " " * 14
        current = pid
        if item["kind"] == "lease":
            left = item.get("minutes_left")
            note = f"  — {item['note']}" if item.get("note") else ""
            author = f"@{item['author']}" if item.get("author") else "unknown"
            print(f"{prefix} lease    {author:20s} expires {item['expires_at']}  ({left}m left){note}")
            if item.get("url"):
                print(f"{'':14s} {item['url']}")
        else:
            author = f"@{item['author']}" if item.get("author") else "unknown"
            print(f"{prefix} open PR  {author:20s} #{item['number']}  {item.get('title') or ''}")
            if item.get("url"):
                print(f"{'':14s} {item['url']}")
    print(
        "\nSoft leases are advisory only and never block a valid PR. "
        "Expired leases are ignored automatically."
    )


def cmd_claims(args: argparse.Namespace) -> int:
    wanted = normalize_problem_id(args.id) if getattr(args, "id", "") else None
    if getattr(args, "id", "") and not wanted:
        print(f"invalid problem id: {args.id!r}", file=sys.stderr)
        return 1
    try:
        issues = fetch_open_lease_issues()
        prs = fetch_open_prs()
    except RuntimeError as exc:
        print(f"failed to list in-flight work: {exc}", file=sys.stderr)
        return 1
    items = inflight_items(issues, prs, problem_id=wanted)
    if getattr(args, "json", False):
        payload = {
            "generated_at": format_utc(utcnow()),
            "problem_ids": inflight_problem_ids(items),
            "items": items,
        }
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0
    _print_inflight(items, wanted)
    return 0


def _problem_exists(problem_id: str, root: pathlib.Path | None = None) -> bool:
    # Avoid importing unsolved.py (heavy); walk the catalog shards directly.
    manifest = (root or ROOT) / "web" / "data" / "catalog_manifest.json"
    if not manifest.exists():
        return True
    try:
        data = json.loads(manifest.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return True
    for shard in data.get("shards") or []:
        path = (root or ROOT) / "web" / str(shard.get("path") or "").lstrip("./")
        if not path.exists():
            continue
        try:
            entries = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        for item in entries:
            if str(item.get("id") or "").upper() == problem_id:
                return True
    return False


def cmd_claim(args: argparse.Namespace) -> int:
    pid = normalize_problem_id(args.problem_id)
    if not pid:
        print(f"invalid problem id: {args.problem_id!r}", file=sys.stderr)
        return 1
    requested_ttl = args.ttl if getattr(args, "ttl", None) is not None else DEFAULT_TTL_MINUTES
    ttl = clamp_ttl(requested_ttl)
    if ttl != requested_ttl:
        print(f"TTL clamped to {ttl} minutes (allowed range: {MIN_TTL_MINUTES}–{MAX_TTL_MINUTES}).")
    if not _problem_exists(pid):
        print(f"Problem not found in the catalog: {pid}", file=sys.stderr)
        return 1
    try:
        login = current_login()
        issues = fetch_open_lease_issues()
        prs = fetch_open_prs()
    except RuntimeError as exc:
        print(f"failed to reach GitHub: {exc}", file=sys.stderr)
        return 1
    decision = evaluate_claim(
        pid,
        solved_ids=merged_solution_ids(ROOT),
        open_prs=prs,
        leases=issues,
        caller=login,
        force=bool(getattr(args, "force", False)),
    )
    if decision.action == "already_yours" and decision.own_lease:
        issue = decision.own_lease
        print(
            f"You already hold the soft lease on {pid} until {issue.expires_at} "
            f"({minutes_left(issue.metadata)}m left)."
        )
        if issue.url:
            print(f"  {issue.url}")
        print(f"  release early: python tools/unsolved.py release {pid}")
        return 0
    if decision.action == "blocked":
        print(
            f"{pid} is already in flight (this is a soft lease: a valid PR is never hard-blocked)."
        )
        for reason in decision.reasons:
            print(f"  - {reason}")
        for issue in decision.other_leases:
            if issue.url:
                print(f"    {issue.url}")
        for pr in decision.open_prs:
            if pr.url:
                print(f"    {pr.url}")
        print("Pass --force to claim anyway, or pick another problem:")
        print("  python tools/unsolved.py claims --json")
        return 1
    try:
        created = create_lease_issue(
            pid, ttl_minutes=ttl, note=getattr(args, "note", "") or ""
        )
    except RuntimeError as exc:
        print(f"failed to open the lease issue: {exc}", file=sys.stderr)
        return 1
    url = created.get("html_url") or created.get("url") or ""
    meta = parse_lease_body(created.get("body") or "", title=created.get("title") or "")
    expires = (meta or {}).get("expires_at") or ""
    print(f"Claimed {pid} for {ttl} minutes (soft lease, advisory only).")
    if url:
        print(f"  issue:   {url}")
    if expires:
        print(f"  expires: {expires}")
    print(f"  release: python tools/unsolved.py release {pid}")
    return 0


def cmd_release(args: argparse.Namespace) -> int:
    pid = normalize_problem_id(args.problem_id)
    if not pid:
        print(f"invalid problem id: {args.problem_id!r}", file=sys.stderr)
        return 1
    try:
        login = current_login()
        issues = fetch_open_lease_issues()
    except RuntimeError as exc:
        print(f"failed to reach GitHub: {exc}", file=sys.stderr)
        return 1
    mine = [
        issue
        for issue in issues
        if issue.problem_id == pid and issue.author.lower() == login.lower()
    ]
    if not mine:
        others = [issue for issue in active_leases(issues) if issue.problem_id == pid]
        print(f"No open lease for {pid} owned by @{login}.")
        if others:
            holders = ", ".join(f"@{i.author} (#{i.number})" for i in others)
            print(f"  currently held by {holders}")
        return 1
    for issue in mine:
        try:
            comment_on_issue(
                issue.number,
                f"Lease released early by @{login}. `{pid}` is free to claim again.",
            )
            close_issue(issue.number)
        except RuntimeError as exc:
            print(f"failed to close #{issue.number}: {exc}", file=sys.stderr)
            return 1
        print(f"Released lease for {pid} (#{issue.number}).")
    return 0


def cmd_expire(args: argparse.Namespace) -> int:
    now = utcnow()
    try:
        ensure_lease_label()
        issues = fetch_open_lease_issues()
    except RuntimeError as exc:
        print(f"failed to list leases: {exc}", file=sys.stderr)
        return 1
    solved = merged_solution_ids(ROOT)
    targets = expired_or_solved_leases(issues, now=now, solved_ids=solved)
    if not targets:
        print("No leases to close.")
        return 0
    closed: list[str] = []
    errors = 0
    for issue, reason in targets:
        try:
            close_lease(issue, reason)
            closed.append(f"#{issue.number} {reason}")
        except RuntimeError as exc:
            print(f"failed to close #{issue.number}: {exc}", file=sys.stderr)
            errors += 1
    print("Closed {0} lease(s): {1}".format(len(closed), ", ".join(closed) or "none"))
    return 1 if errors else 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="leases", description="Soft lease maintenance for Unsolved Science")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p_exp = sub.add_parser("expire", help="Close expired or already-solved lease issues")
    p_exp.set_defaults(func=cmd_expire)
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
