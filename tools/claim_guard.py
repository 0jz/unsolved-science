"""Friendly first-verified-wins guard for milestone / solution / spec-audit claims.

Used by scripts/verify_submissions.py in pull-request and explicit-file mode. A new
submission is compared with submissions already on main (every submission file that is not
part of the change under review):

* milestone / solution: if the same target (milestone_id, or the whole problem for a
  solution) is already claimed, the check fails with a warm, actionable message. The
  contributor can resubmit as an independent replication ("replication_of": "<id>",
  credited as a replication) or as a stronger result ("supersedes": "<id>", reviewed by a
  maintainer against the verified metrics), or pick an open milestone.
* spec_audit: a second audit of the same problem must list the audits it has read in
  "acknowledges" and describe a different loophole. Near-identical loopholes are flagged
  as duplicates.

Merged history is never re-judged: full-repository runs do not apply this guard.
"""
from __future__ import annotations

import difflib
import json
import pathlib
from typing import Any, Iterable

CLAIM_TYPES = ("milestone", "solution")
SIMILAR_LOOPHOLE = 0.85


def submission_id(rel_path: str) -> str:
    """'submissions/solutions/HLTH-0001/x-y.json' -> 'HLTH-0001/x-y'."""
    p = pathlib.PurePosixPath(rel_path)
    return f"{p.parent.name}/{p.stem}"


def _matches(ref: str, rel_path: str) -> bool:
    ref = str(ref or "").strip().removesuffix(".json")
    if not ref:
        return False
    sid = submission_id(rel_path)
    return ref in (sid, sid.split("/", 1)[1], rel_path.removesuffix(".json"))


def _target(data: dict[str, Any]) -> str | None:
    ctype = data.get("contribution_type")
    if ctype == "milestone":
        return data.get("milestone_id")
    if ctype == "solution":
        return data.get("problem_id")
    return None


def load_existing(paths: Iterable[tuple[str, pathlib.Path]]) -> list[tuple[str, dict[str, Any]]]:
    out = []
    for rel_path, p in paths:
        if "/solutions/" not in f"/{rel_path}":
            continue
        try:
            data = json.loads(p.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            continue
        if isinstance(data, dict):
            out.append((rel_path, data))
    return out


def _thanks(handle: str) -> str:
    return f"Thank you{' @' + handle if handle else ''} for this work, it is genuinely appreciated."


def check(rel_path: str, data: dict[str, Any], existing: list[tuple[str, dict[str, Any]]]) -> tuple[list[str], list[str]]:
    """Return (errors, human_review_notes) for one new submission."""
    errors: list[str] = []
    review: list[str] = []
    ctype = data.get("contribution_type")
    pid = data.get("problem_id")
    handle = str(data.get("github_handle") or "")
    others = [(r, d) for r, d in existing if r != rel_path and d.get("problem_id") == pid]

    for key in ("supersedes", "replication_of"):
        ref = data.get(key)
        if ref and not any(_matches(ref, r) for r, _ in others):
            errors.append(f'"{key}": "{ref}" does not match a merged submission of {pid}. '
                          f'Use the id shown by the guard, e.g. "{pid}/<handle>-<slug>".')

    if ctype in CLAIM_TYPES:
        target = _target(data)
        holders = [r for r, d in others if d.get("contribution_type") == ctype and _target(d) == target
                   and not d.get("replication_of")]
        if holders and target:
            first = holders[0]
            sid = submission_id(first)
            if data.get("replication_of"):
                review.append(f"independent replication of {sid}: credited as a replication once a maintainer confirms it")
            elif data.get("supersedes"):
                review.append(f"claims to supersede {sid} for {target}: a maintainer compares the verified metrics before merging")
            else:
                errors.append(
                    f"{_thanks(handle)} {target} was already claimed by {first} (first verified result wins). "
                    f"Your work can still count: (a) resubmit it as an independent replication / verification by adding "
                    f'"replication_of": "{sid}" (credited as a replication), or (b) if your result is clearly stronger, add '
                    f'"supersedes": "{sid}" and report the improved verified metrics for maintainer review, or '
                    f"(c) target the next open milestone (python tools/unsolved.py brief {pid}).")

    if ctype == "spec_audit":
        audits = [(r, d) for r, d in others if d.get("contribution_type") == "spec_audit"]
        if audits:
            mine = str((data.get("spec_issue") or {}).get("loophole") or "").lower()
            for r, d in audits:
                theirs = str((d.get("spec_issue") or {}).get("loophole") or "").lower()
                if mine and theirs and difflib.SequenceMatcher(None, mine, theirs).ratio() >= SIMILAR_LOOPHOLE:
                    errors.append(f"{_thanks(handle)} This loophole looks like the one already documented in {r}. "
                                  f"If you found a different angle, describe what is new, or extend that audit instead.")
                    break
            acked = data.get("acknowledges") or []
            missing = [submission_id(r) for r, _ in audits if not any(_matches(a, r) for a in acked)]
            if missing and not errors:
                errors.append(
                    f"{_thanks(handle)} {pid} already has merged spec audit(s): {', '.join(missing)}. "
                    f'Please read them and add "acknowledges": {json.dumps(missing)} to confirm your audit covers a '
                    f"different loophole, so reviewers can credit it quickly.")
    return errors, review
