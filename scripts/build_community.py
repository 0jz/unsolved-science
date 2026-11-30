#!/usr/bin/env python3
"""Build web/data/leaderboard.json and merge dead ends into web/data/graveyard.json.

Data-driven and deterministic (same repository state -> byte-identical output):
  * Reference/baseline entries (clearly marked "reference": true):
      - unsolved-ci-reference: the 3 reference verifier runs, re-executed here on the
        example inputs in verifiers/ (the build fails if a reference baseline breaks);
      - reference-audit: the curated dead ends in web/data/graveyard.json and the
        audited flagship specs.
  * Real contributors: every file in submissions/solutions/**/*.json and
    submissions/graveyard/**/*.json that passes tools/submission_lib.check_submission
    (schema, catalog, verifier) is credited:
      solution +500, milestone +150, spec_audit +50, reduction +40, dead_end +20.
  * Graveyard: curated entries are preserved; every valid dead-end submission is
    (re)generated with a stable id (DEAD-<PROBLEM-ID>-<file stem>), deduplicated by id.
    Removing a submission file removes its generated entry on the next build.

Certificates are content-addressed: payload_sha256 = SHA-256 of the canonical
certificate body (which embeds the SHA-256 of the submission and of the verifier).
They are Ed25519-SIGNED ONLY when the UNSOLVED_ED25519_PRIVATE_KEY environment variable
is set (hex or base64 32-byte seed, or PEM). Otherwise signature_scheme says "none".
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import pathlib
import sys
from collections import Counter
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import submission_lib as sl  # noqa: E402
from unsolved import VERIFIER_MAP  # noqa: E402

WEB_DATA = ROOT / "web" / "data"
GRAVEYARD_PATH = WEB_DATA / "graveyard.json"
LEADERBOARD_PATH = WEB_DATA / "leaderboard.json"
FLAGSHIP_PATH = WEB_DATA / "shards" / "flagship.json"
SEED_DATE = "2026-11-28"
REFERENCE_BASELINES = [
    ("CS-0001", "verifiers/cs-0001-matmul-rank/example_strassen_2x2.json", "Strassen 2x2 exact tensor verification (rank 7)"),
    ("PHYS-0001", "verifiers/phys-0001-qldpc/example_steane_7_1_3.json", "Steane [[7,1,3]] exact GF(2) CSS check with exact distance"),
    ("HLTH-0001", "verifiers/hlth-0001-nowcasting/example_baseline_submission.json", "Nowcasting reference baseline (public dev set, WIS <= 25)"),
]
TYPE_LABEL = {"solution": "Solution", "milestone": "Milestone", "spec_audit": "Spec audit", "reduction": "Reduction", "dead_end": "Dead end"}


# --------------------------------------------------------------------------- signing
class Signer:
    def __init__(self) -> None:
        self.key = None
        self.public_hex = None
        raw = os.environ.get("UNSOLVED_ED25519_PRIVATE_KEY", "").strip()
        if not raw:
            return
        try:
            from cryptography.hazmat.primitives import serialization
            from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
        except ImportError:
            sys.exit("UNSOLVED_ED25519_PRIVATE_KEY is set but the 'cryptography' package is missing (pip install cryptography)")
        if raw.startswith("-----BEGIN"):
            key = serialization.load_pem_private_key(raw.encode(), password=None)
        else:
            try:
                seed = bytes.fromhex(raw)
            except ValueError:
                seed = base64.b64decode(raw)
            if len(seed) != 32:
                sys.exit("UNSOLVED_ED25519_PRIVATE_KEY must be a 32-byte seed (64 hex chars or base64) or a PEM key")
            key = Ed25519PrivateKey.from_private_bytes(seed)
        if not isinstance(key, Ed25519PrivateKey):
            sys.exit("UNSOLVED_ED25519_PRIVATE_KEY is not an Ed25519 key")
        self.key = key
        self.public_hex = key.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw).hex()

    @property
    def enabled(self) -> bool:
        return self.key is not None

    def certificate(self, body: dict[str, Any]) -> dict[str, Any]:
        body = {"schema": "unsolved.science/certificate/v2", **body}
        digest = sl.sha256_hex(sl.canonical_json(body))
        cert = {**body, "payload_sha256": digest}
        if self.key is not None:
            cert["signature_scheme"] = "Ed25519 over payload_sha256 (hex, UTF-8)"
            cert["public_key_ed25519"] = self.public_hex
            cert["signature"] = self.key.sign(digest.encode()).hex()  # Ed25519 is deterministic
        else:
            cert["signature_scheme"] = "none (unsigned SHA-256 content hash; signing key not configured)"
        return cert


# --------------------------------------------------------------------------- helpers
def load_json(path: pathlib.Path, default: Any) -> Any:
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else default


def write_if_changed(path: pathlib.Path, obj: Any) -> bool:
    text = json.dumps(obj, indent=2, ensure_ascii=False) + "\n"
    if path.exists() and path.read_text(encoding="utf-8") == text:
        return False
    path.write_text(text, encoding="utf-8")
    return True


def verifier_for(pid: str) -> pathlib.Path | None:
    script = VERIFIER_MAP.get(pid.upper())
    return script if script and script.exists() else None


def reference_entries(signer: Signer, curated_graveyard: list[dict[str, Any]], audited_specs: int) -> list[dict[str, Any]]:
    baselines = []
    for pid, example, title in REFERENCE_BASELINES:
        script = verifier_for(pid)
        payload = json.loads((ROOT / example).read_text(encoding="utf-8"))
        code, report, tail = sl.run_verifier(script, payload)
        if code != 0:
            sys.exit(f"Reference baseline broke for {pid}: {tail}")
        baselines.append({
            "problem_id": pid, "title": title, "adapter": report.get("adapter", ""),
            "contribution_type": "reference_baseline", "machine_verified": True,
            "certificate": signer.certificate({
                "handle": "unsolved-ci-reference", "problem_id": pid, "role": "reference_baseline",
                "submission_path": example, "submission_sha256": sl.sha256_hex(sl.canonical_json(payload)),
                "verifier_script": sl.rel(script), "verifier_sha256": sl.sha256_hex(script.read_bytes()),
                "issued_at": SEED_DATE,
            }),
        })
    ref_dead = [g for g in curated_graveyard if g.get("contributor") == "reference-audit"]
    audits = [{
        "problem_id": g["problem_id"], "title": f"Dead-end documented: {g['approach'][:72]}",
        "adapter": "graveyard_entry", "contribution_type": "dead_end", "machine_verified": False,
        "certificate": signer.certificate({
            "handle": "reference-audit", "problem_id": g["problem_id"], "role": "dead_end_audit",
            "submission_path": f"web/data/graveyard.json#{g['id']}", "submission_sha256": sl.sha256_hex(sl.canonical_json(g)),
            "issued_at": g.get("date", SEED_DATE),
        }),
    } for g in ref_dead]
    return [
        {
            "handle": "unsolved-ci-reference", "display_name": "Unsolved Reference Verifier", "reference": True,
            "badge": "Reference Baseline",
            "bio": "Reference entry, not a competitor: the CI harness re-runs every machine verifier on its known-good example input.",
            "favorite_models": ["Exact Rational Kernel", "GF(2) Gaussian Engine", "WIS Benchmark"],
            "domains": sorted({sl.catalog()[b["problem_id"]]["domain"] for b in baselines}),
            "verified_baselines": baselines, "points": 50 * len(baselines),
            "solved_count": 0, "milestones_verified": 0, "baseline_checks": len(baselines),
            "spec_audits": 0, "dead_ends_logged": 0, "reductions_created": 0,
        },
        {
            "handle": "reference-audit", "display_name": "Unsolved Spec & Dead-End Audit", "reference": True,
            "badge": "Reference Audit",
            "bio": f"Reference entry, not a competitor: {len(ref_dead)} curated dead ends and {audited_specs} hand-audited flagship specifications.",
            "favorite_models": ["Literature Audit", "Adversarial Spec Review"],
            "domains": sorted({g.get("domain", "") for g in ref_dead if g.get("domain")}),
            "verified_baselines": audits, "points": sl.POINTS["dead_end"] * len(ref_dead),
            "solved_count": 0, "milestones_verified": 0, "baseline_checks": 0,
            "spec_audits": audited_specs, "dead_ends_logged": len(ref_dead), "reductions_created": 0,
        },
    ]


BADGES = [("solution", "Solver"), ("milestone", "Milestone Hunter"), ("reduction", "Reducer"),
          ("spec_audit", "Spec Auditor"), ("dead_end", "Graveyard Cartographer")]


def contributor_entries(valid: list[sl.Result], signer: Signer) -> list[dict[str, Any]]:
    by_handle: dict[str, list[sl.Result]] = {}
    for r in valid:
        by_handle.setdefault(r.data["github_handle"].lower(), []).append(r)
    out = []
    for key in sorted(by_handle):
        rs = sorted(by_handle[key], key=lambda r: (r.data["date"], r.path))
        handle = rs[-1].data["github_handle"]
        types = Counter(r.contribution_type for r in rs)
        models = Counter(m for r in rs for m in r.data["models_or_engines"])
        records = []
        for r in rs:
            text = r.data.get("summary") or r.data.get("approach", "")
            body = {
                "handle": handle, "problem_id": r.data["problem_id"], "role": r.contribution_type,
                "submission_path": r.path, "submission_sha256": r.submission_sha256, "issued_at": r.data["date"],
            }
            if r.verifier_report is not None:
                body.update({"verifier_script": r.verifier_script, "verifier_sha256": r.verifier_sha256,
                             "verifier_result": {k: r.verifier_report[k] for k in ("record_status", "code_parameters", "distance_status", "mean_wis", "rank") if k in r.verifier_report}})
            records.append({
                "problem_id": r.data["problem_id"],
                "title": f"{'Independent replication' if r.data.get('replication_of') else TYPE_LABEL[r.contribution_type]}: {text[:72]}",
                "adapter": (r.verifier_report or {}).get("adapter", "maintainer_review"),
                "contribution_type": r.contribution_type,
                "machine_verified": r.verifier_report is not None,
                "certificate": signer.certificate(body),
            })
        points = sum(sl.points_for(r.data) for r in rs)
        badge = next(label for t, label in BADGES if types.get(t))
        problems = sorted({r.data["problem_id"] for r in rs})
        agents = Counter(r.data["agent"] for r in rs if r.data.get("agent"))
        out.append({
            "handle": handle, "display_name": handle, "reference": False, "badge": badge,
            "avatar_url": f"https://github.com/{handle}.png?size=80",
            "agents": [a for a, _ in sorted(agents.items(), key=lambda kv: (-kv[1], kv[0]))][:3],
            "last_active": rs[-1].data["date"],
            "bio": f"{len(rs)} merged contribution(s) across {len(problems)} problem(s): {', '.join(problems[:6])}.",
            "favorite_models": [m for m, _ in sorted(models.items(), key=lambda kv: (-kv[1], kv[0]))][:6],
            "domains": sorted({sl.catalog()[p]["domain"] for p in problems}),
            "verified_baselines": records, "points": points,
            "solved_count": types["solution"], "milestones_verified": types["milestone"],
            "baseline_checks": sum(1 for r in rs if r.verifier_report is not None),
            "spec_audits": types["spec_audit"], "dead_ends_logged": types["dead_end"],
            "reductions_created": types["reduction"],
        })
    return out


def graveyard_entries(valid: list[sl.Result]) -> list[dict[str, Any]]:
    out = []
    for r in valid:
        if r.contribution_type != "dead_end":
            continue
        d = r.data
        prob = sl.catalog()[d["problem_id"]]
        entry = {
            "id": f"DEAD-{d['problem_id']}-{pathlib.Path(r.path).stem}",
            "problem_id": d["problem_id"], "domain": prob["domain"], "subfield": prob["subfield"],
            "approach": d["approach"], "reason": d["reason"], "category": d["category"],
            "contributor": d["github_handle"], "agent": d.get("agent", ""),
            "model": ", ".join(d["models_or_engines"]), "date": d["date"],
            "source_submission": r.path, "submission_sha256": r.submission_sha256,
        }
        if d.get("reference_url"):
            entry["reference_url"] = d["reference_url"]
        out.append(entry)
    return sorted(out, key=lambda e: e["id"])


def progress_summary(valid: list[sl.Result], graveyard: list[dict[str, Any]]) -> dict[str, Any]:
    """Honest global progress: no reference baselines, no catalogue padding.

    solved       distinct problems with a merged, verified `solution` (verifier record or maintainer-confirmed)
    in_progress  distinct unsolved problems with a verified milestone, a merged reduction / spec audit,
                 or at least one documented dead end (curated or contributed)
    open         everything else in the catalogue
    """
    total = len(sl.catalog())
    solved = {r.data["problem_id"] for r in valid if r.contribution_type == "solution"}
    milestone_p = {r.data["problem_id"] for r in valid if r.contribution_type == "milestone"} - solved
    other_p = {r.data["problem_id"] for r in valid if r.contribution_type in ("reduction", "spec_audit")}
    dead_p = {g["problem_id"] for g in graveyard if g.get("problem_id") in sl.catalog()}
    in_progress = (milestone_p | other_p | dead_p) - solved
    open_n = total - len(solved) - len(in_progress)
    pct = lambda n: round(100 * n / total, 2) if total else 0.0  # noqa: E731
    return {
        "total_problems": total,
        "solved": len(solved), "solved_pct": pct(len(solved)),
        "in_progress": len(in_progress), "in_progress_pct": pct(len(in_progress)),
        "open": open_n, "open_pct": pct(open_n),
        "verified_solutions": sum(1 for r in valid if r.contribution_type == "solution"),
        "verified_milestones": sum(1 for r in valid if r.contribution_type == "milestone"),
        "problems_with_milestones": len(milestone_p),
        "problems_with_dead_ends": len(dead_p - solved),
        "dead_ends_documented": len(graveyard),
        "definitions": {
            "solved": "A merged solution that the problem's verifier accepts as a new record, or that a maintainer confirmed solves the stated problem. Reference baselines never count.",
            "in_progress": "Unsolved problems with a verified milestone, a merged reduction or spec audit, or at least one documented dead end.",
            "open": "No verified progress yet.",
        },
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Build leaderboard.json and graveyard.json from submissions/")
    ap.add_argument("--strict", action="store_true", help="exit 1 if any submission file is invalid")
    args = ap.parse_args()

    signer = Signer()
    graveyard = load_json(GRAVEYARD_PATH, [])
    curated = [g for g in graveyard if "source_submission" not in g]
    flagship = load_json(FLAGSHIP_PATH, [])
    audited_specs = sum(1 for p in flagship if p.get("spec_audit") == "verified_spec")

    results = [sl.check_submission(p, verifier_for) for p in sl.all_submission_files()]
    valid = [r for r in results if r.ok]
    for r in results:
        if not r.ok:
            print(f"Skipping invalid submission {r.path}: {'; '.join(r.errors)}", file=sys.stderr)

    generated = graveyard_entries(valid)
    curated_ids = {g["id"] for g in curated}
    merged = curated + [g for g in generated if g["id"] not in curated_ids]
    gy_changed = write_if_changed(GRAVEYARD_PATH, merged)

    refs = reference_entries(signer, curated, audited_specs)
    people = contributor_entries(valid, signer)
    contributors = sorted(people, key=lambda c: (-c["points"], c["handle"].lower())) + refs
    dates = [r.data["date"] for r in valid] + [SEED_DATE]
    progress = progress_summary(valid, merged)
    payload = {
        "updated_at": max(dates),
        "scoring_rules": {
            "verified_solution": sl.POINTS["solution"],
            "verified_milestone": sl.POINTS["milestone"],
            "anti_loophole_spec_audit": sl.POINTS["spec_audit"],
            "documented_dead_end": sl.POINTS["dead_end"],
            "milestone_reduction": sl.POINTS["reduction"],
            "independent_replication": sl.POINTS["replication"],
        },
        "certificates": {
            "content_addressing": "SHA-256 of canonical JSON (submission, verifier script and certificate body)",
            "signed": signer.enabled,
            "signature_scheme": "Ed25519" if signer.enabled else "none",
            "public_key_ed25519": signer.public_hex,
        },
        "note": (
            "Built by scripts/build_community.py from merged files in submissions/. "
            "Solutions and milestones on problems with a machine verifier are re-verified on every build; "
            "spec audits, reductions and dead ends are credited after maintainer review and merge. "
            "Entries marked as reference are baselines, not competitors. "
            + ("Certificates are Ed25519-signed." if signer.enabled else "Certificates are SHA-256 content hashes (not signed yet).")
        ),
        "progress": progress,
        "contributors": contributors,
    }
    lb_changed = write_if_changed(LEADERBOARD_PATH, payload)
    print(f"Leaderboard: {len(people)} contributor(s) + {len(refs)} reference entries "
          f"({'updated' if lb_changed else 'unchanged'}); graveyard: {len(curated)} curated + "
          f"{len(generated)} from submissions ({'updated' if gy_changed else 'unchanged'}); "
          f"certificates {'Ed25519-signed' if signer.enabled else 'unsigned (SHA-256 only)'}; "
          f"{len(results) - len(valid)} invalid submission(s) skipped")
    return 1 if args.strict and len(valid) != len(results) else 0


if __name__ == "__main__":
    sys.exit(main())
