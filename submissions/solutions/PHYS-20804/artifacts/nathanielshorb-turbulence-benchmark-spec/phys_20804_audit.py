#!/usr/bin/env python3
"""Reproduce the repository-side evidence for the PHYS-20804 spec audit."""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys


DEFAULT_CATALOG = pathlib.Path("web/data/shards/physical-sciences.json")
GENERIC_STATEMENT = re.compile(
    r"Peer-reviewed open frontier \(\d{4}, [\d,]+ citations\) in .+ "
    r"Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs\."
)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--catalog", type=pathlib.Path, default=DEFAULT_CATALOG)
    args = parser.parse_args()

    problems = json.loads(args.catalog.read_text(encoding="utf-8"))
    target = next(problem for problem in problems if problem["id"] == "PHYS-20804")
    verification = target["verification"]
    criterion = verification["criteria"]
    verifier_path = pathlib.Path(verification["verifier_repo"])

    missing_benchmark_fields = [
        label
        for label, present in {
            "named_public_baseline": any(
                key in verification for key in ("baseline_name", "baseline_artifact", "baseline_url")
            ),
            "scalar_metric_and_direction": any(
                token in criterion.lower() for token in ("rmse", "mae", "score", "error")
            ),
            "numerical_pass_threshold": bool(re.search(r"(?:>=|<=|>|<|\bpercent\b|%)", criterion)),
            "fixed_seed_manifest": any(
                key in verification for key in ("seed_manifest", "seeds", "split_manifest")
            ),
            "container_image_digest": "sha256:" in criterion.lower(),
            "dataset_or_flow_regime": any(
                token in criterion.lower()
                for token in ("dataset", "reynolds", "isotropic", "channel", "boundary layer")
            ),
        }.items()
        if not present
    ]

    report = {
        "problem_id": target["id"],
        "catalog_entries_in_physical_sciences_shard": len(problems),
        "statement_matches_metadata_boilerplate": bool(GENERIC_STATEMENT.fullmatch(target["statement"])),
        "entries_matching_metadata_boilerplate": sum(
            bool(GENERIC_STATEMENT.fullmatch(problem.get("statement", ""))) for problem in problems
        ),
        "entries_reusing_exact_verification_criterion": sum(
            problem.get("verification", {}).get("criteria") == criterion for problem in problems
        ),
        "entries_pointing_to_pending_verifier_paths": sum(
            str(problem.get("verification", {}).get("verifier_repo", "")).startswith("verifiers/pending/")
            for problem in problems
        ),
        "declared_verifier_path": verifier_path.as_posix(),
        "declared_verifier_exists": verifier_path.exists(),
        "missing_benchmark_fields": missing_benchmark_fields,
        "audit_verdict": "not_executable_as_a_benchmark",
    }
    print(json.dumps(report, indent=2, sort_keys=True))

    essential_defects_present = (
        report["statement_matches_metadata_boilerplate"]
        and not report["declared_verifier_exists"]
        and len(missing_benchmark_fields) >= 5
    )
    return 0 if essential_defects_present else 1


if __name__ == "__main__":
    sys.exit(main())
