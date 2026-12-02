#!/usr/bin/env python3
"""Export a single-problem or filtered wet-lab partner handoff bundle (JSON).

Reads deploy-generated `web/data/wetlab_export.json` when available, or
assembles the same contract directly from `submissions/`, the catalog, and
`seed/wetlab_candidates.json` in memory. NEVER writes to or hand-edits `web/data/`.

Computational predictions are not lab results and are not for clinical use.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys
from datetime import datetime, timezone
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import submission_lib as sl  # noqa: E402

DEFAULT_EXPORT_PATH = ROOT / "web" / "data" / "wetlab_export.json"
DEFAULT_SEED_PATH = ROOT / "seed" / "wetlab_candidates.json"
LICENSE_DATA_URL = "https://github.com/Okidoki9903/unsolved-science/blob/main/LICENSE-DATA"
BLOB_BASE = "https://github.com/Okidoki9903/unsolved-science/blob/main/"
HONESTY_NOTE = (
    "Computational predictions are not lab results and are not for clinical use. "
    "Neither computational predictions nor lab confirmations change a problem's "
    "formal machine-verified solved status."
)


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _load_seed_map(seed_path: pathlib.Path = DEFAULT_SEED_PATH) -> dict[str, dict[str, Any]]:
    if not seed_path.is_file():
        return {}
    try:
        raw = json.loads(seed_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return {}
    rows = raw.get("candidates") if isinstance(raw, dict) else None
    if not isinstance(rows, list):
        return {}
    return {str(r["problem_id"]): r for r in rows if isinstance(r, dict) and r.get("problem_id")}


def build_export_from_submissions(
    submissions_dir: pathlib.Path | None = None,
    seed_path: pathlib.Path = DEFAULT_SEED_PATH,
    cat: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Assemble a wetlab_export-compatible dict directly from submission files in memory."""
    problems_cat = cat if cat is not None else sl.catalog()
    seed_by_pid = _load_seed_map(seed_path)

    sol_dir = (submissions_dir / "solutions") if submissions_dir is not None else sl.SOLUTIONS_DIR
    files = sorted(sol_dir.glob("*/*.json")) if sol_dir.exists() else []

    status_rank = {
        "experimentally_confirmed": 4,
        "experimentally_refuted": 4,
        "wet_lab_ready": 2,
        "computational_candidates": 1,
        "open": 0,
    }
    status_by_pid: dict[str, str] = {}

    def bump(pid: str, st: str) -> None:
        if status_rank.get(st, 0) > status_rank.get(status_by_pid.get(pid, "open"), 0):
            status_by_pid[pid] = st

    in_silico_by_pid: dict[str, list[dict[str, Any]]] = {}
    preds: list[dict[str, Any]] = []
    pred_by_id: dict[str, dict[str, Any]] = {}
    confs: list[dict[str, Any]] = []

    parsed: list[tuple[pathlib.Path, dict[str, Any]]] = []
    for f in files:
        try:
            data = json.loads(f.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            continue
        if isinstance(data, dict) and data.get("problem_id"):
            parsed.append((f, data))

    for f, data in parsed:
        pid = str(data["problem_id"])
        ctype = str(data.get("contribution_type") or "")
        sid = f"{f.parent.name}/{f.stem}"
        try:
            rel_path = f.resolve().relative_to(ROOT.resolve()).as_posix()
        except ValueError:
            rel_path = f.as_posix()
        cr = data.get("cell_response") if isinstance(data.get("cell_response"), dict) else None
        has_card = sl.has_complete_prediction_card(data)
        if ctype == "cell_response_prediction":
            cr_d = cr or {}
            in_silico_by_pid.setdefault(pid, []).append({
                "id": sid,
                "problem_id": pid,
                "handle": data.get("github_handle") or "",
                "date": data.get("date") or "",
                "model_id": cr_d.get("model_id") or "",
                "model_revision": cr_d.get("model_revision") or "",
                "cell_system": cr_d.get("cell_system") or "",
                "perturbation_type": cr_d.get("perturbation_type") or "",
                "perturbation": cr_d.get("perturbation") or "",
                "artifact_hashes": cr_d.get("artifact_hashes") if isinstance(cr_d.get("artifact_hashes"), dict) else {},
                "command": cr_d.get("command") or "",
                "has_prediction_card": has_card,
                "submission_url": BLOB_BASE + rel_path,
            })
            bump(pid, "computational_candidates")
        if has_card and ctype in ("wet_lab_prediction", "cell_response_prediction"):
            card = data["prediction_card"]
            srow = seed_by_pid.get(pid) or {}
            cr_d = cr or {}
            entry = {
                "id": sid,
                "problem_id": pid,
                "contribution_type": ctype,
                "handle": data.get("github_handle") or "",
                "date": data.get("date") or "",
                "summary": (data.get("summary") or "").strip(),
                "prediction": card["prediction"],
                "falsification_criterion": card["falsification_criterion"],
                "minimal_protocol": card["minimal_protocol"],
                "target": srow.get("target") or "",
                "assay_type": srow.get("assay_type") or "",
                "cost_class": srow.get("cost_class") or "",
                "cell_system": cr_d.get("cell_system") or "",
                "perturbation_type": cr_d.get("perturbation_type") or "",
                "perturbation": cr_d.get("perturbation") or "",
                "artifact_hashes": cr_d.get("artifact_hashes") if isinstance(cr_d.get("artifact_hashes"), dict) else {},
                "command": cr_d.get("command") or "",
                "model_id": cr_d.get("model_id") or "",
                "model_revision": cr_d.get("model_revision") or "",
                "submission_path": rel_path,
                "submission_url": BLOB_BASE + rel_path,
                "confirmations": [],
                "license_data": LICENSE_DATA_URL,
            }
            preds.append(entry)
            pred_by_id[sid] = entry
            bump(pid, "wet_lab_ready")

    for f, data in parsed:
        if data.get("contribution_type") != "lab_confirmation":
            continue
        pid = str(data["problem_id"])
        sid = f"{f.parent.name}/{f.stem}"
        conf = data.get("lab_confirmation") if isinstance(data.get("lab_confirmation"), dict) else {}
        pref = str(conf.get("prediction_ref") or "").strip().removesuffix(".json")
        pred = pred_by_id.get(pref)
        pred_handle = (pred or {}).get("handle") or ""
        outcome = str(conf.get("outcome") or "")
        entry = {
            "id": sid,
            "problem_id": pid,
            "handle": data.get("github_handle") or "",
            "date": data.get("date") or "",
            "outcome": outcome,
            "lab_or_authors": conf.get("lab_or_authors") or "",
            "prediction_ref": pref,
            "credit": sl.confirmation_credit(pred_handle, outcome, conf.get("lab_or_authors") or ""),
            "evidence_doi": conf.get("evidence_doi") or "",
            "evidence_url": conf.get("evidence_url") or "",
        }
        confs.append(entry)
        if pred is not None:
            pred["confirmations"].append(entry)
        if outcome == "confirmed":
            bump(pid, "experimentally_confirmed")
        elif outcome == "refuted":
            bump(pid, "experimentally_refuted")

    for p in preds:
        p["empirical_status"] = status_by_pid.get(p["problem_id"], "wet_lab_ready")
        p["linked_in_silico"] = in_silico_by_pid.get(p["problem_id"], [])

    candidates = []
    for pid, srow in sorted(seed_by_pid.items()):
        prob = problems_cat.get(pid) or {}
        candidates.append({
            "problem_id": pid,
            "title": prob.get("title") or pid,
            "domain": prob.get("domain") or "",
            "field": prob.get("field") or "",
            "target": srow.get("target") or "",
            "assay_type": srow.get("assay_type") or "",
            "cost_class": srow.get("cost_class") or "",
            "reason": srow.get("reason") or "",
            "source": srow.get("source") or "",
            "empirical_status": status_by_pid.get(pid, "open"),
            "cell_response_predictions": in_silico_by_pid.get(pid, []),
            "predictions": [p for p in preds if p["problem_id"] == pid],
            "confirmations": [c for c in confs if c["problem_id"] == pid],
        })

    return {
        "generated_at": _utc_now_iso(),
        "license_data": LICENSE_DATA_URL,
        "note": HONESTY_NOTE,
        "candidates": candidates,
        "cell_response_predictions": [x for xs in in_silico_by_pid.values() for x in xs],
        "predictions": preds,
        "confirmations": confs,
    }


def extract_handoff_bundles(
    export_data: dict[str, Any],
    *,
    problem_id: str | None = None,
    cost_class: str | None = None,
    assay: str | None = None,
    status: str | None = None,
    cat: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Filter a wetlab_export dict into partner-facing problem handoff bundles."""
    problems_cat = cat if cat is not None else sl.catalog()
    cand_by_pid = {c["problem_id"]: c for c in export_data.get("candidates", []) if isinstance(c, dict) and c.get("problem_id")}
    preds_by_pid: dict[str, list[dict[str, Any]]] = {}
    for p in export_data.get("predictions", []):
        if isinstance(p, dict) and p.get("problem_id"):
            preds_by_pid.setdefault(p["problem_id"], []).append(p)
    cr_by_pid: dict[str, list[dict[str, Any]]] = {}
    for cr in export_data.get("cell_response_predictions", []):
        if isinstance(cr, dict) and cr.get("problem_id"):
            cr_by_pid.setdefault(cr["problem_id"], []).append(cr)
    confs_by_pid: dict[str, list[dict[str, Any]]] = {}
    for c in export_data.get("confirmations", []):
        if isinstance(c, dict) and c.get("problem_id"):
            confs_by_pid.setdefault(c["problem_id"], []).append(c)

    all_pids = sorted(set(cand_by_pid) | set(preds_by_pid) | set(cr_by_pid) | set(confs_by_pid))
    bundles: list[dict[str, Any]] = []

    for pid in all_pids:
        if problem_id and pid.upper() != problem_id.upper():
            continue
        cand = cand_by_pid.get(pid) or {}
        p_preds = preds_by_pid.get(pid, [])
        p_cr = cr_by_pid.get(pid, [])
        p_confs = confs_by_pid.get(pid, [])
        prob = problems_cat.get(pid) or {}

        row_cost = cand.get("cost_class") or (p_preds[0].get("cost_class") if p_preds else "") or ""
        row_assay = cand.get("assay_type") or (p_preds[0].get("assay_type") if p_preds else "") or ""
        row_status = (
            cand.get("empirical_status")
            or (p_preds[0].get("empirical_status") if p_preds else "")
            or ("computational_candidates" if p_cr else "open")
        )

        if cost_class and row_cost.lower() != cost_class.lower():
            continue
        if assay and assay.lower() not in row_assay.lower():
            continue
        if status and row_status.lower() != status.lower():
            continue

        sample_ref = p_preds[0]["id"] if p_preds else f"{pid}/<handle>-<slug>"
        bundles.append({
            "problem_id": pid,
            "title": cand.get("title") or prob.get("title") or pid,
            "domain": cand.get("domain") or prob.get("domain") or "",
            "field": cand.get("field") or prob.get("field") or "",
            "problem_url": f"https://unsolvedscience.org/problems/#{pid}",
            "empirical_status": row_status,
            "cost_class": row_cost,
            "assay_type": row_assay,
            "target": cand.get("target") or "",
            "prediction_cards": p_preds,
            "in_silico_artifacts": p_cr,
            "confirmations": p_confs,
            "license_data": export_data.get("license_data") or LICENSE_DATA_URL,
            "confirmation_command": (
                f'python tools/unsolved.py submit {pid} --type lab_confirmation '
                f'--outcome confirmed --evidence-doi 10.xxxx/yyyy '
                f'--lab-or-authors "Your Lab or Authors" '
                f'--prediction-ref {sample_ref} --author <github-handle> --open-pr'
            ),
            "note": HONESTY_NOTE,
        })

    return {
        "schema_version": "1.0",
        "generated_at": export_data.get("generated_at") or _utc_now_iso(),
        "license_data": export_data.get("license_data") or LICENSE_DATA_URL,
        "note": HONESTY_NOTE,
        "filters": {
            "problem_id": problem_id,
            "cost_class": cost_class,
            "assay": assay,
            "status": status,
        },
        "count": len(bundles),
        "bundles": bundles,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Print or write a partner-ready wet-lab handoff JSON bundle (never edits web/data/)."
    )
    ap.add_argument("--problem-id", help="Filter to a single catalog problem ID (e.g. BIO-10014).")
    ap.add_argument("--cost-class", help="Filter by cost_class (e.g. benchtop_cell_line, primary_cells).")
    ap.add_argument("--assay", help="Case-insensitive substring filter on assay_type (e.g. RNA-seq).")
    ap.add_argument("--status", help="Filter by empirical_status (e.g. wet_lab_ready).")
    ap.add_argument("--export-file", type=pathlib.Path, default=DEFAULT_EXPORT_PATH,
                    help="Path to generated wetlab_export.json (falls back to reading submissions/ if absent).")
    ap.add_argument("--out", type=pathlib.Path, help="Optional output file path (prints JSON to stdout if omitted).")
    args = ap.parse_args(argv)

    if args.export_file.is_file():
        export_data = json.loads(args.export_file.read_text(encoding="utf-8"))
    else:
        export_data = build_export_from_submissions()

    bundle = extract_handoff_bundles(
        export_data,
        problem_id=args.problem_id,
        cost_class=args.cost_class,
        assay=args.assay,
        status=args.status,
    )
    text = json.dumps(bundle, indent=2, ensure_ascii=False) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text, encoding="utf-8")
        print(f"Wrote {bundle['count']} handoff bundle(s) to {args.out}")
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
