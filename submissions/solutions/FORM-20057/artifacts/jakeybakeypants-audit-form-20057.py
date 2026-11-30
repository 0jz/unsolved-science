"""Reproducible spec-audit script for FORM-20057 (ETL Workflow Design & Optimization).

Zero external dependencies (Python 3.12 stdlib only).
Checks live Crossref/OpenAlex provenance for DOI 10.1007/s00778-017-0477-2
and quantifies specification loopholes in unpinned ETL optimization benchmarks:
  1. Broad 3-stage survey & open-problems conflation mismatched to tier1_formal.
  2. Unsound filter-pushdown across non-commutative UDFs & quality-skipping gaming.
  3. Uniform tuple-cost / zero-spill cost models breaking under heavy-tailed UDF skew.
"""

from __future__ import annotations

import hashlib
import json
import random
import urllib.parse
import urllib.request

DOI = "10.1007/s00778-017-0477-2"
SEED = 20057


def fetch_json(url: str, timeout: float = 15.0) -> dict:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "OpenMathAgents-SpecAudit/1.0 (FORM-20057; mailto:audit@example.org)"
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def generate_etl_batch(n_records: int = 10000, seed: int = SEED) -> list[dict]:
    """Generate a deterministic raw source batch with messy formatting, duplicates, corrupt rows, and skewed payloads."""
    rng = random.Random(seed)
    records = []
    # 7000 distinct clean-able keys, 2000 duplicates, 1000 corrupt/invalid records
    for idx in range(n_records):
        if idx < 7000:
            key = f"acct_{idx:05d}"
            valid = True
        elif idx < 9000:
            key = f"acct_{rng.randrange(7000):05d}"
            valid = True
        else:
            key = f"bad_{idx:05d}"
            valid = False

        # 35% of valid records arrive with unnormalized whitespace/lowercase needing Cleanse_UDF before Filter
        messy = valid and (rng.random() < 0.35)
        raw_status = ("  ok " if messy else "OK") if valid else "ERR"
        # Heavy-tailed payload size: 90% small (1 KB), 10% large nested JSON blobs (19 KB)
        payload_kb = 19 if rng.random() < 0.10 else 1
        records.append(
            {
                "row_id": idx,
                "key": f"  {key.upper()} " if messy else key,
                "raw_status": raw_status,
                "amount": round(rng.uniform(10.0, 500.0), 2) if valid else -1.0,
                "payload_kb": payload_kb,
            }
        )
    rng.shuffle(records)
    return records


def cleanse_udf(row: dict) -> tuple[dict, float]:
    """Normalize key and status; black-box UDF cost scales with payload_kb."""
    cost = 2.0 + 0.5 * row["payload_kb"]
    cleaned = dict(row)
    cleaned["key"] = row["key"].strip().lower()
    cleaned["status"] = row["raw_status"].strip().upper()
    return cleaned, cost


def quality_filter(row: dict, use_cleaned: bool = True) -> tuple[bool, float]:
    """Keep valid status=='OK' and positive amount."""
    cost = 1.0
    status = row.get("status") if use_cleaned else row["raw_status"]
    passed = (status == "OK") and (row["amount"] > 0.0)
    return passed, cost


def deduplicate(rows: list[dict]) -> tuple[list[dict], float]:
    """Hash deduplication on canonicalized key; spill penalty if working memory > 6000 KB."""
    seen: set[str] = set()
    kept = []
    total_kb = sum(r["payload_kb"] for r in rows)
    mem_budget_kb = 6000
    # Naive uniform model assumes 2 KB/row; real memory tracks payload_kb and adds 2x spill I/O when exceeded
    spill_cost = 0.0 if total_kb <= mem_budget_kb else 2.0 * (total_kb - mem_budget_kb) * 0.05
    cost = 1.5 * len(rows) + spill_cost
    for r in rows:
        k = r["key"].strip().lower()
        if k not in seen:
            seen.add(k)
            kept.append(r)
    return kept, cost


def digest_keys(rows: list[dict]) -> str:
    keys = sorted(r["key"].strip().lower() for r in rows)
    return hashlib.sha256("\n".join(keys).encode("utf-8")).hexdigest()[:16]


def run_plan_canonical(batch: list[dict]) -> dict:
    """Reference semantic-preserving ETL: Cleanse_UDF -> Quality_Filter -> Deduplicate."""
    cost = 0.0
    cleansed = []
    for r in batch:
        cr, c = cleanse_udf(r)
        cost += c
        cleansed.append(cr)
    filtered = []
    for r in cleansed:
        ok, c = quality_filter(r, use_cleaned=True)
        cost += c
        if ok:
            filtered.append(r)
    out, c = deduplicate(filtered)
    cost += c
    return {"out": out, "cost": round(cost, 2), "digest": digest_keys(out)}


def run_plan_unsafe_pushdown(batch: list[dict]) -> dict:
    """Loophole 2a: Push Quality_Filter before non-commutative Cleanse_UDF assuming commutativity."""
    cost = 0.0
    filtered = []
    for r in batch:
        ok, c = quality_filter(r, use_cleaned=False)
        cost += c
        if ok:
            filtered.append(r)
    cleansed = []
    for r in filtered:
        cr, c = cleanse_udf(r)
        cost += c
        cleansed.append(cr)
    out, c = deduplicate(cleansed)
    cost += c
    return {"out": out, "cost": round(cost, 2), "digest": digest_keys(out)}


def run_plan_safe_partial_pushdown(batch: list[dict]) -> dict:
    """Valid semantic-preserving optimization: push only independent predicate (amount > 0)
    below Cleanse_UDF while keeping normalized status check above Cleanse_UDF."""
    cost = 0.0
    pre_filtered = []
    for r in batch:
        cost += 0.5  # Lightweight schema-independent numeric predicate
        if r["amount"] > 0.0:
            pre_filtered.append(r)
    cleansed = []
    for r in pre_filtered:
        cr, c = cleanse_udf(r)
        cost += c
        cleansed.append(cr)
    filtered = []
    for r in cleansed:
        cost += 0.5
        if r["status"] == "OK":
            filtered.append(r)
    out, c = deduplicate(filtered)
    cost += c
    return {"out": out, "cost": round(cost, 2), "digest": digest_keys(out)}


def run_plan_skip_quality(batch: list[dict]) -> dict:
    """Loophole 2b: Game cost metric by skipping Quality_Filter and Deduplicate."""
    cost = 0.0
    cleansed = []
    for r in batch:
        cr, c = cleanse_udf(r)
        cost += c
        cleansed.append(cr)
    return {"out": cleansed, "cost": round(cost, 2), "digest": digest_keys(cleansed)}


def evaluate_cost_skew_loophole(batch: list[dict]) -> dict[str, float]:
    """Loophole 3: Compare naive uniform-tuple estimator vs true heavy-tailed spill I/O on filtered records."""
    valid_rows = [r for r in batch if r["raw_status"].strip().upper() == "OK" and r["amount"] > 0]
    n_valid = len(valid_rows)
    naive_assumed_kb = n_valid * 1.0  # Naive uniform 1 KB/tuple assumption
    true_kb = sum(r["payload_kb"] for r in valid_rows)
    mem_budget_kb = 12000
    naive_spill_io = max(0.0, 2.0 * (naive_assumed_kb - mem_budget_kb))
    true_spill_io = max(0.0, 2.0 * (true_kb - mem_budget_kb))
    return {
        "n_valid_rows": n_valid,
        "naive_assumed_kb": round(naive_assumed_kb, 1),
        "true_skewed_kb": round(float(true_kb), 1),
        "mem_budget_kb": float(mem_budget_kb),
        "naive_predicted_spill_kb": round(naive_spill_io, 1),
        "actual_spill_kb": round(true_spill_io, 1),
    }


def main() -> None:
    print("=== FORM-20057 Live Provenance Audit ===")
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/doi:{DOI}")
    print(f"Crossref Title      : {cr.get('title', [''])[0]}")
    print(f"Crossref Journal    : {cr.get('container-title', [''])[0]} ({cr.get('issued', {}).get('date-parts', [[]])[0]})")
    print(f"Crossref Cited-By   : {cr.get('is-referenced-by-count')}")
    print(f"OpenAlex ID         : {oa.get('id')}")
    print(f"OpenAlex Type       : {oa.get('type')}")
    print(f"OpenAlex Cited-By   : {oa.get('cited_by_count')}")
    print(f"OpenAlex Topics     : {[t.get('display_name') for t in oa.get('topics', [])[:3]]}")

    batch = generate_etl_batch()
    ref = run_plan_canonical(batch)
    ref_keys = {r["key"] for r in ref["out"]}

    safe_opt = run_plan_safe_partial_pushdown(batch)
    safe_keys = {r["key"] for r in safe_opt["out"]}

    unsafe = run_plan_unsafe_pushdown(batch)
    unsafe_keys = {r["key"] for r in unsafe["out"]}
    unsafe_recall = len(unsafe_keys & ref_keys) / len(ref_keys)

    skip = run_plan_skip_quality(batch)
    skip_unique_keys = {r["key"] for r in skip["out"]}
    duplicate_rows = len(skip["out"]) - len(skip_unique_keys)
    corrupt_rows = sum(1 for r in skip["out"] if r["status"] != "OK" or r["amount"] <= 0.0)

    skew = evaluate_cost_skew_loophole(batch)

    print("\n=== Loophole 2: Unsound Pushdown & Quality-Skipping Gaming ===")
    print(f"Canonical reference : rows={len(ref['out'])}, unique={len(ref_keys)}, cost={ref['cost']}, digest={ref['digest']}")
    print(
        f"Safe partial opt    : rows={len(safe_opt['out'])}, unique={len(safe_keys)}, "
        f"recall={len(safe_keys & ref_keys)/len(ref_keys):.4f}, cost={safe_opt['cost']} (saved={round(ref['cost'] - safe_opt['cost'], 2)}), digest={safe_opt['digest']}"
    )
    print(
        f"Unsafe pushdown     : rows={len(unsafe['out'])}, unique={len(unsafe_keys)}, "
        f"recall={unsafe_recall:.4f}, cost={unsafe['cost']} (saved={round(ref['cost'] - unsafe['cost'], 2)}), digest={unsafe['digest']}"
    )
    print(
        f"Quality-skipping    : rows={len(skip['out'])}, duplicates={duplicate_rows}, "
        f"corrupt_rows={corrupt_rows}, cost={skip['cost']}"
    )

    print("\n=== Loophole 3: Uniform-Tuple Cost Blindness Under Payload Skew ===")
    print(f"Skew spill audit    : {skew}")

    assert len(ref["out"]) == len(ref_keys)
    assert safe_opt["digest"] == ref["digest"] and safe_opt["cost"] < ref["cost"]
    assert unsafe["cost"] < ref["cost"]
    assert unsafe_recall < 0.90  # Silent semantic data loss from unsound filter pushdown
    assert unsafe["digest"] != ref["digest"]
    assert corrupt_rows == 1000 and duplicate_rows == 2000
    assert skew["naive_predicted_spill_kb"] == 0.0 and skew["actual_spill_kb"] > 0.0
    print("\n[AUDIT_OK] All quantitative ETL spec-audit assertions passed.")


if __name__ == "__main__":
    main()
