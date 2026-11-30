"""Reference scorer for signed paired PET ROI displacement; standard library only."""
import argparse
import json
from math import isfinite, sqrt
from pathlib import Path

ROIS = frozenset(range(1, 7))


def _by_key(rows, value_fields):
    result = {}
    if not isinstance(rows, list) or not rows:
        raise ValueError("expected a nonempty list of rows")
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"pair", "roi", *value_fields}:
            raise ValueError("unexpected row fields")
        pair, roi = row["pair"], row["roi"]
        if not isinstance(pair, str) or not pair.strip() or type(roi) is not int or roi not in ROIS:
            raise ValueError("invalid pair/ROI")
        key = pair, roi
        if key in result:
            raise ValueError("duplicate pair/ROI")
        values = tuple(row[k] for k in value_fields)
        if not all(type(x) in (int, float) and isfinite(x) for x in values):
            raise ValueError("expected finite numeric values")
        result[key] = values
    pairs = {pair for pair, _ in result}
    if set(result) != {(pair, roi) for pair in pairs for roi in ROIS}:
        raise ValueError("every pair must contain all six ROIs")
    return result


def _reject_duplicates(items):
    out = {}
    for key, value in items:
        if key in out:
            raise ValueError("duplicate JSON field")
        out[key] = value
    return out


def score(reference, prediction):
    """Each input has one row per held-out pair/ROI; no per-row abstention."""
    truth = _by_key(reference, ("target_pp",))
    est = _by_key(prediction, ("baseline_bpnd", "displaced_bpnd"))
    if set(truth) != set(est):
        raise ValueError("prediction must match the evaluator's complete reference keys")
    errors, n_wrong = [], 0
    by_roi = {str(r): [] for r in sorted(ROIS)}
    for pair, roi in sorted(truth):
        target, = truth[pair, roi]
        baseline, displaced = est[pair, roi]
        if not 0 < target <= 100:
            raise ValueError("expected positive reference displacement in (0, 100]")
        if baseline <= 0 or displaced < 0:
            raise ValueError("baseline must be positive and displaced BPND nonnegative")
        delta = 100 * (1 - displaced / baseline)
        error = delta - target
        if not isfinite(delta) or not isfinite(error * error):
            raise ValueError("nonfinite displacement or score")
        errors.append(error)
        by_roi[str(roi)].append(error)
        n_wrong += delta <= 0
    return {
        "pairs": len(errors) // 6,
        "signed_mae_pp": sum(map(abs, errors)) / len(errors),
        "signed_rmse_pp": sqrt(sum(x*x for x in errors) / len(errors)),
        "nonpositive_displacement_calls": n_wrong,
        "mae_pp_by_roi": {k: sum(map(abs, v)) / len(v) for k, v in by_roi.items()},
    }


def fixture():
    """Make analytic examples from published Table 1 percentages, not imaging data."""
    shifts = (27, 27, 21, 18, 18, 18)
    ref = [{"pair": "synthetic-1", "roi": i, "target_pp": p}
           for i, p in enumerate(shifts, 1)]

    def make(multiplier):
        return [{"pair": r["pair"], "roi": r["roi"], "baseline_bpnd": 1,
                 "displaced_bpnd": 1 - multiplier * r["target_pp"] / 100} for r in ref]

    return ref, [make(1), make(0), make(-1)]


def self_test():
    from math import isclose
    reference, (correct, no_change, swapped) = fixture()
    a, b, c = (score(reference, x) for x in (correct, no_change, swapped))
    assert isclose(a["signed_mae_pp"], 0, abs_tol=1e-12)
    assert isclose(b["signed_mae_pp"], 21.5)
    assert isclose(c["signed_mae_pp"], 43.0)
    assert [x["nonpositive_displacement_calls"] for x in (a, b, c)] == [0, 6, 6]
    assert score(reference[::-1], swapped[::-1]) == c
    invalid_predictions = (
        correct[:-1],
        correct + correct[:1],
        [dict(correct[0], pair="wrong"), *correct[1:]],
        [dict(correct[0], roi=True), *correct[1:]],
        [dict(correct[0], baseline_bpnd=0), *correct[1:]],
        [dict(correct[0], displaced_bpnd=float("nan")), *correct[1:]],
        [dict(correct[0], displaced_bpnd=float("inf")), *correct[1:]],
        [dict(correct[0], displaced_bpnd=-1), *correct[1:]],
    )
    for bad in invalid_predictions:
        try:
            score(reference, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted invalid prediction")
    return {"correct": a, "no_change": b, "sign_flip": c}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--prediction", type=Path)
    args = parser.parse_args()
    try:
        if args.self_test and args.reference is None and args.prediction is None:
            result = self_test()
        elif not args.self_test and args.reference is not None and args.prediction is not None:
            result = score(*[json.loads(p.read_text(), object_pairs_hook=_reject_duplicates)
                             for p in (args.reference, args.prediction)])
        else:
            parser.error("use --self-test or specify both --reference and --prediction")
        print(json.dumps(result, indent=2, allow_nan=False))
    except (OSError, ValueError, OverflowError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
