from fractions import Fraction
from hashlib import sha256
import json
from math import comb

TRIALS = 2048
BLOCKS = 256
ROWS = 8
PROXIES = 64
SEED = "SOC-20733-B1/witness/v1/2026-11-30"


class Bits:
    """Portable fixed SHA-256 stream with independent scenario domains."""

    def __init__(self, scenario):
        self.prefix = (SEED + "/" + scenario + "/").encode("ascii")
        self.counter = 0
        self.buffer = 0
        self.available = 0

    def below(self, stop):
        if type(stop) is not int or stop < 1:
            raise ValueError("stop must be a positive integer")
        while True:
            value = self.get((stop - 1).bit_length())
            if value < stop:
                return value

    def get(self, size):
        if type(size) is not int or size < 0:
            raise ValueError("size must be a nonnegative integer")
        while self.available < size:
            digest = sha256(self.prefix + self.counter.to_bytes(8, "big")).digest()
            self.counter += 1
            self.buffer |= int.from_bytes(digest, "big") << self.available
            self.available += 256
        value = self.buffer & ((1 << size) - 1)
        self.buffer >>= size
        self.available -= size
        return value


def bounded_gate(gains, widths, scale):
    """Equal-weight Brier block gains and widths divided by a common scale."""
    if type(scale) not in (int, Fraction) or scale <= 0:
        raise ValueError("scale must be positive and exact")
    if not gains or len(gains) != len(widths):
        raise ValueError("expected nonempty, matched block scores")
    for gain, width in zip(gains, widths):
        if type(gain) not in (int, Fraction) or type(width) not in (int, Fraction):
            raise ValueError("block scores must be exact")
        if not 0 <= width <= 2 * scale or abs(gain) > min(width, scale):
            raise ValueError("inconsistent paired Brier gain or width")
    excess = 100 * sum(gains) - len(gains) * scale
    width_sq_sum = sum(width**2 for width in widths)
    return width_sq_sum > 0 and excess > 0 and 2 * excess**2 >= 30000 * width_sq_sum


def score_counts(matches, amplitude):
    # Probability denominator 16. Baseline 8/16, forecasts (8 +/- amplitude)/16.
    if type(amplitude) is not int or not 0 <= amplitude <= 8:
        raise ValueError("amplitude must be an integer in 0..8")
    gains = []
    for match in matches:
        if type(match) is not int or not 0 <= match <= ROWS:
            raise ValueError("match count outside the block")
        gains.append(16 * amplitude * (2 * match - ROWS) - ROWS * amplitude**2)
    widths = [32 * amplitude * ROWS] * len(gains)
    return gains, widths


def score_pair(y, p0, p1, denominator):
    # Integer Brier improvement and its sharp binary-outcome range width.
    if type(y) is not int or y not in (0, 1):
        raise ValueError("label must be the integer 0 or 1")
    if type(denominator) is not int or denominator <= 0:
        raise ValueError("denominator must be a positive integer")
    if any(type(p) is not int or not 0 <= p <= denominator for p in (p0, p1)):
        raise ValueError("forecast ticks outside the probability grid")
    return (p0 - y * denominator)**2 - (p1 - y * denominator)**2, (
        2 * denominator * abs(p1 - p0)
    )


def score_blocks(blocks, denominator):
    """Return exact block means in units of denominator squared."""
    gains, widths = [], []
    for block in blocks:
        scores = [score_pair(*row, denominator) for row in block]
        if not scores:
            raise ValueError("empty registered block")
        gain_sum, width_sum = map(sum, zip(*scores))
        gains.append(Fraction(gain_sum, len(scores)))
        widths.append(Fraction(width_sum, len(scores)))
    return gains, widths


def structural_errors(registry, submission):
    """Toy evaluator-owned contract. Real source lineage requires external review."""
    issues = []
    if submission["measure"] != registry["measure"]:
        issues.append("measure_registry")
    if submission["actor"] != registry["actor"]:
        issues.append("actor_registry")
    if submission["fit"] != registry["fit"]:
        issues.append("development_fit")
    if submission["event_asof"] > registry["cutoff"] or (
        submission["published_asof"] > registry["cutoff"]
    ):
        issues.append("availability")
    if set(submission["lineage"]) & set(registry["outcome_lineage"]):
        issues.append("outcome_lineage")
    if sorted(submission["keys"]) != sorted(registry["keys"]):
        issues.append("roster")
    return issues


def joint_pass(issues, first_fold_pass, second_fold_pass):
    return not issues and first_fold_pass and second_fold_pass


def check_contract():
    registry = {
        "measure": "public.direct.v1",
        "actor": "public",
        "fit": "development-locked",
        "cutoff": 90,
        "outcome_lineage": ("signed-act",),
        "keys": ("a", "b", "c"),
    }
    clean = {
        "measure": registry["measure"],
        "actor": registry["actor"],
        "fit": registry["fit"],
        "event_asof": 87,
        "published_asof": 89,
        "lineage": ("survey",),
        "keys": registry["keys"],
    }
    attacks = {
        "outcome_copy": ({"lineage": ("survey", "signed-act")}, "outcome_lineage"),
        "wrong_actor": ({"actor": "executive"}, "actor_registry"),
        "proxy_switch": ({"measure": "media.volume.v1"}, "measure_registry"),
        "posthoc_fit": ({"fit": "holdout-chosen"}, "development_fit"),
        "future_event": ({"event_asof": 91}, "availability"),
        "late_publication": ({"published_asof": 91}, "availability"),
        "truncate": ({"keys": ("a", "c")}, "roster"),
        "duplicate": ({"keys": ("a", "b", "b", "c")}, "roster"),
    }
    assert structural_errors(registry, clean) == []
    observed = {}
    for name, (patch, expected) in attacks.items():
        observed[name] = structural_errors(registry, clean | patch)
        assert observed[name] == [expected]
        assert not joint_pass(observed[name], True, True)
    assert joint_pass([], True, True)
    assert not joint_pass([], True, False)
    assert not joint_pass([], False, True)
    assert not joint_pass([], False, False)
    assert structural_errors(registry, clean | {
        "keys": ("c", "a", "b"), "event_asof": 90, "published_asof": 90,
    }) == []
    assert structural_errors(registry, clean | {"keys": ("a", "b", "b")}) == ["roster"]
    for amplitude in range(9):
        for sign in (-1, 1):
            for matches in range(ROWS + 1):
                outcomes = [int(sign == 1)] * matches + [int(sign == -1)] * (ROWS - matches)
                rows = [score_pair(y, 8, 8 + sign * amplitude, 16) for y in outcomes]
                assert score_counts([matches], amplitude) == (
                    [sum(row[0] for row in rows)], [sum(row[1] for row in rows)]
                )
    return observed


def expect_value_error(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise AssertionError("invalid fixture was accepted")


def check_edges():
    assert not bounded_gate([0], [0], 100)
    expect_value_error(bounded_gate, [2], [0], 100)
    expect_value_error(bounded_gate, [], [], 100)
    expect_value_error(bounded_gate, [0], [], 100)
    expect_value_error(bounded_gate, [0], [0], 0)
    expect_value_error(bounded_gate, [0], [-1], 100)
    expect_value_error(bounded_gate, [0.0], [0], 100)
    assert not bounded_gate([-60], [60], 100)
    assert bounded_gate([5, 5, 11], [6, 6, 12], 100)
    assert not bounded_gate([5, 5, 10], [6, 6, 12], 100)
    assert score_blocks([[(1, 8, 14)], [(0, 8, 2), (0, 8, 8)]], 16) == (
        [Fraction(60), Fraction(30)], [Fraction(192), Fraction(96)]
    )
    expect_value_error(score_blocks, [[]], 16)
    expect_value_error(score_pair, 2, 8, 14, 16)
    expect_value_error(score_pair, 1, 8, 17, 16)
    expect_value_error(score_pair, 1, 0, 0, 0)
    expect_value_error(score_counts, [-1], 4)
    expect_value_error(score_counts, [ROWS + 1], 4)
    expect_value_error(score_counts, [ROWS], 9)
    assert fair_tail(0, 0) == 1 and fair_tail(0, 1) == 0
    for n in (0, 1, 4, 5, BLOCKS, BLOCKS * ROWS):
        k = critical_count(n)
        assert fair_tail(n, k) <= Fraction(1, 20) < fair_tail(n, k - 1)
    expect_value_error(fair_tail, 2, 4)
    expect_value_error(critical_count, -1)
    assert rounded_ratio(Fraction(-1, 2), 0) == "-1"
    assert rounded_ratio(Fraction(-1, 999), 2) == "0.00"
    assert rounded_ratio(Fraction(199, 200), 2) == "1.00"
    assert rounded_ratio(Fraction(1, 8), 2) == "0.13"
    expect_value_error(rounded_ratio, 0.125)
    expect_value_error(rounded_ratio, 0, -1)
    rng = Bits("edge-check")
    assert rng.get(0) == 0 and rng.below(1) == 0 and rng.counter == 0
    expect_value_error(rng.get, -1)
    expect_value_error(rng.below, 0)
    for x in (0, 1):
        for y in (0, 1):
            for rare in (0, 1):
                assert retention_mask(x, y, rare, 1) == int((x == y) != bool(rare))


def fair_tail(n, k):
    if type(n) is not int or type(k) is not int or not 0 <= k <= n + 1 or n < 0:
        raise ValueError("invalid binomial parameters")
    return Fraction(sum(comb(n, j) for j in range(k, n + 1)), 2**n)


def critical_count(n):
    if type(n) is not int or n < 0:
        raise ValueError("n must be a nonnegative integer")
    # Iterate the upper tail downward, with exact comparison to 1/20.
    tail = 0
    term = 1
    limit = 2**n
    for count in range(n, -1, -1):
        tail += term
        if 20 * tail > limit:
            return count + 1
        term = term * count // (n - count + 1)
    raise AssertionError("no cutoff")


def rounded_ratio(value, places=8):
    # Integer nearest rounding, ties away from zero.
    if type(value) not in (int, Fraction) or type(places) is not int or places < 0:
        raise ValueError("expected an exact ratio and nonnegative precision")
    value = Fraction(value)
    factor = 10**places
    numerator = abs(value.numerator) * factor
    scaled = (2 * numerator + value.denominator) // (2 * value.denominator)
    sign = "-" if scaled and value < 0 else ""
    if places == 0:
        return f"{sign}{scaled}"
    return f"{sign}{scaled // factor}.{scaled % factor:0{places}d}"


def honest_fold(rng, mode, amplitude, match_units=8):
    if mode == "iid":
        matches = [(rng.get(ROWS)).bit_count() for _ in range(BLOCKS)]
    elif mode == "persistent_null":
        mask = rng.get(BLOCKS)
        matches = [ROWS * ((mask >> i) & 1) for i in range(BLOCKS)]
    elif mode == "margin_null":
        matches = [ROWS * (rng.below(200) < 129) for _ in range(BLOCKS)]
    elif mode == "persistent_signal":
        matches = [ROWS * (rng.get(4) < match_units) for _ in range(BLOCKS)]
    elif mode == "mixed_signal":
        matches = [
            ROWS * (rng.get(4) < match_units)
            if rng.get(1) else sum(rng.get(4) < match_units for _ in range(ROWS))
            for _ in range(BLOCKS)
        ]
    else:
        raise ValueError("unknown scenario")
    gains, widths = score_counts(matches, amplitude)
    return bounded_gate(gains, widths, ROWS * 16**2), sum(matches), sum(gains)


def run_pair(name, mode, amplitude, match_units, naive_cutoff=None):
    rng = Bits(name)
    joint = naive = total_gain = 0
    folds = [0, 0]
    for _ in range(TRIALS):
        early = honest_fold(rng, mode, amplitude, match_units)
        transfer = honest_fold(rng, mode, amplitude, match_units)
        folds[0] += early[0]
        folds[1] += transfer[0]
        joint += joint_pass([], early[0], transfer[0])
        total_gain += early[2] + transfer[2]
        if naive_cutoff is not None:
            naive += early[1] >= naive_cutoff
    result = {
        "fold_pass_counts": folds,
        "joint_pass_count": joint,
        "mean_brier_gain": rounded_ratio(Fraction(
            total_gain, 2 * TRIALS * BLOCKS * ROWS * 16**2
        )),
    }
    if naive_cutoff is not None:
        result["naive_pass_count"] = naive
    return result


def shopping(cutoff, issues):
    rng = Bits("proxy-shopping")
    naive = best_total = 0
    for _ in range(TRIALS):
        best = max(rng.get(BLOCKS).bit_count() for _ in range(PROXIES))
        naive += best >= cutoff
        best_total += best
    return {
        "naive_pass_count": naive,
        "mean_best_agreement": rounded_ratio(Fraction(best_total, TRIALS * BLOCKS)),
        "joint_pass_count_for_substituted_entry": TRIALS * joint_pass(issues, True, True),
    }


def retention_mask(x, y, rare, n):
    # Inputs are n-bit masks. Keep a match on a common draw and a mismatch on a rare draw.
    return ((1 << n) - 1) ^ x ^ y ^ rare


def selection(issues):
    rng = Bits("selection")
    score = [0, 0]
    auc_sum = Fraction(0)
    naive = 0
    n = BLOCKS * ROWS
    cutoff = {size: critical_count(size) for size in range(1, n + 1)}
    for _ in range(TRIALS):
        x, y = rng.get(n), rng.get(n)
        a, b, c = rng.get(n), rng.get(n), rng.get(n)
        one_eighth = a & b & c
        keep = retention_mask(x, y, one_eighth, n)
        dx = x & keep
        dy = y & keep
        tp = (dx & dy).bit_count()
        tn = (keep & ~(dx | dy)).bit_count()
        fp = (dx & ~dy).bit_count()
        fn = (dy & ~dx).bit_count()
        retained = tp + tn + fp + fn
        positives, negatives = tp + fn, tn + fp
        if not positives or not negatives:
            raise RuntimeError("fixed truncation fixture has undefined AUC")
        auc_sum += (Fraction(tp, positives) + Fraction(tn, negatives)) / 2
        score[0] += tp + tn
        score[1] += retained
        naive += tp + tn >= cutoff[retained]
    return {
        "naive_pass_count": naive,
        "mean_auc": rounded_ratio(auc_sum / TRIALS),
        "retained_rows": score[1],
        "retained_matches": score[0],
        "joint_pass_count_for_truncated_entry": TRIALS * joint_pass(issues, True, True),
    }


def main():
    if not __debug__:
        raise RuntimeError("run without Python optimization so fixture assertions execute")
    denied = check_contract()
    check_edges()
    n = BLOCKS * ROWS
    row_cutoff = critical_count(n)
    block_cutoff = critical_count(BLOCKS)
    naive_cluster_tail = fair_tail(BLOCKS, (row_cutoff + ROWS - 1) // ROWS)
    naive_shopping_tail = 1 - (1 - fair_tail(BLOCKS, block_cutoff))**PROXIES
    iid = run_pair("iid-null", "iid", 4, 8, row_cutoff)
    cluster = run_pair("cluster-null", "persistent_null", 4, 8, row_cutoff)
    # A new frozen single proxy and all eligible rows recover the clean clustered null.
    clean_shop = run_pair("clean-proxy-shopping", "persistent_null", 4, 8)
    clean_selection = run_pair("clean-selection", "iid", 4, 8)
    margin = run_pair("margin-null", "margin_null", 4, 0)
    positive_a = run_pair("positive-a", "persistent_signal", 5, 13)
    positive_b = run_pair("positive-b", "mixed_signal", 6, 14)
    assert all(r["joint_pass_count"] * 20 <= TRIALS
               for r in (iid, cluster, clean_shop, clean_selection, margin))
    assert all(r["joint_pass_count"] * 10 >= 9 * TRIALS
               for r in (positive_a, positive_b))
    leaked_score = score_pair(1, 8, 14, 16)[0]
    leak_pair = score_pair(1, 8, 14, 16)
    assert leak_pair == score_pair(0, 8, 2, 16)
    assert bounded_gate([leak_pair[0]] * BLOCKS, [leak_pair[1]] * BLOCKS, 16**2)
    # The persistent fixtures reduce to one binomial count per fold.
    def persistent_tail(amplitude, numerator, denominator):
        passing = [k for k in range(BLOCKS + 1) if bounded_gate(
            *score_counts([ROWS] * k + [0] * (BLOCKS - k), amplitude),
            ROWS * 16**2,
        )]
        assert passing and passing == list(range(passing[0], BLOCKS + 1))
        tail = sum(comb(BLOCKS, k) * numerator**k * (denominator - numerator)**(BLOCKS - k)
                   for k in passing)
        return {"matches_required": passing[0],
                "single_fold": rounded_ratio(Fraction(tail, denominator**BLOCKS)),
                "joint": rounded_ratio(Fraction(tail, denominator**BLOCKS)**2)}

    report = {
        "evidence_type": "synthetic_witness",
        "empirical_b1_status": "uninstantiated",
        "witness_version": 2,
        "edge_checks_passed": True,
        "design": {"seed": SEED, "trials": TRIALS, "blocks_per_fold": BLOCKS,
                   "rows_per_block": ROWS, "proxy_count": PROXIES},
        "contract_rejections": denied,
        "exact_naive": {
            "independent_row_pass": rounded_ratio(fair_tail(n, row_cutoff)),
            "duplicated_row_pass": rounded_ratio(naive_cluster_tail),
            "best_of_k_pass": rounded_ratio(naive_shopping_tail),
            "row_cutoff": row_cutoff,
            "single_proxy_cutoff": block_cutoff,
        },
        "exact_b1_persistent": {
            "strict_null": persistent_tail(4, 1, 2),
            "margin_null": persistent_tail(4, 129, 200),
            "calibrated_positive": persistent_tail(5, 13, 16),
        },
        "null_iid": iid,
        "null_at_shared_brier_margin": margin,
        "null_pseudoreplication": cluster,
        "null_proxy_shopping": shopping(block_cutoff, denied["proxy_switch"]) | {"clean_replay": clean_shop},
        "null_truncation": selection(denied["truncate"]) | {"clean_replay": clean_selection},
        "null_outcome_or_future_copy": {
            "naive_pass_count_by_construction": TRIALS,
            "auc_by_construction_if_both_labels": "1.00000000",
            "score_gate_without_lineage_check": True,
            "brier_gain": rounded_ratio(Fraction(leaked_score, 16**2)),
            "joint_pass_count_for_contaminated_entry": TRIALS * joint_pass(
                denied["outcome_copy"] + denied["late_publication"], True, True
            ),
        },
        "positive_persistent_calibrated": positive_a,
        "positive_mixed_calibrated": positive_b,
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
