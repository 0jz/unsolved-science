"""Audit incompatible aggregate normalizations in exact fixed-wage examples."""
import json
import random
from fractions import Fraction as Q
from pathlib import Path

SEED = 10002
N = 128
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10002.json")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def embedded_labor(a, effort):
    determinant = (1 - a[0][0]) * (1 - a[1][1]) - a[0][1] * a[1][0]
    assert determinant > 0
    return (
        (effort[0] * (1 - a[1][1]) + effort[1] * a[1][0]) / determinant,
        (effort[0] * a[0][1] + effort[1] * (1 - a[0][0])) / determinant,
    )


def economy(rng, proportional_labor):
    price = (Q(rng.randint(2, 5)), Q(rng.randint(2, 5)))
    rho = Q(rng.randint(60, 80), 100)
    b = (Q(1, 500), Q(1, 400))
    if proportional_labor:
        effort = price
    else:
        effort = (Q(rng.randint(1, 8)), Q(rng.randint(1, 8)))
    b00, b11 = Q(rng.randint(10, 20), 100), Q(rng.randint(10, 20), 100)
    b01 = (rho - b11) * price[1] / price[0]
    b10 = (rho - b00) * price[0] / price[1]
    advanced = ((b00, b01), (b10, b11))
    a = tuple(tuple(advanced[i][j] - b[i] * effort[j] for j in range(2)) for i in range(2))
    # Tilt the balanced-production right eigenvector to keep gross and net compositions distinct.
    x = (b01 * Q(6, 5), rho - b00)
    surplus = tuple(x[i] - dot(advanced[i], x) for i in range(2))
    assert min(y for row in a for y in row) > 0
    assert min(surplus) > 0
    for i in range(2):
        assert dot(price, (advanced[0][i], advanced[1][i])) == rho * price[i]
    values = embedded_labor(a, effort)
    gross_value, surplus_value = dot(values, x), dot(values, surplus)
    gross_price, profit = dot(price, x), dot(price, surplus)
    gross_normalizer = gross_value / gross_price
    surplus_normalizer = surplus_value / profit
    gain = 1 / rho - 1
    assert profit == gain * dot(price, tuple(dot(row, x) for row in advanced))
    return {
        "material_matrix": a,
        "labor": effort,
        "real_wage_bundle": b,
        "gross_output": x,
        "physical_surplus": surplus,
        "labor_values": values,
        "unscaled_prices": price,
        "uniform_profit_rate": gain,
        "gross_labor_value": gross_value,
        "labor_value_of_surplus": surplus_value,
        "unscaled_gross_price": gross_price,
        "unscaled_total_profit": profit,
        "gross_normalizer": gross_normalizer,
        "surplus_normalizer": surplus_normalizer,
        "gross_scaled_surplus_residual": gross_normalizer * profit - surplus_value,
        "surplus_scaled_gross_residual": surplus_normalizer * gross_price - gross_value,
        "both_possible": gross_value * profit == surplus_value * gross_price,
    }


def summarize(examples):
    paired = sum(item["both_possible"] for item in examples)
    none = len(examples) - paired
    errors = [abs(item["gross_scaled_surplus_residual"] / item["labor_value_of_surplus"])
              for item in examples]
    return {
        "fixtures": len(examples),
        "gross_only_test_passes": len(examples),
        "surplus_only_test_passes": len(examples),
        "both_identities_one_scale": paired,
        "single_identity_false_passes": none,
        "largest_abs_relative_surplus_error_after_gross_normalization": str(max(errors)),
        "largest_abs_relative_surplus_error_after_gross_normalization_pct": round(
            100 * float(max(errors)), 8
        ),
    }


def main():
    rng = random.Random(SEED)
    controls = {"varying_labor_composition": [], "proportional_labor_positive_control": []}
    for _ in range(N):
        controls["varying_labor_composition"].append(economy(rng, False))
        controls["proportional_labor_positive_control"].append(economy(rng, True))
    report = {
        "problem_id": "ECON-10002",
        "seed": SEED,
        "model": "Two goods, simultaneous circulating-capital prices, wages advanced in goods.",
        "key_numbers": {key: summarize(items) for key, items in controls.items()},
        "example_incompatible": next(item for item in controls["varying_labor_composition"]
                                     if not item["both_possible"]),
        "example_compatible": controls["proportional_labor_positive_control"][0],
    }
    OUTPUT.write_text(json.dumps(report, indent=2, default=str, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
