"""Offline LIFE-20041-B1 witnesses. Python 3.10+ standard library only.

Densities are expected counts per square metre. A and B are abstract
selection actions. See README.md for model assumptions and the season clock.
"""

import argparse
from collections import Counter
import csv
from dataclasses import asdict, dataclass, replace
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
import math
from numbers import Real
import sys


ACTIONS = ("none", "A", "B", "weak_mix", "matched_a_mix")
# Haplotype indices 0, 1, 2, 3 represent ab, aB, Ab, AB.
HAPLOTYPES = tuple(product((0, 1), repeat=2))
DIPLOTYPES = tuple(combinations_with_replacement(range(4), 2))
DOSAGES = tuple(
    tuple(a + b for a, b in zip(HAPLOTYPES[i], HAPLOTYPES[j]))
    for i, j in DIPLOTYPES
)
# Two parental and two recombinant draws, each with probability 1/4.
GAMETES = tuple(
    (
        i,
        j,
        2 * HAPLOTYPES[i][0] + HAPLOTYPES[j][1],
        2 * HAPLOTYPES[j][0] + HAPLOTYPES[i][1],
    )
    for i, j in DIPLOTYPES
)


@dataclass(frozen=True)
class Parameters:
    q0: float = 1e-6
    dominance: float = 0.50
    emergence: float = 0.82
    dormant_mortality: float = 0.44
    cost: float = 0.05
    kill_erosion: float = 0.0
    lone_susceptible_survival: float = 0.001
    b_susceptible_survival: float = 0.10
    weak_mix_a_susceptible_survival: float = 0.10
    resistant_survival: float = 0.95
    common_escape: float = 0.0
    harvest_capture: float = 0.60
    starting_bank: float = 500.0
    annual_seed_capacity: float = 35_000.0
    crop_density: float = 100.0
    canopy_density: float = 160.0
    max_loss: float = 0.60
    background_seedling_survival: float = 0.98

    def __post_init__(self):
        nonnegative = ("starting_bank", "annual_seed_capacity", "crop_density", "canopy_density")
        for name, value in vars(self).items():
            if not isinstance(value, Real) or not math.isfinite(value) or value < 0:
                raise ValueError(f"{name} must be finite and nonnegative")
            if name not in nonnegative and value > 1:
                raise ValueError(f"{name} must be in [0, 1]")


@dataclass(frozen=True)
class Program:
    name: str
    actions: tuple[str, ...]
    canopy: bool = False
    harvest_control: bool = False

    def __post_init__(self):
        if not self.actions:
            raise ValueError("program must contain at least one action")
        for action in self.actions:
            if action not in ACTIONS:
                raise ValueError(f"unknown action: {action!r}")


UNTREATED = Program("untreated", ("none",))
SINGLE_A = Program("single A", ("A",))
ROTATION = Program("A/B rotation", ("A", "B"))
WEAK_MIX = Program("weak mixture", ("weak_mix",))
HARVEST_ONLY = Program("single A + harvest control", ("A",), harvest_control=True)
SINGLE_A_IWM = Program("single A + canopy + harvest control", ("A",), True, True)
WEAK_MIX_IWM = Program("weak mixture + canopy + harvest control", ("weak_mix",), True, True)
MATCHED_A_IWM = Program("matched-A mixture + canopy + harvest control", ("matched_a_mix",), True, True)

CORE_PROGRAMS = (SINGLE_A, ROTATION, WEAK_MIX, SINGLE_A_IWM, WEAK_MIX_IWM)
PROGRAMS = (UNTREATED, SINGLE_A, ROTATION, WEAK_MIX, HARVEST_ONLY, SINGLE_A_IWM, WEAK_MIX_IWM, MATCHED_A_IWM)


@dataclass(frozen=True)
class Season:
    year: int
    action: str
    survivors_per_m2: float
    loss_pct: float
    bank_per_m2: float
    q_a: float | None
    q_b: float | None
    copies_a_per_m2: float
    copies_b_per_m2: float
    viable_return_per_m2: float
    q_a_survivors: float | None
    q_b_survivors: float | None


def fertilization(gametes, density):
    return [
        density * gametes[i] * gametes[j] * (1 if i == j else 2)
        for i, j in DIPLOTYPES
    ]


def initial_bank(q, density):
    haplotypes = ((1 - q) ** 2, (1 - q) * q, q * (1 - q), q**2)
    return fertilization(haplotypes, density)


def survival_by_dosage(susceptible, p):
    resistant = p.resistant_survival
    heterozygote = susceptible + p.dominance * (resistant - susceptible)
    return tuple(s + p.kill_erosion * (1 - s) for s in (susceptible, heterozygote, resistant))


def survival_by_diplotype(action, p):
    match action:
        case "none":
            return (1,) * len(DIPLOTYPES)
        case "A":
            a = survival_by_dosage(p.lone_susceptible_survival, p)
            return tuple(a[n_a] for n_a, _ in DOSAGES)
        case "B":
            b = survival_by_dosage(p.b_susceptible_survival, p)
            return tuple(b[n_b] for _, n_b in DOSAGES)
        case "weak_mix":
            a = survival_by_dosage(p.weak_mix_a_susceptible_survival, p)
        case "matched_a_mix":
            a = survival_by_dosage(p.lone_susceptible_survival, p)
        case _:
            raise ValueError(f"unknown action: {action!r}")

    b = survival_by_dosage(p.b_susceptible_survival, p)
    return tuple(
        (1 - p.common_escape) * a[n_a] * b[n_b]
        + p.common_escape * min(a[n_a], b[n_b])
        for n_a, n_b in DOSAGES
    )


def allele_density(counts):
    return tuple(
        sum(count * dosage[locus] for count, dosage in zip(counts, DOSAGES))
        for locus in (0, 1)
    )


def frequency(copies, density):
    return copies / (2 * density) if density > 0 else None


def fecundity_weights(cost):
    return tuple((1 - cost * n_a / 2) * (1 - cost * n_b / 2) for n_a, n_b in DOSAGES)


def dormant_carryover(p):
    return (1 - p.emergence) * (1 - p.dormant_mortality)


def run(p, program, years):
    if type(years) is not int or years < 1:
        raise ValueError("years must be a positive integer")

    bank = initial_bank(p.q0, p.starting_bank)
    carry = dormant_carryover(p)
    density = p.canopy_density if program.canopy else p.crop_density
    retained = 1 - p.harvest_capture if program.harvest_control else 1.0
    seed_capacity = retained * p.annual_seed_capacity
    recruitment = p.emergence * p.background_seedling_survival
    fitness = fecundity_weights(p.cost)
    selection = {action: survival_by_diplotype(action, p) for action in program.actions}

    history = []
    for year in range(1, years + 1):
        action = program.actions[(year - 1) % len(program.actions)]
        # Emergence, background survival and treatment all precede crop competition.
        survivors = [
            recruitment * count * survival
            for count, survival in zip(bank, selection[action])
        ]
        weeds = sum(survivors)
        loss = p.max_loss * 0.33 * weeds / (5 + density + 0.33 * weeds)
        gamete_mass = [0.0] * len(HAPLOTYPES)
        for count, weight, haplotypes in zip(survivors, fitness, GAMETES):
            part = count * weight / 4
            for haplotype in haplotypes:
                gamete_mass[haplotype] += part

        # Harvest capture acts on new seed return, after this season's crop loss.
        total_mass = sum(gamete_mass)
        seed_return = seed_capacity * total_mass / (25 + 3 * density + weeds)
        if total_mass:
            seeds = fertilization([mass / total_mass for mass in gamete_mass], seed_return)
        else:
            seeds = [0.0] * len(DIPLOTYPES)

        bank = [carry * old + new for old, new in zip(bank, seeds)]
        total_bank = sum(bank)
        copies_a, copies_b = allele_density(bank)
        adult_copies_a, adult_copies_b = allele_density(survivors)
        history.append(Season(
            year, action, weeds, 100 * loss, total_bank,
            frequency(copies_a, total_bank), frequency(copies_b, total_bank),
            copies_a, copies_b, seed_return,
            frequency(adult_copies_a, weeds), frequency(adult_copies_b, weeds),
        ))
    return history


def first_crossing(history, field, level):
    for row in history:
        value = getattr(row, field)
        if value is not None and value >= level:
            return row.year
    return None


def attribution_witness():
    """Build both attribution counterexamples using exact rational arithmetic."""
    baseline_yield = Fraction("4121.71")
    target_yield = Fraction("5152.14")
    baseline_food = Fraction("106.12")
    target_food = Fraction("132.65")
    baseline_loss = Fraction("0.10")
    target_loss = Fraction("0.11")
    potential = baseline_yield / (1 - baseline_loss)
    half_loss_yield = potential * (1 - baseline_loss / 2)
    nominal_gain = Fraction(1, 4)
    ceiling = {
        "baseline_yield_kg_ha": baseline_yield,
        "b1_target_yield_kg_ha": target_yield,
        "assumed_baseline_loss_fraction_of_weed_free_yield": baseline_loss,
        "b1_target_gain_fraction": (target_yield - baseline_yield) / baseline_yield,
        "b1_target_gain_kg_ha": target_yield - baseline_yield,
        "fixed_weed_free_yield_kg_ha": potential,
        "full_removal_gain_fraction": (potential - baseline_yield) / baseline_yield,
        "half_removal_gain_fraction": (half_loss_yield - baseline_yield) / baseline_yield,
        "full_removal_yield_kg_ha": potential,
        "half_removal_yield_kg_ha": half_loss_yield,
        "full_removal_shortfall_kg_ha": target_yield - potential,
        "half_removal_shortfall_kg_ha": target_yield - half_loss_yield,
        "minimum_loss_fraction_at_printed_target_full_removal": 1 - baseline_yield / target_yield,
        "minimum_loss_fraction_for_nominal_25pct_gain_full_removal": nominal_gain / (1 + nominal_gain),
        "minimum_loss_fraction_for_nominal_25pct_gain_half_removal": nominal_gain / (Fraction(1, 2) + nominal_gain),
        "potential_gain_fraction_needed_for_nominal_25pct_gain_full_removal": (1 + nominal_gain) * baseline_yield / potential - 1,
        "potential_gain_fraction_needed_for_nominal_25pct_gain_half_removal": (1 + nominal_gain) * baseline_yield / half_loss_yield - 1,
    }
    high, low = Fraction(6000), Fraction(2500)
    fertilizer = Fraction(135)
    years = []
    for year, yield_target, food_target, loss in (
        (0, baseline_yield, baseline_food, baseline_loss),
        (1, target_yield, target_food, target_loss),
        (2, target_yield, target_food, target_loss),
    ):
        # Weights are cereal harvested-area shares. The equal-price net cereal
        # index component is proportional to yield at constant area and deductions.
        high_share = (yield_target / (1 - loss) - low) / (high - low)
        high_yield, low_yield = high * (1 - loss), low * (1 - loss)
        combined_yield = high_share * high_yield + (1 - high_share) * low_yield
        combined_potential = high_share * high + (1 - high_share) * low
        cereal_index = 40 * combined_yield / baseline_yield
        noncereal_index = food_target - cereal_index
        years.append({
            "year": year,
            "high_cereal_harvested_area_share": high_share,
            "high_cereal_yield_kg_ha": high_yield,
            "low_cereal_yield_kg_ha": low_yield,
            "high_cereal_weed_loss_fraction": loss,
            "low_cereal_weed_loss_fraction": loss,
            "aggregate_cereal_yield_kg_ha": combined_yield,
            "aggregate_weed_free_cereal_yield_kg_ha": combined_potential,
            "aggregate_weed_loss_fraction": 1 - combined_yield / combined_potential,
            "cereal_index_component": cereal_index,
            "net_noncereal_index_component": noncereal_index,
            "food_production_index": cereal_index + noncereal_index,
            "fertilizer_kg_arable_ha": fertilizer,
        })
    base, later, _ = years
    composition = (
        later["high_cereal_harvested_area_share"] - base["high_cereal_harvested_area_share"]
    ) * (base["high_cereal_yield_kg_ha"] - base["low_cereal_yield_kg_ha"])
    later_share = later["high_cereal_harvested_area_share"]
    within = (
        later_share * (later["high_cereal_yield_kg_ha"] - base["high_cereal_yield_kg_ha"])
        + (1 - later_share) * (later["low_cereal_yield_kg_ha"] - base["low_cereal_yield_kg_ha"])
    )
    return {
        "conditional_ceiling": ceiling,
        "simpson_reversal": {
            "stratum_weed_free_yields_kg_ha": [high, low],
            "cereal_threshold_kg_ha": target_yield,
            "food_index_threshold": target_food,
            "fertilizer_guardrail_kg_arable_ha": Fraction("135.46"),
            "composition_effect_kg_ha": composition,
            "within_stratum_effect_kg_ha": within,
            "years": years,
        },
    }


def analytical_multipliers():
    p = Parameters()
    # Preserve the decimal design values as exact rationals in the analysis.
    p = replace(p, **{name: Fraction(str(value)) for name, value in vars(p).items()})
    susceptible = DIPLOTYPES.index((0, 0))
    heterozygote_a = DIPLOTYPES.index((0, 2))
    double_resistant = DIPLOTYPES.index((3, 3))
    carry = dormant_carryover(p)
    recruitment = p.emergence * p.background_seedling_survival
    result = {}
    for name, action, density, capture, dominance in (
        ("single_a", "A", p.crop_density, 0, p.dominance),
        ("weak_mixture_iwm_h_0_50", "weak_mix", p.canopy_density, p.harvest_capture, p.dominance),
        ("weak_mixture_iwm_h_0_25", "weak_mix", p.canopy_density, p.harvest_capture, Fraction(1, 4)),
    ):
        survival = survival_by_diplotype(action, replace(p, dominance=dominance))
        fitness = fecundity_weights(p.cost)
        competition = 25 + 3 * density
        low_density_scale = p.annual_seed_capacity * recruitment / competition
        multipliers = [carry + (1 - capture) * low_density_scale * s * f for s, f in zip(survival, fitness)]
        result[name] = {
            "lambda_S": multipliers[susceptible],
            "lambda_H": multipliers[heterozygote_a],
            "lambda_double_resistant": multipliers[double_resistant],
        }
        if action == "weak_mix":
            max_survival = max(survival)
            max_weighted_survival = max(s * f for s, f in zip(survival, fitness))
            result[name].update({
                "H_star_without_cost": 1 - (1 - carry) / (low_density_scale * max_survival),
                "H_star_with_cost": 1 - (1 - carry) / (low_density_scale * max_weighted_survival),
                "double_resistant_equilibrium_seeds_per_m2": (
                    (1 - capture) * p.annual_seed_capacity * fitness[double_resistant] / (1 - carry)
                    - competition / (recruitment * survival[double_resistant])
                ),
            })
    return result


def durability_witness():
    p = Parameters()
    arms = {}
    for program in (SINGLE_A, ROTATION, HARVEST_ONLY):
        rows = run(p, program, 10)
        first = rows[0]
        arms[program.name] = {
            "y1_survivors_per_m2": first.survivors_per_m2,
            "y1_loss_pct": first.loss_pct,
            "y1_viable_return_per_m2": first.viable_return_per_m2,
            "end_y1_bank_per_m2": first.bank_per_m2,
            "y2_loss_pct": rows[1].loss_pct,
            "end_y5_bank_per_m2": rows[4].bank_per_m2,
            "end_y10_bank_per_m2": rows[9].bank_per_m2,
            "y10_loss_pct": rows[9].loss_pct,
        }
    lower_dominance = replace(p, dominance=0.25)
    single = run(lower_dominance, SINGLE_A, 7)
    early_mixture = run(lower_dominance, WEAK_MIX_IWM, 30)
    mixture = run(p, WEAK_MIX_IWM, 15)
    return {
        "matched_arms_h_0_50": arms,
        "single_a_h_0_25": {
            "first_bank_q_a_ge_0_95": first_crossing(single, "q_a", 0.95),
            "first_bank_q_a_ge_0_99": first_crossing(single, "q_a", 0.99),
            "y7_weed_free_yield_retained_pct": 100 - single[-1].loss_pct,
            "y7": asdict(single[-1]),
        },
        "weak_mixture_iwm_h_0_50": {f"y{year}": asdict(mixture[year - 1]) for year in (9, 10, 15)},
        "weak_mixture_iwm_h_0_25": {f"y{year}": asdict(early_mixture[year - 1]) for year in (10, 30)},
    }


def rational_report(value):
    if isinstance(value, Fraction):
        return {"exact": str(value), "decimal": float(value)}
    if isinstance(value, dict):
        return {key: rational_report(item) for key, item in value.items()}
    if isinstance(value, list):
        return [rational_report(item) for item in value]
    return value


def baseline(p, years, as_json):
    histories = {program.name: run(p, program, years) for program in PROGRAMS}
    if as_json:
        report = {
            "attribution": rational_report(attribution_witness()),
            "durability": durability_witness(),
            "analytical_multipliers": rational_report(analytical_multipliers()),
            "trajectory_parameters": asdict(p),
            "trajectory_years": years,
            "trajectories": {name: [asdict(row) for row in rows] for name, rows in histories.items()},
        }
        print(json.dumps(report, indent=2, allow_nan=False))
        return

    for name, history in histories.items():
        print(f"\n{name}  (bank qA>=.95: {first_crossing(history, 'q_a', .95)}, "
              f"bank qA>=.99: {first_crossing(history, 'q_a', .99)})")
        print(" yr    weeds/m2  loss_pct      bank/m2          qA          qB    A copies/m2    seed return/m2")
        for s in history:
            q_a = "NA" if s.q_a is None else f"{s.q_a:.6g}"
            q_b = "NA" if s.q_b is None else f"{s.q_b:.6g}"
            print(f"{s.year:3d} {s.survivors_per_m2:11.4f} {s.loss_pct:9.4f} {s.bank_per_m2:12.4f} "
                  f"{q_a:>11} {q_b:>11} {s.copies_a_per_m2:14.6g} {s.viable_return_per_m2:17.5g}")


def check_attribution():
    witness = attribution_witness()
    ceiling = witness["conditional_ceiling"]
    if not (
        ceiling["assumed_baseline_loss_fraction_of_weed_free_yield"] == Fraction(1, 10)
        and ceiling["full_removal_gain_fraction"] == Fraction(1, 9)
        and ceiling["half_removal_gain_fraction"] == Fraction(1, 18)
        and ceiling["b1_target_gain_kg_ha"] == Fraction("1030.43")
        and ceiling["full_removal_shortfall_kg_ha"] == Fraction(128804, 225)
        and ceiling["minimum_loss_fraction_at_printed_target_full_removal"] == Fraction(103043, 515214)
        and ceiling["minimum_loss_fraction_for_nominal_25pct_gain_full_removal"] == Fraction(1, 5)
        and ceiling["minimum_loss_fraction_for_nominal_25pct_gain_half_removal"] == Fraction(1, 3)
    ):
        raise RuntimeError("exact conditional yield ceiling changed")

    reversal = witness["simpson_reversal"]
    base, first, second = reversal["years"]
    if not (
        reversal["stratum_weed_free_yields_kg_ha"] == [6000, 2500]
        and base["high_cereal_harvested_area_share"] == Fraction(187171, 315000)
        and base["aggregate_cereal_yield_kg_ha"] == Fraction("4121.71")
        and base["food_production_index"] == Fraction("106.12")
        and base["cereal_index_component"] == 40
        and base["net_noncereal_index_component"] > 0
        and first["year"] == base["year"] + 1
        and second["year"] == first["year"] + 1
    ):
        raise RuntimeError("exact reversal baseline or consecutive-year design changed")
    for later in (first, second):
        if not (
            later["high_cereal_harvested_area_share"] == Fraction(146357, 155750)
            and later["aggregate_cereal_yield_kg_ha"] == reversal["cereal_threshold_kg_ha"] == Fraction("5152.14")
            and later["food_production_index"] == reversal["food_index_threshold"] == Fraction("132.65")
            and later["cereal_index_component"] == 40 * Fraction(515214, 412171)
            and later["net_noncereal_index_component"] > 0
            and later["fertilizer_kg_arable_ha"] == base["fertilizer_kg_arable_ha"] == 135
            and later["fertilizer_kg_arable_ha"] <= reversal["fertilizer_guardrail_kg_arable_ha"] == Fraction("135.46")
        ):
            raise RuntimeError("synthetic year fails a co-primary threshold or fertilizer guardrail")
        for prefix in ("high_cereal", "low_cereal", "aggregate"):
            if not (
                base[f"{prefix}_weed_loss_fraction"] == Fraction(1, 10)
                and later[f"{prefix}_weed_loss_fraction"] == Fraction(11, 100)
            ):
                raise RuntimeError("exact loss reversal changed")
        for stratum in ("high_cereal", "low_cereal"):
            field = f"{stratum}_yield_kg_ha"
            if not later[field] == Fraction(89, 90) * base[field]:
                raise RuntimeError("within-stratum cereal yields must both fall")
    if not (
        reversal["composition_effect_kg_ha"] > 0
        and reversal["within_stratum_effect_kg_ha"] < 0
        and reversal["composition_effect_kg_ha"] + reversal["within_stratum_effect_kg_ha"]
        == ceiling["b1_target_gain_kg_ha"]
    ):
        raise RuntimeError("composition decomposition changed")


def check_transmission(p):
    for phase in ((0, 3), (1, 2)):  # AB/ab and Ab/aB
        if not Counter(GAMETES[DIPLOTYPES.index(phase)]) == Counter({0: 1, 1: 1, 2: 1, 3: 1}):
            raise RuntimeError(f"double heterozygote {phase} must yield four equiprobable gametes")
    for parents, gametes, dosage in zip(DIPLOTYPES, GAMETES, DOSAGES):
        copies = tuple(sum(HAPLOTYPES[h][locus] for h in gametes) for locus in (0, 1))
        if not gametes[:2] == parents or not copies == tuple(2 * n for n in dosage):
            raise RuntimeError(f"parental gametes or Mendelian transmission changed for {parents}")

    for q in (0.0, p.q0, 0.5, 1.0):
        bank = initial_bank(q, p.starting_bank)
        if not math.isclose(sum(bank), p.starting_bank):
            raise RuntimeError("initial bank mass changed")
        if not all(math.isclose(x, 2 * q * p.starting_bank) for x in allele_density(bank)):
            raise RuntimeError("initial allele density changed")
        neutral = run(replace(p, q0=q, cost=0), UNTREATED, 10)
        if not all(math.isclose(row.q_a, q) and math.isclose(row.q_b, q) for row in neutral):
            raise RuntimeError("neutral allele frequency drifted")


def check_seedbank(p):
    empty = run(replace(p, starting_bank=0), SINGLE_A, 2)
    for row in empty:
        if not (
            row.q_a is row.q_b is row.q_a_survivors is row.q_b_survivors is None
            and row.survivors_per_m2 == row.bank_per_m2 == row.viable_return_per_m2 == 0
            and row.copies_a_per_m2 == row.copies_b_per_m2 == 0
        ):
            raise RuntimeError("zero-bank or zero-adult frequency must be undefined")
    if not first_crossing(empty, "q_a", 0.0) is None:
        raise RuntimeError("undefined frequency was counted as a threshold crossing")

    no_adults = run(replace(p, background_seedling_survival=0), SINGLE_A, 1)[0]
    if not (no_adults.bank_per_m2 > 0 and no_adults.q_a_survivors is no_adults.q_b_survivors is None):
        raise RuntimeError("adult and bank frequency denominators must be independent")

    carry = dormant_carryover(p)
    for row in run(replace(p, harvest_capture=1), HARVEST_ONLY, 3):
        expected_bank = p.starting_bank * carry ** row.year
        if not (
            row.viable_return_per_m2 == 0
            and math.isclose(row.bank_per_m2, expected_bank)
            and math.isclose(row.copies_a_per_m2, 2 * p.q0 * expected_bank)
            and math.isclose(row.copies_b_per_m2, 2 * p.q0 * expected_bank)
        ):
            raise RuntimeError("complete harvest capture must leave only dormant carryover")

    for program in PROGRAMS:
        previous = p.starting_bank
        return_limit = p.annual_seed_capacity * (1 - p.harvest_capture if program.harvest_control else 1)
        for row in run(p, program, 30):
            frequencies = (row.q_a, row.q_b, row.q_a_survivors, row.q_b_survivors)
            if not all(q is None or 0 <= q <= 1 + 1e-12 for q in frequencies):
                raise RuntimeError(f"frequency bounds failed for {program.name}, year {row.year}")
            if not (
                0 <= row.loss_pct < 100 * p.max_loss
                and 0 <= row.viable_return_per_m2 <= return_limit
                and 0 <= row.copies_a_per_m2 <= 2 * row.bank_per_m2 * (1 + 1e-12)
                and 0 <= row.copies_b_per_m2 <= 2 * row.bank_per_m2 * (1 + 1e-12)
            ):
                raise RuntimeError(f"endpoint bounds failed for {program.name}, year {row.year}")
            expected_bank = carry * previous + row.viable_return_per_m2
            bank_bound = carry ** row.year * p.starting_bank + return_limit * (1 - carry ** row.year) / (1 - carry)
            if not math.isclose(row.bank_per_m2, expected_bank, rel_tol=1e-12):
                raise RuntimeError(f"bank mass balance failed for {program.name}, year {row.year}")
            if not 0 <= row.bank_per_m2 <= bank_bound:
                raise RuntimeError(f"geometric bank bound failed for {program.name}, year {row.year}")
            previous = row.bank_per_m2

        for row in run(replace(p, q0=0), program, 12):
            if not row.copies_a_per_m2 == row.copies_b_per_m2 == 0:
                raise RuntimeError(f"resistance emerged without initial copies in {program.name}")


def check_matched_arms(p):
    single, rotation, harvest = (run(p, program, 10) for program in (SINGLE_A, ROTATION, HARVEST_ONLY))
    first, first_harvest = single[0], harvest[0]
    if not first == rotation[0]:
        raise RuntimeError("single A and rotation starting with A must match in the entire first row")
    in_season = ("action", "survivors_per_m2", "loss_pct", "q_a_survivors", "q_b_survivors")
    if not all(getattr(first, field) == getattr(first_harvest, field) for field in in_season):
        raise RuntimeError("harvest control changed an in-season Year-1 endpoint")
    if not (
        math.isclose(first_harvest.viable_return_per_m2 / first.viable_return_per_m2, 1 - p.harvest_capture)
        and math.isclose(first.bank_per_m2 - first_harvest.bank_per_m2, p.harvest_capture * first.viable_return_per_m2)
        and harvest[1].loss_pct < single[1].loss_pct < first.loss_pct
    ):
        raise RuntimeError("harvest capture must reduce Year-1 return and Year-2 loss")
    for history in (single, rotation, harvest):
        if not history[-1].bank_per_m2 > p.starting_bank or not history[-1].loss_pct > 50:
            raise RuntimeError("expected bank and loss rebound in all three matched arms")

    for shared in (0, 0.5, 1):
        config = replace(p, common_escape=shared)
        lone = survival_by_diplotype("A", config)
        mixture = survival_by_diplotype("matched_a_mix", config)
        if not all(combined <= single + 1e-15 for combined, single in zip(mixture, lone)):
            raise RuntimeError("matched-A joint survival exceeded the A margin")
    if not run(p, MATCHED_A_IWM, 1)[0].survivors_per_m2 < run(p, SINGLE_A_IWM, 1)[0].survivors_per_m2:
        raise RuntimeError("matched-A mixture should strictly lower reference Year-1 survivors")

    low_h = replace(p, dominance=0.25)
    lower = run(low_h, SINGLE_A, 7)
    if not (
        first_crossing(lower, "q_a", 0.95) == 6
        and first_crossing(lower, "q_a", 0.99) == 7
        and lower[-1].q_a > 0.99
        and lower[-1].bank_per_m2 > 36_000
    ):
        raise RuntimeError("lower-dominance Year-7 threshold witness changed")
    mixture = run(p, WEAK_MIX_IWM, 15)
    low_h_mixture = run(low_h, WEAK_MIX_IWM, 30)
    if not (
        0 < mixture[8].bank_per_m2 < mixture[9].bank_per_m2 < 0.1
        and mixture[14].bank_per_m2 > 4_000
        and 0 < low_h_mixture[9].bank_per_m2 < 0.01
        and low_h_mixture[29].bank_per_m2 > 13_000
    ):
        raise RuntimeError("the mixture plus harvest and canopy should rebound after early depletion")


def check_invariants():
    p = Parameters()
    check_attribution()
    check_transmission(p)
    check_seedbank(p)
    check_matched_arms(p)

    multipliers = analytical_multipliers()
    reference = multipliers["weak_mixture_iwm_h_0_50"]
    if not (
        multipliers["single_a"]["lambda_S"] == Fraction(30443, 162500)
        and multipliers["single_a"]["lambda_H"] == Fraction(40222539, 1000000)
        and multipliers["weak_mixture_iwm_h_0_25"]["lambda_H"] == Fraction(3149517, 4040000)
        and reference["lambda_S"] == Fraction(20426, 63125)
        and reference["lambda_H"] == Fraction(12535677, 10100000)
        and reference["lambda_double_resistant"] == Fraction(1842885023, 101000000)
        and reference["H_star_with_cost"] == Fraction(1796376543, 1832704223)
        and reference["H_star_without_cost"] == Fraction(24929619, 25383715)
    ):
        raise RuntimeError("low-density growth or harvest-contraction threshold changed")

    try:
        survival_by_diplotype("unknown", p)
    except ValueError:
        pass
    else:
        raise RuntimeError("unknown action did not fail")
    for overrides in ({"emergence": 1.01}, {"starting_bank": -1}, {"crop_density": math.inf}, {"q0": math.nan}):
        try:
            replace(p, **overrides)
        except ValueError:
            continue
        raise RuntimeError(f"invalid parameter entry accepted: {overrides}")

    susceptible = DIPLOTYPES.index((0, 0))
    changed = replace(p, weak_mix_a_susceptible_survival=0.2)
    if not (
        survival_by_diplotype("B", p) == survival_by_diplotype("B", changed)
        and survival_by_diplotype("weak_mix", p)[susceptible] < survival_by_diplotype("weak_mix", changed)[susceptible]
    ):
        raise RuntimeError("B and weak-mixture A survival settings must be independent")


def sensitivity(years, dump):
    axes = {
        "q0": (1e-8, 1e-6, 1e-4),
        "dominance": (0.0, 0.25, 0.50, 0.75, 1.0),
        "emergence": (0.45, 0.64, 0.82),
        "dormant_mortality": (0.20, 0.44, 0.84),
        "cost": (0.0, 0.05, 0.20),
        "kill_erosion": (0.0, 0.02, 0.05, 0.10),
        "lone_susceptible_survival": (0.001, 0.0043, 0.05),
    }
    totals = Counter()
    crossing = {program.name: Counter() for program in CORE_PROGRAMS}
    slices = {factor: {value: Counter() for value in values} for factor, values in axes.items()}
    writer = csv.writer(sys.stdout) if dump else None
    if writer:
        writer.writerow((
            *axes, "program", "loss_y1_pct", "loss_final_pct", "bank_final_per_m2",
            "q_a_final", "q_b_final", "copies_a_final_per_m2", "first_q_a_95", "first_q_a_99",
        ))
    for values in product(*axes.values()):
        config = dict(zip(axes, values))
        p = replace(Parameters(), **config)
        histories = [run(p, program, years) for program in CORE_PROGRAMS]
        single, _, mixture, _, combined = histories
        hit = first_crossing(single, "q_a", 0.99)
        counts = {
            "cases": 1,
            "single_best_vs_weak_mixtures_y1": single[0].loss_pct < min(mixture[0].loss_pct, combined[0].loss_pct),
            "single_q99_by_7": hit is not None and hit <= 7,
            "single_q99_by_end": hit is not None,
            "single_bank_gain": single[-1].bank_per_m2 > p.starting_bank,
            "iwm_bank_down": combined[-1].bank_per_m2 < p.starting_bank,
            "iwm_lower_loss": combined[-1].loss_pct < single[-1].loss_pct,
            "iwm_lower_a_copies": combined[-1].copies_a_per_m2 < single[-1].copies_a_per_m2,
        }
        totals.update(counts)
        for factor, value in config.items():
            slices[factor][value].update(counts)
        for program, rows in zip(CORE_PROGRAMS, histories):
            first_95 = first_crossing(rows, "q_a", 0.95)
            first_99 = first_crossing(rows, "q_a", 0.99)
            crossing[program.name].update({"q95": first_95 is not None, "q99": first_99 is not None})
            if writer:
                head, tail = rows[0], rows[-1]
                writer.writerow((
                    *values, program.name, head.loss_pct, tail.loss_pct, tail.bank_per_m2,
                    tail.q_a, tail.q_b, tail.copies_a_per_m2, first_95, first_99,
                ))

    if not writer:
        print(f"Factorial grid: {totals['cases']} cases, {len(CORE_PROGRAMS)} programs, {years} seasons")
        print("Unweighted design-point counts.")
        print(json.dumps({"totals": totals, "crossings": crossing, "slices": slices}, indent=2))


def delivery_stress(years):
    writer = csv.writer(sys.stdout)
    writer.writerow((
        "common_escape", "kill_erosion", "seed_capacity_per_m2", "harvest_capture",
        "bank_final_per_m2", "q_a_final", "q_b_final", "loss_final_pct",
    ))
    for shared, erosion, capacity, capture in product(
        (0.0, 0.5, 1.0), (0.0, 0.02, 0.05, 0.10), (17_500, 35_000, 70_000), (0.4, 0.6, 0.8)
    ):
        p = replace(Parameters(), common_escape=shared, kill_erosion=erosion,
                    annual_seed_capacity=capacity, harvest_capture=capture)
        tail = run(p, WEAK_MIX_IWM, years)[-1]
        writer.writerow((shared, erosion, capacity, capture, tail.bank_per_m2, tail.q_a, tail.q_b, tail.loss_pct))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--years", type=int, default=10)
    parser.add_argument("--dominance", type=float, help="override dominance for baseline trajectories")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--json", action="store_true", help="reference witnesses and baseline trajectories as JSON")
    group.add_argument("--sweep", action="store_true", help="factorial sensitivity counts and slices")
    group.add_argument("--sweep-csv", action="store_true", help="every factorial result as CSV")
    group.add_argument("--delivery-stress", action="store_true", help="mixture delivery stress grid as CSV")
    group.add_argument("--check", action="store_true", help="run deterministic model checks")
    args = parser.parse_args()
    if args.years < 1:
        parser.error("--years must be positive")
    if (args.sweep or args.sweep_csv) and args.years < 7:
        parser.error("the sweep tracks Year-7 crossings and requires --years >= 7")
    if args.dominance is not None:
        if not 0 <= args.dominance <= 1:
            parser.error("--dominance must be between zero and one")
        if args.sweep or args.sweep_csv or args.delivery_stress or args.check:
            parser.error("--dominance only applies to baseline trajectories")

    if args.check:
        check_invariants()
        print("Attribution, durability, and model checks passed")
    elif args.delivery_stress:
        delivery_stress(args.years)
    elif args.sweep or args.sweep_csv:
        sensitivity(args.years, args.sweep_csv)
    else:
        p = Parameters()
        if args.dominance is not None:
            p = replace(p, dominance=args.dominance)
        baseline(p, args.years, args.json)


if __name__ == "__main__":
    main()
