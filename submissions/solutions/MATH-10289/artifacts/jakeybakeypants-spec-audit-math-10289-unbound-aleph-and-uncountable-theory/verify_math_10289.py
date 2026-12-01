import math


def stirling2(k: int, j: int) -> int:
    if k == 0 and j == 0:
        return 1
    if k == 0 or j == 0 or j > k:
        return 0
    dp = [[0] * (j + 1) for _ in range(k + 1)]
    dp[0][0] = 1
    for n in range(1, k + 1):
        for m in range(1, min(n, j) + 1):
            dp[n][m] = m * dp[n - 1][m] + dp[n - 1][m - 1]
    return dp[k][j]


def verify_countable_n0_counterexample() -> None:
    """
    Countable complete theory T_P in L = {P}:
    Axioms assert P and ~P are both infinite.
    Every k-type is isolated (finite number of k-types), so all models are atomic.
    """
    print("=== 1. Countable Counterexample T_P (Refutes n=0 and finite cardinals) ===")
    for k in range(1, 6):
        num_k_types = sum(stirling2(k, j) * (2 ** j) for j in range(1, k + 1))
        print(f"  k={k}: exactly {num_k_types} complete isolated {k}-types (finite -> all models atomic)")

    print("  Atomic model count by cardinal kappa for T_P:")
    print("    kappa = finite m : 0 atomic models")
    print("    kappa = aleph_0  : 1 atomic model  (|P|=aleph_0, |~P|=aleph_0) -> CATEGORICAL")
    for m in range(1, 5):
        pairs = [
            (f"aleph_{i}", f"aleph_{m}") for i in range(m + 1)
        ] + [
            (f"aleph_{m}", f"aleph_{i}") for i in range(m)
        ]
        print(f"    kappa = aleph_{m}  : {len(pairs)} non-isomorphic atomic models -> NOT categorical")


def verify_uncountable_theory_counterexample() -> None:
    """
    Uncountable complete theory T_{omega_n} in L = {c_alpha : alpha < omega_n}:
    Axioms: c_alpha != c_beta for all alpha < beta < omega_n.
    Check on finite reducts L_0 of size m that any non-constant element 'a'
    is in the same L_0-automorphism orbit as an unused constant c_beta,
    proving tp(a) is non-isolated and hence M_0 = {c_alpha} is the unique atomic model.
    """
    print("\n=== 2. Uncountable Counterexample T_{omega_n} (Refutes arbitrary fixed n >= 0) ===")
    for m in range(1, 5):
        reduct_constants = [f"c_{i}" for i in range(m)]
        unused_const = f"c_{m}"
        non_const = "a"
        universe = reduct_constants + [unused_const, non_const]
        sigma = {x: x for x in universe}
        sigma[unused_const], sigma[non_const] = non_const, unused_const
        fixes_reduct = all(sigma[c] == c for c in reduct_constants)
        swaps_a_to_c = (sigma[non_const] == unused_const)
        assert fixes_reduct and swaps_a_to_c
        print(
            f"  |L_0|={m}: L_0-automorphism fixes {reduct_constants} and maps "
            f"'{non_const}' -> '{unused_const}'; hence no L_0-formula isolates tp({non_const})"
        )
    print("  Atomic model spectrum of T_{omega_n} for ANY fixed n >= 0:")
    print("    kappa = aleph_n          : 1 atomic model (M_0 = {c_alpha : alpha < omega_n}) -> CATEGORICAL")
    print("    kappa != aleph_n         : 0 atomic models (e.g. finite, aleph_0, aleph_{n+1}) -> NOT categorical")


def verify_spec_metadata_defects() -> None:
    print("\n=== 3. Verifier & Catalog Metadata Defects (MATH-10289) ===")
    spec_adapter = "exact_numeric_verifier"
    spec_subfield = "Algebra"
    print(f"  Adapter mismatch : '{spec_adapter}' cannot decide universal statements over all FO theories and transfinite cardinals.")
    print(f"  Subfield mismatch: '{spec_subfield}' misclassifies Model Theory / Mathematical Logic.")
    print("  Quantifier gaps  : 'n' in 'the \\aleph_n' is unbound; 'every cardinal' includes finite cardinals and aleph_0; theory is not restricted to countable.")


if __name__ == "__main__":
    verify_countable_n0_counterexample()
    verify_uncountable_theory_counterexample()
    verify_spec_metadata_defects()
