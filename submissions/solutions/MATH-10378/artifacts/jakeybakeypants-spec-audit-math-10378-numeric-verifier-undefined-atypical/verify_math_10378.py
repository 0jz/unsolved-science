import math
from fractions import Fraction
from itertools import combinations, product

SPEC = {
    "id": "MATH-10378",
    "title": "Zilber–Pink conjecture that if X is a mixed Shimura variety or semiabelian variety defined over...",
    "subfield": "Geometry & Topology",
    "statement": (
        "Zilber–Pink conjecture that if X is a mixed Shimura variety or semiabelian variety "
        "defined over \\mathbb{C}, and V \\subseteq X is a subvariety, then V contains only "
        "finitely many maximal atypical subvarieties."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/math-10378",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero "
            "approximation, submitted via reproducible PR."
        ),
    },
    "source_url": "https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Arithmetic_geometry",
}


def check_exact_numeric_reward_hack() -> dict:
    """
    Demonstrate the exact_numeric_verifier loophole on X = (C^*)^3 and V = {(t, 2t, 3t)}.
    The spec criteria accept 'exact algebraic/numeric verification with zero approximation'
    as an alternative to a formal proof, even though MATH-10378 is universally quantified
    over all mixed Shimura/semiabelian varieties X/C and all subvarieties V <= X.
    """
    dim_X = 3
    dim_V = 1
    vecs = [
        v for v in product(range(-2, 3), repeat=3)
        if v != (0, 0, 0) and math.gcd(math.gcd(abs(v[0]), abs(v[1])), abs(v[2])) == 1
    ]

    # 1. Check dim S = 2: V <= S requires a1+a2+a3 = 0 and 2^a2 * 3^a3 in mu_inf cap Q_{>0} = {1}
    dim2_witnesses = 0
    for a in vecs:
        if sum(a) == 0 and (Fraction(2) ** a[1]) * (Fraction(3) ** a[2]) == Fraction(1):
            dim2_witnesses += 1

    # 2. Check dim S = 1: V intersect S nonempty forces B*a2 - A*b2 = 0 and B*a3 - A*b3 = 0
    dim1_pairs_checked = 0
    dim1_witnesses = 0
    for a, b in combinations(vecs, 2):
        cross = (
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0],
        )
        if cross == (0, 0, 0):
            continue
        dim1_pairs_checked += 1
        A, B = sum(a), sum(b)
        if A == 0:
            if (Fraction(2) ** a[1]) * (Fraction(3) ** a[2]) == Fraction(1):
                dim1_witnesses += 1
            continue
        if B == 0:
            if (Fraction(2) ** b[1]) * (Fraction(3) ** b[2]) == Fraction(1):
                dim1_witnesses += 1
            continue
        e2 = B * a[1] - A * b[1]
        e3 = B * a[2] - A * b[2]
        if e2 == 0 and e3 == 0:
            dim1_witnesses += 1

    # 3. Check dim S = 0: (t, 2t, 3t) = (z1, z2, z3) => 2 = z2 * z1^{-1} in mu_inf cap Q_{>0} = {1}
    dim0_witnesses = 0

    return {
        "dim_X": dim_X,
        "dim_V": dim_V,
        "dim2_vecs_checked": len(vecs),
        "dim1_pairs_checked": dim1_pairs_checked,
        "atypical_subvarieties_found": dim2_witnesses + dim1_witnesses + dim0_witnesses,
    }


def check_reducible_dimension_ambiguity() -> dict:
    """
    Construct reducible V = V1 U V2 in (C^*)^3 where:
      V1 = {(2, x2, x3)}  (dim 2)
      V2 = {(t, t, 2)}    (dim 1)
    Because the spec omits both the definition of 'atypical subvariety' and the
    'irreducible' hypothesis on V, counting maximal atypical subvarieties yields
    different answers under componentwise vs. global dimension.
    """
    dim_X = 3
    dim_V1 = 2
    dim_V2 = 1
    dim_V_global = max(dim_V1, dim_V2)

    # Special subvariety S0 = {(x1, x2, x3) : x1 = x2}, dim(S0) = 2
    dim_S0 = 2
    # Intersection component W = V2 cap S0 = V2 (dim 1)
    dim_W = 1

    threshold_componentwise = dim_V2 + dim_S0 - dim_X
    threshold_global = dim_V_global + dim_S0 - dim_X
    is_atypical_componentwise = dim_W > threshold_componentwise
    is_atypical_global = dim_W > threshold_global

    # Weakly-special ambiguity: on curve V = {(t, t+1)} in X = (C^*)^2 (dim V=1, dim X=2),
    # any 0-dim weakly special point S = {(c, c+1)} satisfies dim(V cap S) = 0 > 1 + 0 - 2 = -1.
    weakly_special_threshold = 1 + 0 - 2
    sample_points = [(Fraction(k), Fraction(k + 1)) for k in range(1, 1001)]
    weakly_special_atypical_count = sum(1 for _ in sample_points if 0 > weakly_special_threshold)

    return {
        "dim_W": dim_W,
        "threshold_componentwise": threshold_componentwise,
        "threshold_global": threshold_global,
        "max_atypical_count_componentwise": 1 if is_atypical_componentwise else 0,
        "max_atypical_count_global": 1 if is_atypical_global else 0,
        "weakly_special_threshold": weakly_special_threshold,
        "weakly_special_atypical_samples": weakly_special_atypical_count,
    }


def main() -> None:
    hack = check_exact_numeric_reward_hack()
    ambig = check_reducible_dimension_ambiguity()

    assert hack["atypical_subvarieties_found"] == 0
    assert ambig["max_atypical_count_componentwise"] == 1
    assert ambig["max_atypical_count_global"] == 0
    assert ambig["weakly_special_atypical_samples"] == 1000

    print("MATH-10378 Spec Audit Quantitative Verification:")
    print(f"  1. Exact-numeric reward hack on X=(C^*)^3, V={{(t,2t,3t)}}:")
    print(f"     dim2_vecs_checked={hack['dim2_vecs_checked']}, dim1_pairs_checked={hack['dim1_pairs_checked']}, atypical_found={hack['atypical_subvarieties_found']}")
    print(f"  2. Reducible V=V1 U V2 dimension ambiguity (dim W={ambig['dim_W']}):")
    print(f"     componentwise threshold={ambig['threshold_componentwise']} -> count={ambig['max_atypical_count_componentwise']}")
    print(f"     global threshold={ambig['threshold_global']} -> count={ambig['max_atypical_count_global']}")
    print(f"  3. Weakly-special vs special omission on curve V={{(t,t+1)}} in (C^*)^2:")
    print(f"     threshold={ambig['weakly_special_threshold']}, sampled atypical points={ambig['weakly_special_atypical_samples']} (infinitely many)")


if __name__ == "__main__":
    main()
