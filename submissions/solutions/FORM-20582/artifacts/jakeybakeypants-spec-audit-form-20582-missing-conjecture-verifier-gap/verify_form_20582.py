from fractions import Fraction
from itertools import combinations_with_replacement


def get_monomials(n_vars: int, deg: int) -> list[tuple[int, ...]]:
    mons = []
    for comb in combinations_with_replacement(range(n_vars), deg):
        exp = [0] * n_vars
        for idx in comb:
            exp[idx] += 1
        mons.append(tuple(exp))
    mons.sort(reverse=True)
    return mons


def rref_fraction(rows: list[list[Fraction]], n_cols: int) -> tuple[list[list[Fraction]], list[int]]:
    mat = [row[:] for row in rows]
    pivots = []
    r = 0
    n_rows = len(mat)
    for c in range(n_cols):
        if r >= n_rows:
            break
        piv = None
        for i in range(r, n_rows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = Fraction(1) / mat[r][c]
        mat[r] = [v * inv for v in mat[r]]
        for i in range(n_rows):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                mat[i] = [mat[i][j] - factor * mat[r][j] for j in range(n_cols)]
        pivots.append(c)
        r += 1
    return mat[:len(pivots)], pivots


def nullspace_basis(rows: list[list[Fraction]], n_cols: int) -> list[list[Fraction]]:
    rref, pivots = rref_fraction(rows, n_cols)
    pivot_set = set(pivots)
    free_cols = [c for c in range(n_cols) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n_cols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -rref[row_idx][fc]
        basis.append(vec)
    return basis


def poly_to_vec(poly_terms: dict[tuple[int, ...], int], mon_idx: dict[tuple[int, ...], int]) -> list[Fraction]:
    vec = [Fraction(0)] * len(mon_idx)
    for exp, coeff in poly_terms.items():
        vec[mon_idx[exp]] += Fraction(coeff)
    return vec


def mul_poly_by_mon(poly_terms: dict[tuple[int, ...], int], mon: tuple[int, ...]) -> dict[tuple[int, ...], int]:
    out = {}
    for exp, coeff in poly_terms.items():
        new_exp = tuple(a + b for a, b in zip(exp, mon))
        out[new_exp] = out.get(new_exp, 0) + coeff
    return out


def ideal_degree_space(
    gens: list[tuple[int, dict[tuple[int, ...], int]]],
    n_vars: int,
    deg: int,
) -> tuple[list[list[Fraction]], list[int], list[tuple[int, ...]]]:
    mons_deg = get_monomials(n_vars, deg)
    mon_idx = {m: i for i, m in enumerate(mons_deg)}
    rows = []
    for g_deg, g_terms in gens:
        if g_deg > deg:
            continue
        for m in get_monomials(n_vars, deg - g_deg):
            prod = mul_poly_by_mon(g_terms, m)
            rows.append(poly_to_vec(prod, mon_idx))
    basis, pivots = rref_fraction(rows, len(mons_deg))
    return basis, pivots, mons_deg


def hilbert_function(gens: list[tuple[int, dict[tuple[int, ...], int]]], n_vars: int, max_deg: int) -> list[int]:
    hf = []
    for d in range(max_deg + 1):
        _, pivots, mons_d = ideal_degree_space(gens, n_vars, d)
        hf.append(len(mons_d) - len(pivots))
    return hf


def reduce_vec(vec: list[Fraction], rref_rows: list[list[Fraction]], pivots: list[int]) -> list[Fraction]:
    rem = vec[:]
    for row, pc in zip(rref_rows, pivots):
        if rem[pc] != 0:
            factor = rem[pc]
            rem = [rem[j] - factor * row[j] for j in range(len(rem))]
    return rem


def colon_degree_basis(
    I_gens: list[tuple[int, dict[tuple[int, ...], int]]],
    J_gens: list[tuple[int, dict[tuple[int, ...], int]]],
    n_vars: int,
    deg: int,
) -> list[list[Fraction]]:
    mons_d = get_monomials(n_vars, deg)
    n_d = len(mons_d)
    constraints = []
    for j_deg, j_terms in J_gens:
        target_deg = deg + j_deg
        I_rref, I_pivots, mons_target = ideal_degree_space(I_gens, n_vars, target_deg)
        mon_idx_target = {m: i for i, m in enumerate(mons_target)}
        rem_cols = []
        for m in mons_d:
            prod = mul_poly_by_mon(j_terms, m)
            v = poly_to_vec(prod, mon_idx_target)
            rem_cols.append(reduce_vec(v, I_rref, I_pivots))
        for row_idx in range(len(mons_target)):
            eq = [rem_cols[col_idx][row_idx] for col_idx in range(n_d)]
            if any(val != 0 for val in eq):
                constraints.append(eq)
    return nullspace_basis(constraints, n_d)


def same_subspace(basis_a: list[list[Fraction]], basis_b: list[list[Fraction]], n_cols: int) -> bool:
    rref_a, piv_a = rref_fraction(basis_a, n_cols)
    rref_b, piv_b = rref_fraction(basis_b, n_cols)
    return piv_a == piv_b and rref_a == rref_b


def main() -> None:
    spec = {
        "id": "FORM-20582",
        "title": "Complete intersection liaison and Gorenstein liaison: new results and open problems",
        "statement": "Peer-reviewed open frontier (2000, 3 citations) in Mathematics > Algebra. Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs.",
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-20582",
        "compute_runs_on": "contributor_local",
    }

    print("=== FORM-20582 Spec Audit ===")
    print(f"Statement word count: {len(spec['statement'].split())} (generic catalog summary; zero formal predicates)")
    print(f"Tier/Adapter mismatch: tier={spec['tier']} vs adapter={spec['adapter']}")
    print(f"Verifier status: {spec['verifier_repo']} on {spec['compute_runs_on']}")

    # 1. Codimension 2 in Q[x, y]: CI-liaison == Gorenstein liaison
    I2 = [(2, {(2, 0): 1}), (2, {(1, 1): 1}), (2, {(0, 2): 1})]
    C2 = [(2, {(2, 0): 1}), (2, {(0, 2): 1})]
    m2 = [(1, {(1, 0): 1}), (1, {(0, 1): 1})]

    hf_C2 = hilbert_function(C2, 2, 3)
    hf_I2 = hilbert_function(I2, 2, 3)
    hf_m2 = hilbert_function(m2, 2, 3)
    col_C2_I2_deg1 = colon_degree_basis(C2, I2, 2, 1)
    m2_deg1, _, _ = ideal_degree_space(m2, 2, 1)
    col_C2_m2_deg2 = colon_degree_basis(C2, m2, 2, 2)
    I2_deg2, _, _ = ideal_degree_space(I2, 2, 2)

    assert hf_C2 == [1, 2, 1, 0]
    assert hf_I2 == [1, 2, 0, 0]
    assert hf_m2 == [1, 0, 0, 0]
    assert same_subspace(col_C2_I2_deg1, m2_deg1, 2)
    assert same_subspace(col_C2_m2_deg2, I2_deg2, 3)

    print("\n[Case A: Codimension 2 in Q[x,y] - Gorenstein == CI]")
    print(f"  H(R/C2) = {hf_C2}, H(R/I2) = {hf_I2}, H(R/(C2:I2)) = {hf_m2}")
    print("  Exact 1-step CI link verified: (C2 : m^2) = m and (C2 : m) = m^2")

    # 2. Codimension 3 in Q[x, y, z]: Non-CI Gorenstein liaison diverges from CI-liaison
    # G = (xy, xz, yz, x^2 - y^2, y^2 - z^2): 5-generator Artinian Gorenstein ideal
    G = [
        (2, {(1, 1, 0): 1}),
        (2, {(1, 0, 1): 1}),
        (2, {(0, 1, 1): 1}),
        (2, {(2, 0, 0): 1, (0, 2, 0): -1}),
        (2, {(0, 2, 0): 1, (0, 0, 2): -1}),
    ]
    I3 = [
        (2, {(2, 0, 0): 1}), (2, {(1, 1, 0): 1}), (2, {(1, 0, 1): 1}),
        (2, {(0, 2, 0): 1}), (2, {(0, 1, 1): 1}), (2, {(0, 0, 2): 1}),
    ]
    m3 = [(1, {(1, 0, 0): 1}), (1, {(0, 1, 0): 1}), (1, {(0, 0, 1): 1})]

    hf_G = hilbert_function(G, 3, 3)
    hf_I3 = hilbert_function(I3, 3, 3)
    hf_m3 = hilbert_function(m3, 3, 3)

    col_G_I3_deg1 = colon_degree_basis(G, I3, 3, 1)
    m3_deg1, _, _ = ideal_degree_space(m3, 3, 1)
    col_G_m3_deg2 = colon_degree_basis(G, m3, 3, 2)
    I3_deg2, _, _ = ideal_degree_space(I3, 3, 2)

    assert hf_G == [1, 3, 1, 0]
    assert sum(hf_G) == 5
    assert hf_I3 == [1, 3, 0, 0]
    assert hf_m3 == [1, 0, 0, 0]
    assert same_subspace(col_G_I3_deg1, m3_deg1, 3)
    assert same_subspace(col_G_m3_deg2, I3_deg2, 6)

    # Check two distinct 3-quadric complete intersections C_diag and C_mix inside m^2
    C_diag = [(2, {(2, 0, 0): 1}), (2, {(0, 2, 0): 1}), (2, {(0, 0, 2): 1})]
    C_mix = [
        (2, {(2, 0, 0): 1, (0, 1, 1): 1}),
        (2, {(0, 2, 0): 1, (1, 0, 1): 1}),
        (2, {(0, 0, 2): 1, (1, 1, 0): 1}),
    ]
    hf_Cdiag = hilbert_function(C_diag, 3, 4)
    hf_Cmix = hilbert_function(C_mix, 3, 4)
    assert hf_Cdiag == [1, 3, 3, 1, 0]
    assert hf_Cmix == [1, 3, 3, 1, 0]

    col_Cdiag_I3_deg1 = colon_degree_basis(C_diag, I3, 3, 1)
    col_Cmix_I3_deg1 = colon_degree_basis(C_mix, I3, 3, 1)
    assert len(col_Cdiag_I3_deg1) == 0
    assert len(col_Cmix_I3_deg1) == 0

    print("\n[Case B: Codimension 3 in Q[x,y,z] - G-liaison != CI-liaison]")
    print(f"  Non-CI Gorenstein ideal G (5 quadrics): H(R/G) = {hf_G}, deg(R/G) = {sum(hf_G)}")
    print(f"  1-step G-link of m^2: (G : m^2)_1 dim = {len(col_G_I3_deg1)} (= m), H(R/m^2) = {hf_I3}, H(R/m) = {hf_m3}")
    print(f"  CI C_diag = (x^2,y^2,z^2): H(R/C_diag) = {hf_Cdiag}, deg = {sum(hf_Cdiag)}, dim(C_diag : m^2)_1 = {len(col_Cdiag_I3_deg1)}")
    print(f"  CI C_mix  = (x^2+yz,y^2+xz,z^2+xy): H(R/C_mix) = {hf_Cmix}, deg = {sum(hf_Cmix)}, dim(C_mix : m^2)_1 = {len(col_Cmix_I3_deg1)}")
    print("\nConclusion: Bounded exact_numeric_verifier passes on c=2 or 1-step G-links fail to capture universal c>=3 CI vs Gorenstein liaison conjectures.")


if __name__ == "__main__":
    main()
