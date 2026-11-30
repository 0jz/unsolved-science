from fractions import Fraction


def exact_rank(matrix: list[list[int]], nrows: int, ncols: int) -> int:
    """Compute exact matrix rank over Q using Fraction Gaussian elimination."""
    if nrows == 0 or ncols == 0:
        return 0
    mat = [[Fraction(matrix[r][c]) for c in range(ncols)] for r in range(nrows)]
    rank = 0
    for col in range(ncols):
        pivot = None
        for r in range(rank, nrows):
            if mat[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        pv = mat[rank][col]
        for c in range(col, ncols):
            mat[rank][c] /= pv
        for r in range(nrows):
            if r != rank and mat[r][col] != 0:
                factor = mat[r][col]
                for c in range(col, ncols):
                    mat[r][c] -= factor * mat[rank][c]
        rank += 1
    return rank


def mult_matrix(cu: int, cv: int, deg: int) -> list[list[int]]:
    """Matrix of multiplication by (cu*u + cv*v): S_deg -> S_{deg+1} over Q[u,v]."""
    if deg < 0:
        return []
    rows = deg + 2
    cols = deg + 1
    mat = [[0] * cols for _ in range(rows)]
    for i in range(cols):
        mat[i][i] += cu
        mat[i + 1][i] += cv
    return mat


def koszul_homology_deg(f1: tuple[int, int], f2: tuple[int, int], d: int) -> tuple[int, int, int]:
    """
    Compute exact (dim H_0, dim H_1, dim H_2) in homogeneous degree d for the
    Koszul complex K_*(f1, f2) over S = Q[u, v], where f1, f2 are linear forms.
    """
    dim_d = d + 1 if d >= 0 else 0
    dim_dm1 = d if d - 1 >= 0 else 0
    dim_dm2 = d - 1 if d - 2 >= 0 else 0

    m1_dm1 = mult_matrix(f1[0], f1[1], d - 1)
    m2_dm1 = mult_matrix(f2[0], f2[1], d - 1)
    m1_dm2 = mult_matrix(f1[0], f1[1], d - 2)
    m2_dm2 = mult_matrix(f2[0], f2[1], d - 2)

    # D1: S_{d-1}^2 -> S_d, (a, b) -> f1*a + f2*b
    d1 = [[0] * (2 * dim_dm1) for _ in range(dim_d)]
    for r in range(dim_d):
        for c in range(dim_dm1):
            d1[r][c] = m1_dm1[r][c]
            d1[r][dim_dm1 + c] = m2_dm1[r][c]

    # D2: S_{d-2} -> S_{d-1}^2, c -> (-f2*c, f1*c)
    d2 = [[0] * dim_dm2 for _ in range(2 * dim_dm1)]
    for r in range(dim_dm1):
        for c in range(dim_dm2):
            d2[r][c] = -m2_dm2[r][c]
            d2[dim_dm1 + r][c] = m1_dm2[r][c]

    # Verify chain complex property D1 * D2 == 0
    for r in range(dim_d):
        for c in range(dim_dm2):
            val = sum(d1[r][k] * d2[k][c] for k in range(2 * dim_dm1))
            assert val == 0, f"Chain complex check failed at degree {d}"

    r1 = exact_rank(d1, dim_d, 2 * dim_dm1)
    r2 = exact_rank(d2, 2 * dim_dm1, dim_dm2)

    h0 = dim_d - r1
    h1 = (2 * dim_dm1 - r1) - r2
    h2 = dim_dm2 - r2
    return h0, h1, h2


def main() -> None:
    print("=== MATH-10037 Spec Audit: Missing m-primary / finite-length hypothesis ===")
    print("\n[Case 1] dim(R)=4, R = Q[[x,y,z,w]], distinct primes P=(x,y), Q=(x,z)")
    print("  dim(R/P) + dim(R/Q) = 2 + 2 = 4 = dim(R), but P+Q = (x,y,z) is NOT m-primary.")
    print("  Truncated Tor_i^R(R/P, R/Q) lengths modulo m^N (exact Koszul homology):")
    for max_n in (2, 4, 8, 12):
        t0 = t1 = t2 = 0
        for deg in range(max_n):
            h0, h1, h2 = koszul_homology_deg((0, 0), (1, 0), deg)
            t0 += h0
            t1 += h1
            t2 += h2
        print(f"    N={max_n:2d}: len(Tor_0/m^N)={t0:2d}, len(Tor_1/m^N)={t1:2d}, len(Tor_2/m^N)={t2:2d}")
    print("  -> Both Tor_0 and Tor_1 diverge to infinity (chi = inf - inf is UNDEFINED).")
    print("  -> Localizing at minimal prime q=(x,y,z) of P+Q gives dim(R_q)=3, chi^{R_q} = 1 - 1 + 0 = 0 (NOT > 0).")

    print("\n[Case 2] Valid m-primary control: R = Q[[x,y,z,w]], P=(x,y), Q'=(z,w)")
    print("  dim(R/P) + dim(R/Q') = 2 + 2 = 4 = dim(R), and P+Q' = (x,y,z,w) = m.")
    t0 = t1 = t2 = 0
    for deg in range(12):
        h0, h1, h2 = koszul_homology_deg((1, 0), (0, 1), deg)
        t0 += h0
        t1 += h1
        t2 += h2
    print(f"    N=12: len(Tor_0/m^N)={t0}, len(Tor_1/m^N)={t1}, len(Tor_2/m^N)={t2}, chi = {t0 - t1 + t2} > 0")

    print("\n[Case 3] Minimal counterexample in dim(R)=2: R = Q[[x,y]], P = Q = (x)")
    print("  dim(R/P) + dim(R/Q) = 1 + 1 = 2 = dim(R), P+Q = (x) != m.")
    print("  K_*(x) tensor R/(x) = [0 -> Q[[y]] -0-> Q[[y]] -> 0], so len(Tor_0/m^N) = len(Tor_1/m^N) = N -> inf.")
    print("  Localizing at p=(x) gives chi^{R_p}(k(p), k(p)) = 1 - 1 = 0 (NOT > 0).")


if __name__ == "__main__":
    main()
