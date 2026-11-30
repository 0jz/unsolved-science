"""
Self-contained pure-Python verification suite for ORB-PHYS-69:
Isomorphism classification of 3-generator Sklyanin algebras over fields of
characteristic 3 (Regime I) and over fields without a nontrivial cube root
of unity (Regime II).

Uses ONLY the Python standard library. Exits 0 and prints "ALL CHECKS PASSED"
if every verification succeeds.
"""
from itertools import product


# ============================================================================
# 1. Exact multivariate polynomial arithmetic over F_p
# ============================================================================

def poly_norm(d, p):
    return {k: v % p for k, v in d.items() if v % p != 0}

def poly_zero():
    return {}

def poly_const(nvars, c, p):
    c %= p
    if c == 0:
        return {}
    return {(0,) * nvars: c}

def poly_var(nvars, i):
    e = [0] * nvars
    e[i] = 1
    return {tuple(e): 1}

def poly_add(a, b, p):
    res = dict(a)
    for k, v in b.items():
        nv = (res.get(k, 0) + v) % p
        if nv:
            res[k] = nv
        else:
            res.pop(k, None)
    return res

def poly_sub(a, b, p):
    res = dict(a)
    for k, v in b.items():
        nv = (res.get(k, 0) - v) % p
        if nv:
            res[k] = nv
        else:
            res.pop(k, None)
    return res

def poly_mul(a, b, p):
    res = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            res[k] = (res.get(k, 0) + va * vb) % p
    return {k: v for k, v in res.items() if v != 0}

def poly_scale(c, a, p):
    c %= p
    if c == 0:
        return {}
    return {k: (v * c) % p for k, v in a.items() if (v * c) % p != 0}


# ============================================================================
# 2. Finite field arithmetic: F_9 = F_3[i]/(i^2 + 1), F_121 = F_11[w]/(w^2+w+1)
# ============================================================================

def f9_add(x, y):
    return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)

def f9_sub(x, y):
    return ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3)

def f9_neg(x):
    return ((-x[0]) % 3, (-x[1]) % 3)

def f9_mul(x, y):
    return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)

F9_ELS = [(a, b) for a in range(3) for b in range(3)]
Z9, O9, T9 = (0, 0), (1, 0), (2, 0)
F9_INV = {}
for _x in F9_ELS:
    if _x != Z9:
        for _y in F9_ELS:
            if f9_mul(_x, _y) == O9:
                F9_INV[_x] = _y
                break

def p2_points(els, zero, inv_map, mul_fn):
    pts = []
    seen = set()
    for v in product(els, repeat=3):
        if v == (zero, zero, zero):
            continue
        for c in v:
            if c != zero:
                ic = inv_map[c]
                nv = tuple(mul_fn(x, ic) for x in v)
                if nv not in seen:
                    seen.add(nv)
                    pts.append(nv)
                break
    return pts


def f121_add(x, y):
    return ((x[0] + y[0]) % 11, (x[1] + y[1]) % 11)

def f121_sub(x, y):
    return ((x[0] - y[0]) % 11, (x[1] - y[1]) % 11)

def f121_mul(x, y):
    a, b = x
    c, d = y
    return ((a * c - b * d) % 11, (a * d + b * c - b * d) % 11)

F121_ELS = [(a, b) for a in range(11) for b in range(11)]
Z11, O11, W11, W11_2 = (0, 0), (1, 0), (0, 1), (10, 10)
F121_INV = {}
for _x in F121_ELS:
    if _x != Z11:
        for _y in F121_ELS:
            if f121_mul(_x, _y) == O11:
                F121_INV[_x] = _y
                break


# ============================================================================
# 3. Generic linear algebra (rank / RREF) over finite fields
# ============================================================================

def rref(rows, zero, sub_fn, mul_fn, inv_map):
    if not rows:
        return ()
    mat = [list(r) for r in rows]
    m, n = len(mat), len(mat[0])
    rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, m) if mat[r][col] != zero), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = inv_map[mat[rk][col]]
        mat[rk] = [mul_fn(x, inv) for x in mat[rk]]
        for r in range(m):
            if r != rk and mat[r][col] != zero:
                fac = mat[r][col]
                mat[r] = [sub_fn(mat[r][c], mul_fn(fac, mat[rk][c])) for c in range(n)]
        rk += 1
    return tuple(tuple(mat[r]) for r in range(rk))


def sklyanin_dims(p, q, r, add_fn, sub_fn, mul_fn, zero, one, inv_map):
    """Compute (dim A_2, dim A_3, dim A^!_3, dim A^!_4) for Q_{p,q,r}."""
    # Relations in V x V (basis index 3*i + j):
    # F1: (0,0)=1, (1,2)=p, (2,1)=q
    # F2: (1,1)=1, (2,0)=p, (0,2)=q
    # F3: (2,2)=1, (0,1)=p, (1,0)=q
    F = [
        [r, zero, zero, zero, zero, p, zero, q, zero],
        [zero, zero, q, zero, r, zero, p, zero, zero],
        [zero, p, zero, q, zero, zero, zero, zero, r],
    ]
    # A_2 = V^{x 2} / span(F)
    dim_A2 = 9 - len(rref(F, zero, sub_fn, mul_fn, inv_map))

    # A_3 relations: (F x V) + (V x F) in V^{x 3} (dim 27, index 9*i + 3*j + k)
    R3 = []
    for f in F:
        for t in range(3):
            rowL = [zero] * 27
            rowR = [zero] * 27
            for ij, coeff in enumerate(f):
                if coeff != zero:
                    i, j = divmod(ij, 3)
                    rowL[9 * i + 3 * j + t] = coeff
                    rowR[9 * t + 3 * i + j] = coeff
            R3.append(rowL)
            R3.append(rowR)
    rk_R3 = len(rref(R3, zero, sub_fn, mul_fn, inv_map))
    dim_A3 = 27 - rk_R3

    # A^!_3 = (R^perp x V) cap (V x R^perp) inside V^{x 3}
    # Equally: dual of (V^{x 3} / (R^perp x V + V x R^perp))? Wait:
    # By duality, A^!_3^* = V^{x 3} / ((R x V)^perp?): wait:
    # An element T in V^{x 3} is in A^!_3^* iff? Better: (R^perp x V) cap (V x R^perp)
    # is the orthogonal complement of (R x V) + (V x R) ONLY IF we take T in (R^perp)^perp?
    # Wait: R^perp = {w : <w, F> = 0}, so T in (R^perp x V) cap (V x R^perp) <=>
    # for all t in {0,1,2} and all f in R:
    #   sum_{i,j} T[i,j,t] f[i,j] = 0 AND sum_{j,k} T[t,j,k] f[j,k] = 0!
    # That is literally the right kernel of R3^T, so dim A^!_3 = 27 - rank(R3)!
    #Wait: let's double check! (R x V) + (V x R) has orthogonal complement (R^perp x V) cap (V x R^perp)!
    #Wait: no! Wait: for R^perp in V^{* x 2}: T in (R^perp x V^*) cap (V^* x R^perp) means:
    # sum_{ij} f[i,j] T[i,j,k] = 0? NO! R^perp in V^{* x 2} is the ANNIHILATOR of R, so R^perp = ker(R^T),
    # and in A^! = T(V^*) / (R^perp), A^!_n = (V^*)^{\otimes n} / sum_{a+b=n-2} (V^{* a} x R^perp x V^{* b})!
    # So dim A^!_3 = 27 - dim((R^perp x V^*) + (V^* x R^perp)),
    # and dim((R^perp x V^*) + (V^* x R^perp)) = 27 - dim((R x V) cap (V x R))!
    # Thus dim A^!_3 = dim((R x V) cap (V x R)) = dim(R x V) + dim(V x R) - dim((R x V) + (V x R))!
    # Wait: if R has dim 3, dim(R x V) = 9 and dim(V x R) = 9, so dim A^!_3 = 18 - rk_R3!
    # Let's compute A^!_3 and A^!_4 directly via R^perp!
    # R^perp basis: orthogonal complement of F (rows of F as constraints on 9-vectors)
    # Even simpler: solve F * v = 0 using RREF of F!
    rf = rref(F, zero, sub_fn, mul_fn, inv_map)
    piv_cols = []
    for row in rf:
        piv_cols.append(next(c for c in range(9) if row[c] != zero))
    free_cols = [c for c in range(9) if c not in piv_cols]
    R_perp = []
    for fc in free_cols:
        vec = [zero] * 9
        vec[fc] = one
        for r_idx, pc in enumerate(piv_cols):
            vec[pc] = sub_fn(zero, rf[r_idx][fc])
        R_perp.append(vec)

    # Now A^!_3 = V^3 / (R_perp x V + V x R_perp)
    I3 = []
    for g in R_perp:
        for t in range(3):
            rowL = [zero] * 27
            rowR = [zero] * 27
            for ij, coeff in enumerate(g):
                if coeff != zero:
                    i, j = divmod(ij, 3)
                    rowL[9 * i + 3 * j + t] = coeff
                    rowR[9 * t + 3 * i + j] = coeff
            I3.append(rowL)
            I3.append(rowR)
    dim_A_dual_3 = 27 - len(rref(I3, zero, sub_fn, mul_fn, inv_map))

    # A^!_4 = V^4 / (R_perp x V x V + V x R_perp x V + V x V x R_perp)
    I4 = []
    for g in R_perp:
        for a in range(3):
            for b in range(3):
                r0 = [zero] * 81
                r1 = [zero] * 81
                r2 = [zero] * 81
                for ij, coeff in enumerate(g):
                    if coeff != zero:
                        i, j = divmod(ij, 3)
                        r0[27 * i + 9 * j + 3 * a + b] = coeff
                        r1[27 * a + 9 * i + 3 * j + b] = coeff
                        r2[27 * a + 9 * b + 3 * i + j] = coeff
                I4.extend([r0, r1, r2])
    dim_A_dual_4 = 81 - len(rref(I4, zero, sub_fn, mul_fn, inv_map))
    return dim_A2, dim_A3, dim_A_dual_3, dim_A_dual_4


def count_1dim_reps(p, q, r, pts, add_fn, mul_fn, zero):
    cnt = 0
    found = []
    for x, y, z in pts:
        f1 = add_fn(mul_fn(r, mul_fn(x, x)), add_fn(mul_fn(p, mul_fn(y, z)), mul_fn(q, mul_fn(z, y))))
        f2 = add_fn(mul_fn(r, mul_fn(y, y)), add_fn(mul_fn(p, mul_fn(z, x)), mul_fn(q, mul_fn(x, z))))
        f3 = add_fn(mul_fn(r, mul_fn(z, z)), add_fn(mul_fn(p, mul_fn(x, y)), mul_fn(q, mul_fn(y, x))))
        if f1 == zero and f2 == zero and f3 == zero:
            cnt += 1
            found.append((x, y, z))
    return cnt, found


# ============================================================================
# CHECK 1: Regime (i) char = 3, F_9 strata, Koszulity dims, and 1-dim reps
# ============================================================================
print("[1/6] Checking Regime (i) F_9 degenerate locus, Koszulity dims, and 1-dim reps...")
P2_F9 = p2_points(F9_ELS, Z9, F9_INV, f9_mul)
assert len(P2_F9) == 91
degen_F9 = {
    (Z9, Z9, O9),
    (Z9, O9, Z9),
    (O9, Z9, Z9),
    (O9, O9, O9),
}
nondegen_dims = set()
degen_dims = {}
for p, q, r in P2_F9:
    dims = sklyanin_dims(p, q, r, f9_add, f9_sub, f9_mul, Z9, O9, F9_INV)
    if (p, q, r) in degen_F9:
        degen_dims[(p, q, r)] = dims
        assert dims != (6, 10, 1, 0), f"Degenerate point {(p, q, r)} unexpectedly regular: {dims}"
    else:
        nondegen_dims.add(dims)
assert nondegen_dims == {(6, 10, 1, 0)}, f"Unexpected regular dims over F_9: {nondegen_dims}"

# 1-dim reps across strata in P^2(F_9) (with q_1dim = (r*x^2 + (p+q)*y*z, ...))
# Note: in count_1dim_reps, Q_{p,q,r} has f1 = r*x^2 + p*y*z + q*z*y ->Wait!
# In Lean: sklyaninF1 has F1 = x^2 + p*y*z + q*z*y when (a,b,1), whereas for general (p,q,r)
# our standard notation in SklyaninClassification.lean is sklyaninF1 K a b c = c*x^2 + a*y*z + b*z*y?
# Wait: let's check Lean's convention: Q_{a,b,c} has F1 = c*x^2 + a*y*z + b*z*y or a*y*z + b*z*y + c*x^2!
# In count_1dim_reps above we used f1 = r*x^2 + p*y*z + q*z*y, i.e. (a,b,c) = (p,q,r), which matches Q_{p,q,r}!
c_001, _ = count_1dim_reps(Z9, Z9, O9, P2_F9, f9_add, f9_mul, Z9)
c_100, _ = count_1dim_reps(O9, Z9, Z9, P2_F9, f9_add, f9_mul, Z9)
c_111, _ = count_1dim_reps(O9, O9, O9, P2_F9, f9_add, f9_mul, Z9)
# Wait: (0,0,1): x^2=y^2=z^2=0 -> 0; (1,0,0): yz=zx=xy=0 -> 3 pts {(1,0,0),(0,1,0),(0,0,1)}!
# Wait: for (1,1,0): yz=zx=xy=0 -> 3 pts; for (1,q,0) with q+1 != 0: 3 pts!
c_110, _ = count_1dim_reps(O9, O9, Z9, P2_F9, f9_add, f9_mul, Z9)
c_01m1, _ = count_1dim_reps(Z9, O9, T9, P2_F9, f9_add, f9_mul, Z9)
assert c_001 == 0
assert c_100 == 3
assert c_110 == 3
assert c_01m1 == 1
assert c_111 == 1  # unique 1-dim rep (1:1:1) since char 3 has no nontrivial cube root of 1, but dims=(6,12,3,3)
assert degen_dims[(O9, O9, O9)] == (6, 12, 3, 3)

# Stratum B (p+q+r = 0, r != 0) with pqr != 0: unique 1-dim rep (1:1:1)
for q in F9_ELS:
    if q not in (Z9, O9, T9):
        r = f9_neg(f9_add(O9, q))
        cnt, found = count_1dim_reps(O9, q, r, P2_F9, f9_add, f9_mul, Z9)
        assert cnt == 1 and found == [(O9, O9, O9)], f"Stratum B {(O9, q, r)}: {cnt}, {found}"

# Main Stratum (pqr != 0, p+q+r != 0) in F_9: 0 1-dim reps
main_cnt = 0
for a in F9_ELS:
    for b in F9_ELS:
        if a != Z9 and b != Z9 and f9_add(f9_add(a, b), O9) != Z9:
            main_cnt += 1
            cnt, found = count_1dim_reps(a, b, O9, P2_F9, f9_add, f9_mul, Z9)
            assert cnt == 0, f"Main stratum {(a, b, O9)} had 1-dim reps: {found}"
assert main_cnt == 57
print(f"  Verified 91 P^2(F_9) triples: 87 regular with dims (6,10,1,0), 4 degenerate {sorted(degen_dims.keys())}.")
print(f"  Verified 1-dim rep separation across all strata ({main_cnt} Main Stratum triples over F_9 have 0 1-dim reps).")


# ============================================================================
# CHECK 2: Dual algebra A^!_3 symbolic identities & Hilbert series in F_9
# ============================================================================
print("[2/6] Checking symbolic A^!_3 identities in F_3[p,q] & degree-4 Hilbert series over F_9...")
# Variables in F_3[p, q]: p = var 0, q = var 1
P_VAR = poly_var(2, 0)
Q_VAR = poly_var(2, 1)
C1_2 = poly_const(2, 1, 3)

# In A^! = T(V*) / (R^perp) for Q_{p,q,1}:
# xy = p zz, yx = q zz, yz = p xx, zy = q xx, zx = p yy, xz = q yy.
SUB_DUAL = {
    "xy": ("zz", P_VAR),
    "yx": ("zz", Q_VAR),
    "yz": ("xx", P_VAR),
    "zy": ("xx", Q_VAR),
    "zx": ("yy", P_VAR),
    "xz": ("yy", Q_VAR),
}

def reduce_dual_left(w):
    """Apply SUB_DUAL at index 0 to degree-3 word w, returning (word, coeff_poly)."""
    if w[:2] in SUB_DUAL:
        rep, c = SUB_DUAL[w[:2]]
        return rep + w[2], c
    return w, C1_2

def reduce_dual_right(w):
    """Apply SUB_DUAL at index 1 to degree-3 word w, returning (word, coeff_poly)."""
    if w[1:] in SUB_DUAL:
        rep, c = SUB_DUAL[w[1:]]
        return w[0] + rep, c
    return w, C1_2

# Verify associative equivalences modulo R^perp:
# 1) x(yz) = p xxx and (xy)z = p zzz -> p(xxx - zzz) = 0 in A^!_3
#    (yz)x = p xxx and y(zx) = p yyy -> p(xxx - yyy) = 0 in A^!_3
#    (xz)y = q yyy and x(zy) = q xxx -> q(yyy - xxx) = 0 in A^!_3
#    (yx)z = q zzz and y(xz) = q yyy -> q(zzz - yyy) = 0 in A^!_3
assert reduce_dual_right("xyz") == ("xxx", P_VAR)
assert reduce_dual_left("xyz") == ("zzz", P_VAR)
assert reduce_dual_left("yzx") == ("xxx", P_VAR)
assert reduce_dual_right("yzx") == ("yyy", P_VAR)
assert reduce_dual_left("xzy") == ("yyy", Q_VAR)
assert reduce_dual_right("xzy") == ("xxx", Q_VAR)
assert reduce_dual_left("yxz") == ("zzz", Q_VAR)
assert reduce_dual_right("yxz") == ("yyy", Q_VAR)

# 2) Compute x(xy) -> p*xzz -> p*q*yyz -> p^2*q*yxx -> p^2*q^2*zzx,
#    and also p*(xxy) = (yz)y = y(zy) = q*yxx = q^2*zzx => q^2*(p^3 - 1) zzx = 0!
def chain_dual(w, steps):
    cur_w, cur_c = w, C1_2
    for pos in steps:
        nw, c = reduce_dual_left(cur_w) if pos == 0 else reduce_dual_right(cur_w)
        cur_w, cur_c = nw, poly_mul(cur_c, c, 3)
    return cur_w, cur_c

w1, c1 = chain_dual("xxy", [1, 0, 1, 0])  # x(xy) -> p xzz -> pq yyz -> p^2 q yxx -> p^2 q^2 zzx
w2, c2 = chain_dual("yzy", [1, 0, 0])     # (yz)y = p xxy; y(zy) = q yxx = q^2 zzx
assert w1 == "zzx" and w2 == "zzx"
# c1 * P_VAR - c2 == q^2 * (p^3 - 1) in F_3[p, q]
diff_zzx = poly_sub(poly_mul(c1, P_VAR, 3), c2, 3)
exp_zzx = poly_mul(poly_mul(Q_VAR, Q_VAR, 3), poly_sub(poly_mul(P_VAR, poly_mul(P_VAR, P_VAR, 3), 3), C1_2, 3), 3)
assert diff_zzx == exp_zzx

# Check dim A_4 = 15 for representatives of Stratum A, Stratum B, and Main Stratum over F_9
def dim_A4_f9(p, q, r):
    F = [
        [r, Z9, Z9, Z9, Z9, p, Z9, q, Z9],
        [Z9, Z9, q, Z9, r, Z9, p, Z9, Z9],
        [Z9, p, Z9, q, Z9, Z9, Z9, Z9, r],
    ]
    R4 = []
    for f in F:
        for a in range(3):
            for b in range(3):
                r0, r1, r2 = [Z9] * 81, [Z9] * 81, [Z9] * 81
                for ij, cf in enumerate(f):
                    if cf != Z9:
                        i, j = divmod(ij, 3)
                        r0[27 * i + 9 * j + 3 * a + b] = cf
                        r1[27 * a + 9 * i + 3 * j + b] = cf
                        r2[27 * a + 9 * b + 3 * i + j] = cf
                R4.extend([r0, r1, r2])
    return 81 - len(rref(R4, Z9, f9_sub, f9_mul, F9_INV))

I9 = (0, 1)
for label, triple in [
    ("Stratum A", (O9, I9, Z9)),
    ("Stratum B (0,1,-1)", (Z9, O9, T9)),
    ("Stratum B (1,i,-1-i)", (O9, I9, f9_neg(f9_add(O9, I9)))),
    ("Main Stratum (i,1+i,1)", (I9, f9_add(O9, I9), O9)),
]:
    d2, d3, dd3, dd4 = sklyanin_dims(*triple, f9_add, f9_sub, f9_mul, Z9, O9, F9_INV)
    d4 = dim_A4_f9(*triple)
    assert (d2, d3, d4, dd3, dd4) == (6, 10, 15, 1, 0), f"{label} failed Hilbert dims: {(d2, d3, d4, dd3, dd4)}"
print("  Verified symbolic A^!_3 identities over F_3[p,q] and (dim A_2, A_3, A_4, A^!_3, A^!_4) = (6,10,15,1,0) across F_9 strata.")


# ============================================================================
# CHECK 3: Stratum B (p+q+r=0, r!=0) exact char-3 elimination identity
# ============================================================================
print("[3/6] Checking Stratum B char-3 elimination identity in F_3[D, F, N01, N02, N12, AL]...")
# Variables: 0:D, 1:F, 2:N01, 3:N02, 4:N12, 5:AL
NV6 = 6
D_v, F_v, N01_v, N02_v, N12_v, AL_v = [poly_var(NV6, i) for i in range(NV6)]
C1_6 = poly_const(NV6, 1, 3)
C2_6 = poly_const(NV6, 2, 3)

def p3_add(*args):
    acc = poly_zero()
    for a in args:
        acc = poly_add(acc, a, 3)
    return acc

def p3_mul(*args):
    acc = C1_6
    for a in args:
        acc = poly_mul(acc, a, 3)
    return acc

B0_12 = p3_add(p3_mul(D_v, N12_v), p3_mul(N01_v, F_v), p3_mul(D_v, F_v))
B0_22 = p3_add(p3_mul(C2_6, N02_v, F_v), p3_mul(N12_v, N12_v), p3_mul(C2_6, N12_v, F_v))
c00 = p3_add(B0_12, B0_22)

B1_12 = p3_add(p3_mul(D_v, N12_v), p3_mul(N01_v, F_v))
B1_22 = p3_add(p3_mul(C2_6, N02_v, F_v), p3_mul(N12_v, N12_v))
c10 = p3_add(B1_12, B1_22)

B2_12 = p3_add(p3_mul(D_v, N12_v), p3_mul(N01_v, F_v), p3_mul(C2_6, D_v, F_v))
B2_22 = p3_add(p3_mul(C2_6, N02_v, F_v), p3_mul(N12_v, N12_v), p3_mul(N12_v, F_v), p3_mul(F_v, F_v))
c20 = p3_add(B2_12, B2_22)

D0_12 = p3_add(p3_mul(N01_v, p3_add(N12_v, F_v)), p3_mul(D_v, p3_add(p3_mul(C2_6, N02_v), F_v)))
D1_12 = p3_add(p3_mul(N01_v, p3_add(N12_v, p3_mul(C2_6, F_v))), p3_mul(D_v, C2_6, N02_v))
D2_12 = p3_add(p3_mul(N01_v, N12_v), p3_mul(D_v, C2_6, N02_v))

eq00 = poly_sub(D0_12, p3_mul(AL_v, c00), 3)
eq10 = poly_sub(D1_12, p3_mul(AL_v, c10), 3)
eq20 = poly_sub(D2_12, p3_mul(AL_v, c20), 3)

e_df = poly_sub(p3_add(eq00, eq20), p3_mul(C2_6, eq10), 3)
e_01 = poly_sub(eq00, eq10, 3)
lhs_elim = p3_add(
    p3_mul(F_v, eq10),
    p3_mul(p3_add(N12_v, p3_mul(C2_6, F_v, p3_add(C1_6, AL_v))), e_01),
)
mult_elim = p3_add(
    p3_mul(C2_6, N02_v),
    p3_mul(N12_v, p3_add(C1_6, AL_v)),
    p3_mul(F_v, p3_add(C2_6, p3_mul(AL_v, AL_v))),
)
res_elim = poly_sub(lhs_elim, p3_mul(mult_elim, e_df), 3)
expected_elim = p3_mul(C2_6, F_v, F_v, F_v, AL_v, poly_sub(C1_6, p3_mul(AL_v, AL_v), 3))
assert res_elim == expected_elim
print("  Verified exact elimination identity = 2 * F^3 * AL * (1 - AL^2) in F_3[D,F,N01,N02,N12,AL].")


# ============================================================================
# CHECK 4: Main Stratum char-3 cubic differential polarization identity
# ============================================================================
print("[4/6] Checking Main Stratum char-3 cubic differential identity in F_3[x,y,v0,v1,v2,u0,u1,u2]...")
NV8 = 8
xv, yv, v0v, v1v, v2v, u0v, u1v, u2v = [poly_var(NV8, i) for i in range(NV8)]
C1_8 = poly_const(NV8, 1, 3)
C2_8 = poly_const(NV8, 2, 3)

def point_cubic_poly(a, b, c, t0, t1, t2):
    a3 = poly_mul(a, poly_mul(a, a, 3), 3)
    b3 = poly_mul(b, poly_mul(b, b, 3), 3)
    c3 = poly_mul(c, poly_mul(c, c, 3), 3)
    abc = poly_mul(a, poly_mul(b, c, 3), 3)
    t012 = poly_mul(t0, poly_mul(t1, t2, 3), 3)
    t_cubes = poly_add(
        poly_mul(t0, poly_mul(t0, t0, 3), 3),
        poly_add(
            poly_mul(t1, poly_mul(t1, t1, 3), 3),
            poly_mul(t2, poly_mul(t2, t2, 3), 3),
            3,
        ),
        3,
    )
    sum_c = poly_add(a3, poly_add(b3, c3, 3), 3)
    return poly_sub(poly_mul(sum_c, t012, 3), poly_mul(abc, t_cubes, 3), 3)

p_vp = point_cubic_poly(xv, yv, C1_8, poly_add(v0v, u0v, 3), poly_add(v1v, u1v, 3), poly_add(v2v, u2v, 3))
p_vm = point_cubic_poly(xv, yv, C1_8, poly_sub(v0v, u0v, 3), poly_sub(v1v, u1v, 3), poly_sub(v2v, u2v, 3))
p_u = point_cubic_poly(xv, yv, C1_8, u0v, u1v, u2v)
lhs_cub = poly_sub(poly_sub(p_vp, p_vm, 3), poly_mul(C2_8, p_u, 3), 3)

sum_3 = poly_add(
    poly_mul(xv, poly_mul(xv, xv, 3), 3),
    poly_add(poly_mul(yv, poly_mul(yv, yv, 3), 3), C1_8, 3),
    3,
)
sym_trilin = poly_add(
    poly_mul(poly_mul(v0v, v1v, 3), u2v, 3),
    poly_add(poly_mul(poly_mul(v0v, u1v, 3), v2v, 3), poly_mul(poly_mul(u0v, v1v, 3), v2v, 3), 3),
    3,
)
rhs_cub = poly_mul(poly_mul(C2_8, sum_3, 3), sym_trilin, 3)
assert lhs_cub == rhs_cub
print("  Verified P_{x,y,1}(v+u) - P_{x,y,1}(v-u) - 2 P_{x,y,1}(u) = 2(x^3+y^3+1)(v0 v1 u2 + v0 u1 v2 + u0 v1 v2).")


# ============================================================================
# CHECK 5: Regime (ii) char != 3: F_11 / F_121 Hesse group & Galois descent (K-forms)
# ============================================================================
print("[5/6] Checking Regime (ii) F_121 Hesse group, G_Hess cap PGL_3(F_11), and M_1(F_11) K-forms...")

def norm_mat_121(M):
    flat = [M[i][j] for i in range(3) for j in range(3)]
    for x in flat:
        if x != Z11:
            inv = F121_INV[x]
            return tuple(tuple(f121_mul(M[i][j], inv) for j in range(3)) for i in range(3))
    raise ValueError("Zero matrix")

def matmul_121(A, B):
    return [
        [
            f121_add(
                f121_add(f121_mul(A[i][0], B[0][j]), f121_mul(A[i][1], B[1][j])),
                f121_mul(A[i][2], B[2][j]),
            )
            for j in range(3)
        ]
        for i in range(3)
    ]

g1 = [[Z11, O11, Z11], [Z11, Z11, O11], [O11, Z11, Z11]]
g2 = [[O11, Z11, Z11], [Z11, O11, Z11], [Z11, Z11, W11]]
g3 = [[W11, W11_2, O11], [W11_2, W11, O11], [O11, O11, O11]]
gens = [norm_mat_121(g1), norm_mat_121(g2), norm_mat_121(g3)]
hess121 = set(gens)
queue = list(gens)
while queue:
    cur = queue.pop()
    for g in gens:
        for pr in (matmul_121(cur, g), matmul_121(g, cur)):
            np = norm_mat_121(pr)
            if np not in hess121:
                hess121.add(np)
                queue.append(np)

hess11 = [M for M in hess121 if all(M[i][j][1] == 0 for i in range(3) for j in range(3))]
assert len(hess121) == 216
assert len(hess11) == 6

def apply_M_121(M, rel):
    out = [Z11] * 9
    for a in range(3):
        for b in range(3):
            c0 = rel[3 * a + b]
            if c0 == Z11:
                continue
            for c in range(3):
                mac = M[a][c]
                if mac == Z11:
                    continue
                for d in range(3):
                    mbd = M[b][d]
                    if mbd != Z11:
                        out[3 * c + d] = f121_add(out[3 * c + d], f121_mul(c0, f121_mul(mac, mbd)))
    return out

def rels_ab1_11(a, b):
    aa = (a % 11, 0)
    bb = (b % 11, 0)
    return [
        [O11, Z11, Z11, Z11, Z11, aa, Z11, bb, Z11],
        [Z11, Z11, bb, Z11, O11, Z11, aa, Z11, Z11],
        [Z11, aa, Z11, bb, Z11, Z11, Z11, Z11, O11],
    ]

diag_pts = [(a, a) for a in range(11) if a not in (0, 1, 5)]
diag_map = {rref(rels_ab1_11(*pt), Z11, f121_sub, f121_mul, F121_INV): pt for pt in diag_pts}
seen = set()
orbit_summary = []
for pt in diag_pts:
    if pt in seen:
        continue
    R = rels_ab1_11(*pt)
    Rc = rref(R, Z11, f121_sub, f121_mul, F121_INV)
    orb121 = set()
    stab121 = 0
    for M in hess121:
        MR = rref([apply_M_121(M, rel) for rel in R], Z11, f121_sub, f121_mul, F121_INV)
        if MR == Rc:
            stab121 += 1
        if MR in diag_map:
            orb121.add(diag_map[MR])
    seen.update(orb121)
    stab11 = sum(
        1 for M in hess11 if rref([apply_M_121(M, rel) for rel in R], Z11, f121_sub, f121_mul, F121_INV) == Rc
    )
    assert stab11 == 6, f"Expected F_11 stabilizer size 6 on diagonal M_1 point {pt}, got {stab11}"
    orbit_summary.append((sorted(orb121), stab121, stab11))
    # Verify exact algebraic formula for F_121-orbit: (a,a) ~ (a',a') where a' = (1-a)/(2a+1) or 2a' = -1? Wait:
    # Check 3 points per F_121-orbit (except fixed points where (2a^2+2a-1) = 0 mod 11, i.e. a in {2, 8}, giving 1 point each!)
    if pt[0] in (2, 8):
        assert orb121 == {(2, 2), (8, 8)} and stab121 == 36, f"Expected fixed-locus orbit {{(2,2),(8,8)}} with stab 36, got {orb121}, {stab121}"
    else:
        assert len(orb121) == 2 and stab121 == 18, f"Expected 2-element F_121-orbit on diag(F_11) with stab 18, got {orb121}, {stab121}"
assert len(orbit_summary) == 4

# Also check all 108 non-degenerate M_1(F_11) points have dims (6, 10, 1, 0)
F11_ELS = list(range(11))
F11_INV = {x: pow(x, -1, 11) for x in range(1, 11)}
f11_add = lambda x, y: (x + y) % 11
f11_sub = lambda x, y: (x - y) % 11
f11_mul = lambda x, y: (x * y) % 11
m1_11_cnt = 0
for a in F11_ELS:
    for b in F11_ELS:
        if (a**3 + b**3 + 1) % 11 != 0 and (a == b and (a**3 == 1)) is False:
            pass
        # Smooth Hesse cubic condition over F_11 (NoCubeRoot1): (a,b) != (0,0) and a^3+b^3+1 != 3*a*b and a^3+b^3+1 != 0?
        # Wait: Hesse cubic (a^3+b^3+1)xyz - abc(x^3+y^3+z^3) smooth iff 27 a^3 b^3 != (a^3+b^3+1)^3!
        lhs_sm = (27 * (a**3) * (b**3)) % 11
        rhs_sm = ((a**3 + b**3 + 1) ** 3) % 11
        if (a, b) != (0, 0) and lhs_sm != rhs_sm and (a**3 + b**3 + 1) % 11 != 0:
            m1_11_cnt += 1
            dims = sklyanin_dims(a, b, 1, f11_add, f11_sub, f11_mul, 0, 1, F11_INV)
            assert dims == (6, 10, 1, 0), f"F_11 M_1 point {(a,b,1)} failed dims: {dims}"
assert m1_11_cnt > 0
print(f"  Verified |G_Hess(F_121)| = 216, |G_Hess cap PGL_3(F_11)| = 6, {len(orbit_summary)} diag(F_11) K-form families, and {m1_11_cnt} F_11 M_1 points.")


# ============================================================================
# CHECK 6: Regime (ii) over F_5: M_2 separation Q_{1,1,0} vs Q_{1,1,3}
# ============================================================================
print("[6/6] Checking Regime (ii) over F_5: Q_{1,1,0} vs Q_{1,1,-2} (1-dim reps & Koszul dims)...")
F5_ELS = list(range(5))
F5_INV = {x: pow(x, -1, 5) for x in range(1, 5)}
f5_add = lambda x, y: (x + y) % 5
f5_sub = lambda x, y: (x - y) % 5
f5_mul = lambda x, y: (x * y) % 5
P2_F5 = p2_points(F5_ELS, 0, F5_INV, f5_mul)
assert len(P2_F5) == 31

dims_110 = sklyanin_dims(1, 1, 0, f5_add, f5_sub, f5_mul, 0, 1, F5_INV)
dims_113 = sklyanin_dims(1, 1, 3, f5_add, f5_sub, f5_mul, 0, 1, F5_INV)
c5_110, r5_110 = count_1dim_reps(1, 1, 0, P2_F5, f5_add, f5_mul, 0)
c5_113, r5_113 = count_1dim_reps(1, 1, 3, P2_F5, f5_add, f5_mul, 0)
assert dims_110 == (6, 10, 1, 0)
assert dims_113 == (6, 10, 1, 0)
assert c5_110 != c5_113, f"Expected different 1-dim rep counts in P^2(F_5): {c5_110} vs {c5_113}"
print(f"  Verified over F_5: dims(Q_{{1,1,0}})={dims_110}, dims(Q_{{1,1,3}})={dims_113};")
print(f"  1-dim rep counts in P^2(F_5): |Rep_1(Q_{{1,1,0}})| = {c5_110} vs |Rep_1(Q_{{1,1,3}})| = {c5_113} => non-isomorphic.")

print("\nALL CHECKS PASSED")
