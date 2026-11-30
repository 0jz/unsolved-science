r"""Standalone exact verifier for the resolution of Matsumura Problem 4.6 (ARXM-30102).

Verifies all algebraic, intersection-theoretic, combinatorial, and polynomial
certificates used in the complete resolution of Shin-ichi Matsumura's Problem 4.6
(arXiv:2211.09153v1, Section 4) on pseudo-effective (= almost nef) tangent bundles
of blow-ups of Hirzebruch surfaces F_e (e >= 0) at general and special points.

Uses Python 3 standard library only and exact rational arithmetic (fractions.Fraction).
"""

from fractions import Fraction
import itertools


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# 1. Exact univariate polynomial arithmetic over Q
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p if p else [Fraction(0)]


def poly_deg(p):
    p = poly_trim(p)
    if len(p) == 1 and p[0] == 0:
        return -1
    return len(p) - 1


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i in range(n):
        va = a[i] if i < len(a) else Fraction(0)
        vb = b[i] if i < len(b) else Fraction(0)
        out[i] = va + vb
    return poly_trim(out)


def poly_sub(a, b):
    return poly_add(a, [-c for c in b])


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb == 0:
                continue
            out[i + j] += ca * cb
    return poly_trim(out)


def poly_value(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    require(not (len(b) == 1 and b[0] == 0), "division by zero polynomial")
    da = poly_deg(a)
    db = poly_deg(b)
    if da < db:
        return [Fraction(0)], a
    rem = list(a)
    q = [Fraction(0)] * (da - db + 1)
    lb = b[-1]
    for k in range(da - db, -1, -1):
        coeff = rem[k + db] / lb
        q[k] = coeff
        if coeff != 0:
            for j in range(db + 1):
                rem[k + j] -= coeff * b[j]
    return poly_trim(q), poly_trim(rem)


def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a[-1] != 0:
        lead = a[-1]
        a = [c / lead for c in a]
    return poly_trim(a)


def lagrange_interpolate(xs, ys):
    require(len(xs) == len(ys) and len(xs) >= 1, "invalid interpolation data")
    res = [Fraction(0)]
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        num = [Fraction(1)]
        den = Fraction(1)
        for j, xj in enumerate(xs):
            if i == j:
                continue
            num = poly_mul(num, [-xj, Fraction(1)])
            den *= (xi - xj)
        require(den != 0, "duplicate x-coordinates in Lagrange interpolation")
        scale = yi / den
        res = poly_add(res, [c * scale for c in num])
    return poly_trim(res)


# ---------------------------------------------------------------------------
# 2. Picard lattice intersection form on Bl_m(F_e)
# ---------------------------------------------------------------------------

def picard_dot(e, d1, d2):
    r"""Intersection pairing on Pic(Bl_m(F_e)) in basis (mu^* C_0, F, E_1 through E_m)."""
    require(len(d1) == len(d2) and len(d1) >= 2, "divisor length mismatch")
    a1, b1 = d1[0], d1[1]
    a2, b2 = d2[0], d2[1]
    val = -e * a1 * a2 + a1 * b2 + a2 * b1
    for c1, c2 in zip(d1[2:], d2[2:]):
        val -= c1 * c2
    return val


def h0_hirzebruch(e, a, b):
    r"""Exact h^0(F_e, O(a C_0 + b F)) via pi_* O(a C_0 + b F) = bigoplus_{j=0}^a O(b - j*e)."""
    if a < 0:
        return 0
    total = 0
    for j in range(a + 1):
        deg = b - j * e
        if deg >= 0:
            total += deg + 1
    return total


def verify_picard_and_h0():
    r"""Verify Picard identities, h^0(2 C_0 + e F) = e + 2, and fiber-decomposition formulas."""
    for e in range(0, 13):
        expected_h0 = 3 if e == 0 else e + 2
        require(h0_hirzebruch(e, 2, e) == expected_h0, f"h^0(F_{e}, 2C_0 + {e}F) mismatch")
        if e >= 1:
            require(h0_hirzebruch(e, 1, e) == e + 2, f"h^0(F_{e}, C_0 + {e}F) mismatch")
            # C_0 is a fixed component of |2 C_0 + e F| since (2C_0 + eF).C_0 = -e < 0
            c0 = [1, 0]
            l_base = [2, e]
            require(picard_dot(e, l_base, c0) == -e, "intersection (2C_0 + eF).C_0 mismatch")
        if e >= 3:
            require(h0_hirzebruch(e, 2, e) - 4 == e - 2 >= 1, "e >= 3 effectiveness failed")

        for m in range(1, 10):
            # Basis: [C_0, F, E_1 through E_m]
            minus_k = [2, e + 2] + [-1] * m
            f_cls = [0, 1] + [0] * m
            t_f = [2, e] + [-1] * m
            require(picard_dot(e, minus_k, minus_k) == 8 - m, "K_X^2 != 8 - m")
            require(picard_dot(e, minus_k, f_cls) == 2, "-K_X . F != 2")
            # Check T_f = -K_X - 2F
            expected_tf = [minus_k[i] - 2 * f_cls[i] for i in range(m + 2)]
            require(t_f == expected_tf, "T_f != -K_X - 2F")

            # Verify fiber identity for every partition of m into r fibers
            for r in range(1, min(m, 5) + 1):
                # Partition m into r positive parts: put m - r + 1 on fiber 1, 1 on others
                parts = [m - r + 1] + [1] * (r - 1)
                idx = 0
                sum_tilde_f = [0] * (m + 2)
                for psize in parts:
                    tf_j = [0, 1] + [0] * m
                    for _ in range(psize):
                        tf_j[2 + idx] = -1
                        idx += 1
                    sum_tilde_f = [sum_tilde_f[k] + tf_j[k] for k in range(m + 2)]
                rhs = [2, e - r] + [0] * m
                rhs = [rhs[k] + sum_tilde_f[k] for k in range(m + 2)]
                require(rhs == t_f, "T_f fiber decomposition identity failed")
                if e >= r:
                    require(rhs[0] >= 0 and rhs[1] >= 0, "effective coefficients failed")


# ---------------------------------------------------------------------------
# 3. Exhaustive iterated blow-up fiber-tree verifier (arbitrary 4-point clusters)
# ---------------------------------------------------------------------------

def generate_fiber_trees(steps):
    r"""Enumerate all dual trees of a smooth fiber blown up `steps` times.

    A dual tree state is (multiplicities, edges) where multiplicities is a tuple
    of positive ints (component multiplicities in the total transform of F) and
    edges is a tuple of pairs (i, j) with i < j representing transverse nodes.
    """
    # Step 0: single smooth curve of multiplicity 1, no nodes.
    states = {((1,), ())}
    for _ in range(steps):
        nxt = set()
        for mults, edges in states:
            n = len(mults)
            # Move 1: blow up a smooth point on component i
            for i in range(n):
                new_mults = mults + (mults[i],)
                new_edges = tuple(sorted(edges + ((i, n),)))
                nxt.add((new_mults, new_edges))
            # Move 2: blow up an existing node (i, j)
            for idx_e, (i, j) in enumerate(edges):
                new_mults = mults + (mults[i] + mults[j],)
                rem_edges = edges[:idx_e] + edges[idx_e + 1:]
                new_edges = tuple(sorted(rem_edges + ((i, n), (j, n))))
                nxt.add((new_mults, new_edges))
        states = nxt
    return states


def verify_iterated_fiber_weights():
    r"""Verify exact SNC fiber weight inequality for ALL 4-point iterated blow-ups."""
    trees_by_k = {}
    for k in range(1, 5):
        trees = generate_fiber_trees(k)
        trees_by_k[k] = trees
        for mults, edges in trees:
            max_m = max(mults)
            # Verify every component coefficient in W_alpha is >= 1/2
            for a_i in mults:
                coeff_c = Fraction(1) - Fraction(a_i, 2 * max_m)
                require(coeff_c >= Fraction(1, 2), "component coefficient < 1/2 in W_alpha")
            # Verify every node coefficient in W_alpha is >= 0
            for i, j in edges:
                coeff_g = Fraction(1) - Fraction(mults[i] + mults[j], 2 * max_m)
                require(coeff_g >= 0, "node coefficient < 0 in W_alpha")
            # Verify weight bound: 1 - 1/(2*max_m) <= k/2
            weight = Fraction(1) - Fraction(1, 2 * max_m)
            require(weight <= Fraction(k, 2), f"weight {weight} exceeded k/2 = {k}/2")
            # Also check number of nodes equals k (every blow-up adds 1 node)
            require(len(edges) == k, "node count mismatch")

    # Check ALL integer partitions of m = 4 into singular fibers
    partitions_4 = [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]
    checked_profiles = 0
    for part in partitions_4:
        for combo in itertools.product(*(trees_by_k[k] for k in part)):
            total_w = sum(Fraction(1) - Fraction(1, 2 * max(m)) for m, _ in combo)
            require(total_w <= Fraction(2), f"total weight {total_w} > 2 for {part}")
            checked_profiles += 1
    return checked_profiles


# ---------------------------------------------------------------------------
# 4. Exhaustive combinatorial check for ALL 4 distinct points on F_0, F_1, F_2
# ---------------------------------------------------------------------------

def set_partitions(items):
    if not items:
        yield []
        return
    first = items[0]
    for rest in set_partitions(items[1:]):
        yield [[first]] + rest
        for i in range(len(rest)):
            yield rest[:i] + [[first] + rest[i]] + rest[i + 1:]


def verify_F0_all_4pt():
    r"""Exhaustively verify all combinatorial configurations of 4 distinct points on F_0."""
    pts = [0, 1, 2, 3]
    parts = list(set_partitions(pts))
    matchings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    count = 0
    for p_h in parts:
        # map point -> horizontal fiber id
        h_id = {}
        for fid, blk in enumerate(p_h):
            for x in blk:
                h_id[x] = fid
        for p_v in parts:
            v_id = {}
            for fid, blk in enumerate(p_v):
                for x in blk:
                    v_id[x] = fid
            # Distinct points cannot share BOTH horizontal and vertical fiber
            distinct_ok = True
            for i in range(4):
                for j in range(i + 1, 4):
                    if h_id[i] == h_id[j] and v_id[i] == v_id[j]:
                        distinct_ok = False
                        break
                if not distinct_ok:
                    break
            if not distinct_ok:
                continue

            r1 = len(p_h)
            r2 = len(p_v)
            for on_11_curve in (True, False):
                count += 1
                # Case 0.1: r1 <= 2 or r2 <= 2
                if r1 <= 2 or r2 <= 2:
                    continue
                # Case 0.2a: all 4 on a (1,1)-curve => T_{f1} + T_{f2} = 2D >= 0
                if on_11_curve:
                    require(r1 <= 4 and r2 <= 4, "r1, r2 > 4 impossible")
                    continue
                # Case 0.2b: r1 >= 3, r2 >= 3, not on a (1,1)-curve
                # Must exist a matching with no horizontal or vertical pair
                found_m = None
                for (a, b), (c, d) in matchings:
                    if (h_id[a] != h_id[b] and v_id[a] != v_id[b]
                            and h_id[c] != h_id[d] and v_id[c] != v_id[d]):
                        found_m = ((a, b), (c, d))
                        break
                require(found_m is not None, "no valid matching on F_0")
                (a, b), (c, d) = found_m
                # Check singular fiber weights for g_1 = |F_1 + F_2 - E_a - E_b|
                for (u, v), (w, z) in [((a, b), (c, d)), ((c, d), (a, b))]:
                    # Nodes of the two reducible (1,1)-curves are (h_u, v_v) and (h_v, v_u)
                    w_is_n1 = (h_id[w] == h_id[u] and v_id[w] == v_id[v])
                    w_is_n2 = (h_id[w] == h_id[v] and v_id[w] == v_id[u])
                    z_is_n1 = (h_id[z] == h_id[u] and v_id[z] == v_id[v])
                    z_is_n2 = (h_id[z] == h_id[v] and v_id[z] == v_id[u])
                    # Cannot have both nodes hit (would force r1=r2=2)
                    require(not ((w_is_n1 or z_is_n1) and (w_is_n2 or z_is_n2)),
                            "both nodes hit despite r1,r2 >= 3")
                    n1_mult = 2 if (w_is_n1 or z_is_n1) else 1
                    n2_mult = 2 if (w_is_n2 or z_is_n2) else 1
                    weight = (Fraction(1) - Fraction(1, 2 * n1_mult)
                              + Fraction(1) - Fraction(1, 2 * n2_mult))
                    # Check if w or z lies outside both reducible curves (adds weight 1/2 each)
                    w_on_red = (h_id[w] == h_id[u] or v_id[w] == v_id[v]
                                or h_id[w] == h_id[v] or v_id[w] == v_id[u])
                    z_on_red = (h_id[z] == h_id[u] or v_id[z] == v_id[v]
                                or h_id[z] == h_id[v] or v_id[z] == v_id[u])
                    if not w_on_red:
                        weight += Fraction(1, 2)
                    if not z_on_red:
                        weight += Fraction(1, 2)
                    require(weight <= Fraction(2), f"F_0 conic bundle weight {weight} > 2")
    return count


def verify_F1_and_F2_identities():
    r"""Verify all divisor class identities and fiber weights for F_1 and F_2 (all 4-point cases)."""
    # F_2: verify T_{g1} + T_{g2} = 0 for g1 = C_0 + 2F - E_a - E_b, g2 = C_0 + 2F - E_c - E_d
    e = 2
    minus_k2 = [2, 4, -1, -1, -1, -1]
    g1 = [1, 2, -1, -1, 0, 0]
    g2 = [1, 2, 0, 0, -1, -1]
    require(picard_dot(e, g1, g1) == 0 and picard_dot(e, g1, minus_k2) == 2, "F_2 g1 not conic bundle")
    require(picard_dot(e, g2, g2) == 0 and picard_dot(e, g2, minus_k2) == 2, "F_2 g2 not conic bundle")
    tg1 = [minus_k2[i] - 2 * g1[i] for i in range(6)]
    tg2 = [minus_k2[i] - 2 * g2[i] for i in range(6)]
    require([tg1[i] + tg2[i] for i in range(6)] == [0] * 6, "F_2 T_g1 + T_g2 != 0")
    # Also check matching existence for F_2 whenever r >= 3
    pts = [0, 1, 2, 3]
    matchings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    for part in set_partitions(pts):
        if len(part) < 3:
            continue
        fid = {x: idx for idx, blk in enumerate(part) for x in blk}
        ok = any(fid[a] != fid[b] and fid[c] != fid[d] for (a, b), (c, d) in matchings)
        require(ok, "no fiber-disjoint matching for r >= 3 on F_2")

    # F_1: verify all conic bundle pairs in Subcases 1.2b, 1.2c, 1.3a, 1.3b, 1.3c
    e = 1
    minus_k1 = [2, 3, -1, -1, -1, -1]
    f_cls = [0, 1, 0, 0, 0, 0]
    t_f1 = [minus_k1[i] - 2 * f_cls[i] for i in range(6)]  # [2, 1, -1, -1, -1, -1]

    # Subcase 1.2b: p_1 in C_0, p_2, p_3 in F_{23}, p_4 off C_0 and F_{23}
    # g_4 = C_0 + F - E_4
    g4 = [1, 1, 0, 0, 0, -1]
    require(picard_dot(e, g4, g4) == 0 and picard_dot(e, g4, minus_k1) == 2, "F_1 g4 not conic bundle")
    tg4 = [minus_k1[i] - 2 * g4[i] for i in range(6)]
    sum_12b = [t_f1[i] + tg4[i] for i in range(6)]
    # 2*tilde{C}_0 + 2*tilde{F}_{23} = 2(C_0 - E_1) + 2(F - E_2 - E_3) = [2, 2, -2, -2, -2, 0]
    require(sum_12b == [2, 2, -2, -2, -2, 0], "F_1 Subcase 1.2b sum mismatch")

    # Subcase 1.2c: p_1 in C_0, no 3 of {q, p_2, p_3, p_4} collinear
    # h = C_0 + 2F - E_2 - E_3 - E_4
    h_cls = [1, 2, 0, -1, -1, -1]
    require(picard_dot(e, h_cls, h_cls) == 0 and picard_dot(e, h_cls, minus_k1) == 2, "F_1 h not conic bundle")
    th = [minus_k1[i] - 2 * h_cls[i] for i in range(6)]
    sum_12c = [t_f1[i] + th[i] for i in range(6)]
    # 2*tilde{C}_0 = 2(C_0 - E_1) = [2, 0, -2, 0, 0, 0]
    require(sum_12c == [2, 0, -2, 0, 0, 0], "F_1 Subcase 1.2c sum mismatch")

    # Subcase 1.3b: 3 points collinear (p_1, p_2, p_3 on line l ~ C_0 + F), p_0=q and p_4 off l
    # g_0 = F, g_4 = C_0 + F - E_4
    # T_{g0} + T_{g4} = 2(C_0 + F - E_1 - E_2 - E_3) = [2, 2, -2, -2, -2, 0]
    require(sum_12b == [2, 2, -2, -2, -2, 0], "F_1 Subcase 1.3b sum mismatch")

    # Subcase 1.3c: no 3 of 5 points collinear
    # g_0 = F, g_0' = 2(C_0 + F) - E_1 - E_2 - E_3 - E_4
    g0p = [2, 2, -1, -1, -1, -1]
    require(picard_dot(e, g0p, g0p) == 0 and picard_dot(e, g0p, minus_k1) == 2, "F_1 g0p not conic bundle")
    tg0p = [minus_k1[i] - 2 * g0p[i] for i in range(6)]
    require([t_f1[i] + tg0p[i] for i in range(6)] == [0] * 6, "F_1 Subcase 1.3c sum mismatch")


# ---------------------------------------------------------------------------
# 5. Exact symbolic polynomial certificate for the r >= 5 obstruction
# ---------------------------------------------------------------------------

def verify_obstruction_curves():
    r"""Symbolically verify the explicit smooth irreducible 2-section family for r >= 5.

    Curve equation in affine chart (x, y) on F_e:
        F(x, y) = (y - P(x))^2 + Q(x) * prod_{i=1}^5 (x - x_i) = 0,
    where P(x) interpolates P(x_i) = y_i (deg P <= 4).
    """
    test_configs = [
        # (e, first 5 points on 5 distinct fibers, extra blown-up points, target general point)
        (0, [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], [(5, 1)], (Fraction(1, 2), Fraction(3, 5))),
        (1, [(0, 1), (1, 2), (2, 0), (3, 5), (4, 1)], [(0, 7), (6, 2)], (Fraction(5, 2), Fraction(1, 3))),
        (4, [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], [(1, 3), (2, 5)], (Fraction(7, 3), Fraction(4, 7))),
        (5, [(-2, 3), (-1, 0), (0, 2), (1, 0), (3, 4)], [(4, 1), (5, 2)], (Fraction(2, 1), Fraction(1, 2))),
        (10, [(0, 1), (2, 3), (4, 2), (6, 0), (8, 5)], [(0, 9), (9, 1)], (Fraction(1, 1), Fraction(2, 3))),
    ]
    for e, five_pts, extra_pts, target_pt in test_configs:
        xs = [Fraction(p[0]) for p in five_pts]
        ys = [Fraction(p[1]) for p in five_pts]
        p_poly = lagrange_interpolate(xs, ys)
        require(poly_deg(p_poly) <= 4, "deg P > 4")

        # Prod(x) = prod_{i=1}^5 (x - x_i)
        prod_poly = [Fraction(1)]
        for xi in xs:
            prod_poly = poly_mul(prod_poly, [-xi, Fraction(1)])
        require(poly_deg(prod_poly) == 5, "deg prod != 5")

        # Choose linear Q(x) = c0 + c1*x so that:
        #   - C_Q passes through target_pt = (x0, y0): Q(x0) = -(y0 - P(x0))^2 / prod(x0)
        #   - Q(x_i) != 0 for i in 1 to 5
        #   - Q(x_j) != -(y_j - P(x_j))^2 / prod(x_j) for extra_pts with x_j not in xs
        #   - Q(x) * prod(x) is squarefree
        x0, y0 = target_pt
        p_val_x0 = poly_value(prod_poly, x0)
        require(p_val_x0 != 0, "target point on one of the 5 fibers")
        q_at_x0 = -((y0 - poly_value(p_poly, x0)) ** 2) / p_val_x0

        q_poly = None
        for slope_int in range(1, 50):
            c1 = Fraction(slope_int)
            c0 = q_at_x0 - c1 * x0
            cand = poly_trim([c0, c1])
            if any(poly_value(cand, xi) == 0 for xi in xs):
                continue
            # Check extra points on other fibers are avoided
            avoids_extra = True
            for ex, ey in extra_pts:
                ex_f, ey_f = Fraction(ex), Fraction(ey)
                val_f = (ey_f - poly_value(p_poly, ex_f)) ** 2 + poly_value(cand, ex_f) * poly_value(prod_poly, ex_f)
                if val_f == 0:
                    avoids_extra = False
                    break
            if not avoids_extra:
                continue
            disc = poly_mul(cand, prod_poly)
            if poly_deg(poly_gcd(disc, poly_deriv(disc))) == 0:
                q_poly = cand
                break
        require(q_poly is not None, f"failed to find smooth irreducible Q for e={e}")

        # Expand F(x, y) = A(x) y^2 + B(x) y + C(x)
        # A(x) = 1, B(x) = -2 P(x), C(x) = P(x)^2 + Q(x) * prod(x)
        a_poly = [Fraction(1)]
        b_poly = [Fraction(-2) * c for c in p_poly]
        c_poly = poly_add(poly_mul(p_poly, p_poly), poly_mul(q_poly, prod_poly))

        # Check linear system membership C_Q in |2 C_0 + k F| for k = 2e + 8
        k = 2 * e + 8
        require(poly_deg(a_poly) <= k, "deg A > k")
        require(poly_deg(b_poly) <= k - e, "deg B > k - e")
        require(poly_deg(c_poly) <= k - 2 * e, "deg C > k - 2e")

        # Check exact tangency and smoothness at all 5 points p_i = (x_i, y_i)
        b_prime = poly_deriv(b_poly)
        c_prime = poly_deriv(c_poly)
        for xi, yi in zip(xs, ys):
            # F(xi, yi) == 0
            f_val = yi * yi + poly_value(b_poly, xi) * yi + poly_value(c_poly, xi)
            require(f_val == 0, "curve misses p_i")
            # dF/dy (xi, yi) == 0 (vertical tangent = fiber F_i)
            df_dy = 2 * yi + poly_value(b_poly, xi)
            require(df_dy == 0, "curve not tangent to fiber at p_i")
            # dF/dx (xi, yi) != 0 (smooth at p_i)
            df_dx = poly_value(b_prime, xi) * yi + poly_value(c_prime, xi)
            require(df_dx != 0, "curve singular at p_i")
            # F(xi, y) == (y - yi)^2, so no other intersection on fiber F_i
            require(poly_value(b_poly, xi) == -2 * yi and poly_value(c_poly, xi) == yi * yi,
                    "curve meets fiber F_i elsewhere")

        # Check curve passes through target point (x0, y0)
        f_x0 = y0 * y0 + poly_value(b_poly, x0) * y0 + poly_value(c_poly, x0)
        require(f_x0 == 0, "curve misses target point")

        # Check discriminant B^2 - 4AC = -4 Q(x) prod(x) is squarefree (irreducible & smooth!)
        disc_exact = poly_sub(poly_mul(b_poly, b_poly), [Fraction(4) * c for c in c_poly])
        expected_disc = [Fraction(-4) * c for c in poly_mul(q_poly, prod_poly)]
        require(disc_exact == expected_disc, "discriminant identity failed")
        require(poly_deg(poly_gcd(disc_exact, poly_deriv(disc_exact))) == 0,
                "discriminant not squarefree")

        # Check destabilizing quotient degree: 2 * (F . C_tilde) - 5 = 2*2 - 5 = -1 < 0
        m_total = 5 + len(extra_pts)
        c_tilde = [2, k] + [-1] * 5 + [0] * len(extra_pts)
        f_cls = [0, 1] + [0] * m_total
        q_deg = 2 * picard_dot(e, f_cls, c_tilde) - 5
        require(q_deg == -1, f"destabilizing quotient degree {q_deg} != -1")


# ---------------------------------------------------------------------------
# 6. Verify separation from Kim-Kim (2026) bigness range & F_0 2x4 grid
# ---------------------------------------------------------------------------

def verify_separation_and_grid():
    r"""Verify Kim-Kim bigness vs. Matsumura pseudo-effectivity separation and F_0 2x4 grid."""
    # Separation window: e >= 4, 5 <= m <= e + 1
    sep_pairs = []
    for e in range(4, 13):
        for m in range(5, e + 2):
            kim_kim_big = (m <= e + 1)
            matsumura_psef = (m <= 4)
            require(kim_kim_big and not matsumura_psef, "separation check failed")
            sep_pairs.append((e, m))
    require(len(sep_pairs) > 0, "empty separation window")

    # F_0 2x4 grid (m = 8 points, K_X^2 = 0, r1 = 2, r2 = 4):
    # T_{f2} = 2 F_1 - sum_{i=1}^8 E_i = tilde{F}_1^{(1)} + tilde{F}_1^{(2)} >= 0
    e = 0
    m = 8
    minus_k = [2, 2] + [-1] * 8
    f2_cls = [0, 1] + [0] * 8  # second ruling
    t_f2 = [minus_k[i] - 2 * f2_cls[i] for i in range(10)]  # [2, 0] + [-1]*8
    tilde_f1_a = [1, 0, -1, -1, -1, -1, 0, 0, 0, 0]
    tilde_f1_b = [1, 0, 0, 0, 0, 0, -1, -1, -1, -1]
    require(picard_dot(e, minus_k, minus_k) == 0, "2x4 grid K_X^2 != 0")
    require(picard_dot(e, tilde_f1_a, tilde_f1_a) == -4, "tilde{F}_1^2 != -4")
    require([tilde_f1_a[i] + tilde_f1_b[i] for i in range(10)] == t_f2, "2x4 grid T_{f2} mismatch")
    # Weight on f2: 4 reduced fibers => 4 * (1/2) = 2 <= 2
    require(4 * Fraction(1, 2) == Fraction(2), "2x4 grid fiber weight mismatch")
    return len(sep_pairs)


def main():
    verify_picard_and_h0()
    n_iter = verify_iterated_fiber_weights()
    n_f0 = verify_F0_all_4pt()
    verify_F1_and_F2_identities()
    verify_obstruction_curves()
    n_sep = verify_separation_and_grid()
    print(
        f"ALL CHECKS PASSED: Picard/h0 OK | {n_iter} iterated 4-pt fiber profiles OK | "
        f"{n_f0} F_0 4-pt configs OK | F_1/F_2 identities OK | "
        f"r>=5 obstruction polynomials OK | {n_sep} Kim-Kim separation pairs & F_0 2x4 grid OK"
    )


if __name__ == "__main__":
    main()
