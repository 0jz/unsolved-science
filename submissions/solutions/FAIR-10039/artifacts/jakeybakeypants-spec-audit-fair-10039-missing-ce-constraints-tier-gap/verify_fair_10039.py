from fractions import Fraction


def normalize_constraint(coeffs, rhs, strict):
    max_abs = max((abs(c) for c in coeffs), default=Fraction(0))
    if max_abs == 0:
        return coeffs, rhs, strict
    return tuple(c / max_abs for c in coeffs), rhs / max_abs, strict


def is_feasible_fme(constraints, num_vars):
    cur = list(constraints)
    for k in range(num_vars - 1, -1, -1):
        best = {}
        for coeffs, rhs, strict in cur:
            if all(c == 0 for c in coeffs):
                ok = (Fraction(0) < rhs) if strict else (Fraction(0) <= rhs)
                if not ok:
                    return False
                continue
            nc, nr, ns = normalize_constraint(coeffs, rhs, strict)
            if nc not in best or (nr, not ns) < (best[nc][0], not best[nc][1]):
                best[nc] = (nr, ns)
        cur = [(nc, nr, ns) for nc, (nr, ns) in best.items()]

        pos = []
        neg = []
        zero = []
        for coeffs, rhs, strict in cur:
            ck = coeffs[k]
            rest = coeffs[:k]
            if ck > 0:
                pos.append((tuple(c / ck for c in rest), rhs / ck, strict))
            elif ck < 0:
                neg.append((tuple(c / (-ck) for c in rest), rhs / (-ck), strict))
            else:
                zero.append((rest, rhs, strict))

        nxt = list(zero)
        for rc, rr, rs in pos:
            for lc, lr, ls in neg:
                nxt.append((tuple(rc[i] + lc[i] for i in range(k)), rr + lr, rs or ls))
        cur = nxt

    for _, rhs, strict in cur:
        ok = (Fraction(0) < rhs) if strict else (Fraction(0) <= rhs)
        if not ok:
            return False
    return True


def find_ce_allocation(v1_map, v2_map, b1, b2):
    for mask in range(8):
        x1_mask = 7 ^ mask
        x2_mask = mask
        constraints = []
        for j in range(3):
            vec = [Fraction(0), Fraction(0), Fraction(0)]
            vec[j] = Fraction(-1)
            constraints.append((tuple(vec), Fraction(0), False))

        c1 = tuple(Fraction(1) if (x1_mask >> j) & 1 else Fraction(0) for j in range(3))
        c2 = tuple(Fraction(1) if (x2_mask >> j) & 1 else Fraction(0) for j in range(3))
        constraints.append((c1, b1, False))
        constraints.append((c2, b2, False))

        for s in range(8):
            cs = tuple(Fraction(-1) if (s >> j) & 1 else Fraction(0) for j in range(3))
            if v1_map[s] > v1_map[x1_mask]:
                constraints.append((cs, -b1, True))
            if v2_map[s] > v2_map[x2_mask]:
                constraints.append((cs, -b2, True))

        if is_feasible_fme(constraints, 3):
            return True, mask
    return False, None


def additive_valuation(weights):
    return {s: sum(weights[j] for j in range(3) if (s >> j) & 1) for s in range(8)}


def satiated_singleton_valuation():
    v = {}
    for s in range(8):
        cnt = bin(s).count("1")
        v[s] = Fraction(1) if cnt == 1 else Fraction(0)
    return v


def main():
    v_add = additive_valuation((Fraction(1), Fraction(1), Fraction(1)))
    v_sat = satiated_singleton_valuation()

    ok_eq, _ = find_ce_allocation(v_add, v_add, Fraction(1), Fraction(1))
    ok_uneq, mask_uneq = find_ce_allocation(v_add, v_add, Fraction(3, 2), Fraction(1))

    grid = [Fraction(k, 2) for k in range(1, 6)]
    diag_total = 0
    diag_fail = 0
    offdiag_total = 0
    offdiag_pass = 0
    sat_total = 0
    sat_fail = 0

    for b1 in grid:
        for b2 in grid:
            sat_total += 1
            ok_sat, _ = find_ce_allocation(v_sat, v_sat, b1, b2)
            if not ok_sat:
                sat_fail += 1

            ok_g, _ = find_ce_allocation(v_add, v_add, b1, b2)
            if b1 == b2:
                diag_total += 1
                if not ok_g:
                    diag_fail += 1
            else:
                offdiag_total += 1
                if ok_g:
                    offdiag_pass += 1

    print("FAIR-10039 Spec Audit Repro (Exact Fourier-Motzkin over Q^3)")
    print(f"1. Equal-income CEEI (m=3, n=2, v=(1,1,1), b=(1,1)): feasible={ok_eq}")
    print(f"2. Unequal-income CE (m=3, n=2, v=(1,1,1), b=(3/2,1)): feasible={ok_uneq}, mask={mask_uneq}")
    print(f"3. 5x5 income grid (b1=b2 diagonal failures): {diag_fail}/{diag_total} failed")
    print(f"4. 5x5 income grid (b1!=b2 off-diagonal passes): {offdiag_pass}/{offdiag_total} passed")
    print(f"5. Non-monotone satiation (v({{j}})=1, v(|S|>=2)=0): {sat_fail}/{sat_total} grid points failed CE")

    assert ok_eq is False
    assert ok_uneq is True
    assert diag_fail == diag_total == 5
    assert offdiag_pass == offdiag_total == 20
    assert sat_fail == sat_total == 25
    print("ALL SPEC AUDIT ASSERTIONS PASSED")


if __name__ == "__main__":
    main()
