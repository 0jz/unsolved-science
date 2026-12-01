import itertools
import time


def check_zn(n, max_deg):
    polys = list(itertools.product(range(n), repeat=max_deg + 1))
    zero_prods = 0
    arm_fail = 0
    for f in polys:
        for g in polys:
            is_zero = True
            for k in range(2 * max_deg + 1):
                s = 0
                i_start = max(0, k - max_deg)
                i_end = min(max_deg, k)
                for i in range(i_start, i_end + 1):
                    s += f[i] * g[k - i]
                if s % n != 0:
                    is_zero = False
                    break
            if is_zero:
                zero_prods += 1
                ok = True
                for a in f:
                    for b in g:
                        if (a * b) % n != 0:
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    arm_fail += 1
    return len(polys) ** 2, zero_prods, arm_fail


def build_table_t2():
    table = [[0] * 8 for _ in range(8)]
    for x in range(8):
        a1, b1, c1 = x & 1, (x >> 1) & 1, (x >> 2) & 1
        for y in range(8):
            a2, b2, c2 = y & 1, (y >> 1) & 1, (y >> 2) & 1
            a3 = a1 & a2
            b3 = (a1 & b2) ^ (b1 & c2)
            c3 = c1 & c2
            table[x][y] = a3 | (b3 << 1) | (c3 << 2)
    return table


def build_table_m2():
    table = [[0] * 16 for _ in range(16)]
    for x in range(16):
        a1, b1, c1, d1 = x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        for y in range(16):
            a2, b2, c2, d2 = y & 1, (y >> 1) & 1, (y >> 2) & 1, (y >> 3) & 1
            a3 = (a1 & a2) ^ (b1 & c2)
            b3 = (a1 & b2) ^ (b1 & d2)
            c3 = (c1 & a2) ^ (d1 & c2)
            d3 = (c1 & b2) ^ (d1 & d2)
            table[x][y] = a3 | (b3 << 1) | (c3 << 2) | (d3 << 3)
    return table


def build_table_f2uv():
    table = [[0] * 16 for _ in range(16)]
    for x in range(16):
        a0, a1, a2, a3 = x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        for y in range(16):
            b0, b1, b2, b3 = y & 1, (y >> 1) & 1, (y >> 2) & 1, (y >> 3) & 1
            r0 = a0 & b0
            r1 = (a0 & b1) ^ (a1 & b0)
            r2 = (a0 & b2) ^ (a2 & b0)
            r3 = (a0 & b3) ^ (a3 & b0) ^ (a1 & b2) ^ (a2 & b1)
            table[x][y] = r0 | (r1 << 1) | (r2 << 2) | (r3 << 3)
    return table


def build_table_an(n):
    upper_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    size = 1 << (1 + len(upper_pairs))

    def decode(idx):
        mat = [[0] * n for _ in range(n)]
        diag = idx & 1
        for i in range(n):
            mat[i][i] = diag
        for bit, (i, j) in enumerate(upper_pairs, start=1):
            mat[i][j] = (idx >> bit) & 1
        return mat

    def encode(mat):
        idx = mat[0][0] & 1
        for bit, (i, j) in enumerate(upper_pairs, start=1):
            if mat[i][j] & 1:
                idx |= (1 << bit)
        return idx

    mats = [decode(idx) for idx in range(size)]
    table = [[0] * size for _ in range(size)]
    for x in range(size):
        mx = mats[x]
        for y in range(size):
            my = mats[y]
            mz = [[0] * n for _ in range(n)]
            for i in range(n):
                for k in range(i, n):
                    if mx[i][k]:
                        for j in range(k, n):
                            mz[i][j] ^= my[k][j]
            table[x][y] = encode(mz)
    return table


def check_ring_deg1(table):
    size = len(table)
    is_nilp = [False] * size
    for x in range(size):
        p = x
        for _ in range(size):
            if p == 0:
                is_nilp[x] = True
                break
            p = table[p][x]

    zero_prods = 0
    arm_fail = 0
    weak_fail = 0
    witness = None
    for a0 in range(size):
        for a1 in range(size):
            for b0 in range(size):
                c0 = table[a0][b0]
                if c0 != 0:
                    continue
                for b1 in range(size):
                    c1 = table[a0][b1] ^ table[a1][b0]
                    if c1 != 0:
                        continue
                    c2 = table[a1][b1]
                    if c2 != 0:
                        continue
                    zero_prods += 1
                    p01 = table[a0][b1]
                    p10 = table[a1][b0]
                    p11 = table[a1][b1]
                    if c0 or p01 or p10 or p11:
                        arm_fail += 1
                        if witness is None:
                            witness = (a0, a1, b0, b1, p01, p10)
                    if not (is_nilp[c0] and is_nilp[p01] and is_nilp[p10] and is_nilp[p11]):
                        weak_fail += 1
    return size ** 4, zero_prods, arm_fail, weak_fail


def verify_a4_counterexample():
    def unit_4(r, c):
        m = [[0] * 4 for _ in range(4)]
        m[r][c] = 1
        return m

    def mul_4(A, B):
        C = [[0] * 4 for _ in range(4)]
        for i in range(4):
            for k in range(4):
                if A[i][k]:
                    for j in range(4):
                        C[i][j] ^= B[k][j]
        return C

    def add_4(A, B):
        return [[A[i][j] ^ B[i][j] for j in range(4)] for i in range(4)]

    a0 = unit_4(0, 1)  # E_12
    a1 = unit_4(0, 2)  # E_13
    b0 = unit_4(2, 3)  # E_34
    b1 = unit_4(1, 3)  # E_24
    c0 = mul_4(a0, b0)
    c1 = add_4(mul_4(a0, b1), mul_4(a1, b0))
    c2 = mul_4(a1, b1)
    zero_mat = [[0] * 4 for _ in range(4)]
    prod_is_zero = (c0 == zero_mat and c1 == zero_mat and c2 == zero_mat)
    a0b1_nonzero = (mul_4(a0, b1) != zero_mat)
    return prod_is_zero, a0b1_nonzero


def main():
    t0 = time.perf_counter()
    print("=== FORM-20743 Spec Audit: Exact-Verifier False-Positive Proof ===")

    print("\n[1] Finite cyclic rings Z/nZ (all pass 100% under exact_numeric_verifier):")
    for n in (2, 3, 4, 5, 6, 7, 8):
        pairs, zp, af = check_zn(n, 1)
        max_d2_info = ""
        if n <= 5:
            p2, zp2, af2 = check_zn(n, 2)
            max_d2_info = f" | deg<=2: {p2} pairs, {zp2} zero-prods, {af2} failures"
        print(f"  Z/{n}Z | deg<=1: {pairs} pairs, {zp} zero-prods, {af} failures{max_d2_info}")

    print("\n[2] Noncommutative & nilpotent finite rings of order <= 16 (deg<=1 exhaustive):")
    for label, tbl in [
        ("T_2(F_2) [order 8]", build_table_t2()),
        ("M_2(F_2) [order 16]", build_table_m2()),
        ("F_2[u,v]/(u^2,v^2) [order 16]", build_table_f2uv()),
    ]:
        pairs, zp, af, wf = check_ring_deg1(tbl)
        print(f"  {label}: {pairs} pairs, {zp} zero-prods, Armendariz_fail={af}, WeakArmendariz_fail={wf}")

    print("\n[3] Kim-Lee equal-diagonal upper triangular rings A_n(F_2) dimension threshold:")
    for n in (1, 2, 3):
        tbl = build_table_an(n)
        pairs, zp, af, wf = check_ring_deg1(tbl)
        print(f"  A_{n}(F_2) [order {len(tbl)}]: {pairs} pairs, {zp} zero-prods, Armendariz_fail={af}")

    prod_zero, witness_nonzero = verify_a4_counterexample()
    print(f"  A_4(F_2) [order 128] exact witness (E_12 + E_13 x)(E_34 + E_24 x): f*g==0 is {prod_zero}, a0*b1==E_14!=0 is {witness_nonzero}")

    dt = time.perf_counter() - t0
    print(f"\nElapsed: {dt:.3f}s (100% exact integer arithmetic, zero approximation)")


if __name__ == "__main__":
    main()
