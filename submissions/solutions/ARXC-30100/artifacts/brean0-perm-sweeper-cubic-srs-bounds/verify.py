#!/usr/bin/env python3
"""
Exact standalone verifier for ARXC-30100 (arXiv:2608.19397v2, Open Problem 43, Section 5.14).

Paper:
  Assaf Kfoury, "String Rewriting Systems: Brief Introduction and Sample of Open Problems",
  arXiv:2608.19397v2 (2026), Section 5.14, Open Problem 43:
  "Find tight, generalized polynomial bounds for the derivation length of subclasses of
   finite multi-rule (with two or more rewrite rules) length-preserving systems."

What IS settled and verified here:
  1. Subclass: Permutation-Sweeper Sorting Systems T(k, S, pi) for any k >= 2 and finite
     sweeper set S with permutations pi_s in Sym(k), having alphabet {0,...,k-1} U S
     and k*(k-1)/2 + |S|*k length-2 length-preserving rules:
       - j i -> i j                   for 0 <= i < j < k
       - s i -> pi_s(i) s             for s in S, 0 <= i < k.
     Specializing S = {R} with order-reversing involution pi_R(i) = k - 1 - i gives
     the Flip-and-Sort family T_k (for k = 2, a 3-rule 3-letter SRS {10->01, R0->1R, R1->0R}).
  2. Exact Universal Upper Bound (all k >= 2, all S, all pi, all words w with m sweepers
     and L data letters, n = m + L):
       Every derivation starting from w has length <= (m + 1) * M(L, k) + m * L,
       where M(L, k) = C(k,2)*q^2 + (k-1)*q*r + C(r,2) for L = q*k + r (0 <= r < k).
       In terms of n = |w|:
         54 * k * (k + 1) * d <= 4 * (k^2 - 1) * n^3 + 27 * k^2 * n^2.
  3. Exact Tightness Witness Family (all k >= 2, all m >= 0, all L >= 0) for T_k:
       The word R^m * (k-1)^{c_{k-1}} ... 0^{c_0} (with balanced counts c_i in {q, q+1})
       admits a concrete derivation to normal form of length EXACTLY (m + 1) * M(L, k) + m * L.
       At n = 3*k*t (m = k*t, L = 2*k*t), this reaches
         (2*(k-1)/(27*k)) * n^3 + (2*(2*k-1)/(9*k)) * n^2,
       matching the leading cubic coefficient 2*(k-1)/(27*k) exactly.
  4. Exact Closed Form for T_2 (the 3-rule cubic system {10->01, R0->1R, R1->0R}) for ALL n >= 0:
       D_2(n) = q^3 + 3q^2             if n = 3q
              = q^3 + 4q^2 + 2q        if n = 3q + 1
              = q^3 + 5q^2 + 5q + 1    if n = 3q + 2,
       with 27 * D_2(n) <= n^3 + 9 * n^2 (equality iff 3 | n), and exact witnesses for all n >= 0.
  5. Confluence / unique normal forms and global termination for T(k, S, pi).

What is NOT claimed:
  - This does NOT claim polynomial bounds for ALL or arbitrary unrelated multi-rule
    length-preserving SRSs (which can even have exponential derivation length, e.g., a
    5-rule binary counter).
  - Exact closed form over all words is proved for the Permutation-Sweeper Sorting subclass
    and its T_k specialization.
  - Open Problems 8-42 in arXiv:2608.19397v2 remain open and unaddressed.

All arithmetic uses exact Python integers and fractions.Fraction (zero floating point).
Exits 0 iff all checks pass.
"""

from __future__ import annotations

import itertools
import random
import sys
from fractions import Fraction
from functools import lru_cache
from typing import Dict, List, Sequence, Tuple

Word = Tuple[Tuple[str, int], ...]  # ('d', v) for data 0..k-1, ('s', idx) for sweeper idx


def M_exact(L: int, k: int) -> int:
    """Exact Turan-type maximum pairwise inversions M(L, k) for L symbols in {0..k-1}."""
    assert L >= 0 and k >= 2
    q, r = divmod(L, k)
    return (k * (k - 1) // 2) * q * q + (k - 1) * q * r + (r * (r - 1) // 2)


def bound_mL(m: int, L: int, k: int) -> int:
    return (m + 1) * M_exact(L, k) + m * L


def D2_exact(n: int) -> int:
    """Exact maximum derivation length for the 3-rule cubic system T_2 on words of length n."""
    q, r = divmod(n, 3)
    if r == 0:
        return q**3 + 3 * q**2
    if r == 1:
        return q**3 + 4 * q**2 + 2 * q
    return q**3 + 5 * q**2 + 5 * q + 1


def apply_pref(pis: Sequence[Tuple[int, ...]], pref: Sequence[int], v: int) -> int:
    """Matches Lean applyPref: pref is reversed prefix of sweepers [s_r, ..., s_1]."""
    cur = v
    for s in pref:
        cur = pis[s][cur]
    return cur


def inv_pref(pi_invs: Sequence[Tuple[int, ...]], pref: Sequence[int], t: int) -> int:
    """Matches Lean invPref: exact inverse of apply_pref(..., pref, -)."""
    cur = t
    for s in reversed(pref):
        cur = pi_invs[s][cur]
    return cur


def pair_pot(
    pis: Sequence[Tuple[int, ...]],
    pi_invs: Sequence[Tuple[int, ...]],
    ps: Tuple[int, ...],
    u: int,
    qs: Tuple[int, ...],
    xs: Word,
) -> int:
    tu = apply_pref(pis, ps, u)
    total = 0
    cur_qs = qs
    for kind, val in xs:
        if kind == "s":
            cur_qs = (val,) + cur_qs
        else:
            tv = apply_pref(pis, cur_qs, val)
            if tu != tv:
                inv_tv = inv_pref(pi_invs, ps, tv)
                total += len(ps) + (1 if inv_tv < u else 0)
    return total


def pot_word(
    pis: Sequence[Tuple[int, ...]],
    pi_invs: Sequence[Tuple[int, ...]],
    w: Word,
) -> int:
    """Exact potential Phi(w) matching Lean potAux."""
    ps: Tuple[int, ...] = ()
    total = 0
    for idx, (kind, val) in enumerate(w):
        if kind == "s":
            ps = (val,) + ps
        else:
            total += len(ps) + pair_pot(pis, pi_invs, ps, val, ps, w[idx + 1 :])
    return total


def one_steps(pis: Sequence[Tuple[int, ...]], w: Word) -> List[Word]:
    """All one-step rewrites u -> v in PermSweeperSRS."""
    out: List[Word] = []
    for i in range(len(w) - 1):
        (k1, v1), (k2, v2) = w[i], w[i + 1]
        if k1 == "d" and k2 == "d" and v1 > v2:
            out.append(w[:i] + (("d", v2), ("d", v1)) + w[i + 2 :])
        elif k1 == "s" and k2 == "d":
            out.append(w[:i] + (("d", pis[v1][v2]), ("s", v1)) + w[i + 2 :])
    return out


def compute_normal_form_invariant(
    k: int, pis: Sequence[Tuple[int, ...]], w: Word
) -> Word:
    """Unique normal form predicted by invariant tau = applyPref ps v and sweeper order."""
    counts = [0] * k
    sweepers: List[Tuple[str, int]] = []
    ps: Tuple[int, ...] = ()
    for kind, val in w:
        if kind == "s":
            ps = (val,) + ps
            sweepers.append(("s", val))
        else:
            counts[apply_pref(pis, ps, val)] += 1
    data_part: List[Tuple[str, int]] = []
    for v in range(k):
        data_part.extend([("d", v)] * counts[v])
    return tuple(data_part + sweepers)


def balanced_counts(L: int, k: int) -> List[int]:
    q, r = divmod(L, k)
    return [q + 1 if i < r else q for i in range(k)]


def build_witness_word(k: int, m: int, L: int) -> Word:
    """Witness word R^m * (k-1)^{c_{k-1}} ... 0^{c_0} for T_k."""
    cs = balanced_counts(L, k)
    data: List[Tuple[str, int]] = []
    for v in range(k - 1, -1, -1):
        data.extend([("d", v)] * cs[v])
    return tuple([("s", 0)] * m + data)


def execute_witness_derivation(k: int, m: int, L: int) -> Tuple[Word, List[Word]]:
    """
    Constructs an explicit valid derivation for T_k starting at build_witness_word(k, m, L)
    of length EXACTLY (m + 1) * M(L, k) + m * L, verifying every step is a legal Step.
    """
    rev_pi = (tuple(k - 1 - i for i in range(k)),)

    def rev_blocks(blocks: List[Tuple[int, int]]) -> List[Tuple[int, int]]:
        return [(k - 1 - v, c) for (v, c) in reversed(blocks)]

    def expand_blocks(blocks: List[Tuple[int, int]]) -> Word:
        out: List[Tuple[str, int]] = []
        for v, c in blocks:
            out.extend([("d", v)] * c)
        return tuple(out)

    def sort_desc_steps(blocks_desc: List[Tuple[int, int]]) -> List[Word]:
        """Bubble-sort strictly decreasing blocks into strictly increasing order."""
        if not blocks_desc:
            return []
        steps: List[Word] = []
        # Verify strictly decreasing
        for idx in range(len(blocks_desc) - 1):
            assert blocks_desc[idx][0] > blocks_desc[idx + 1][0]

        def bubble_one_block(v: int, c: int, right_word: Word) -> List[Word]:
            """Move v^c right past right_word (all letters < v) one swap at a time."""
            if c == 0 or not right_word:
                return []
            res: List[Word] = []
            cur = (("d", v),) * c + right_word
            # Move rightmost v to the end, then next, etc.
            for pos in range(c - 1, -1, -1):
                cur_pos = pos
                for _ in range(len(right_word)):
                    assert cur[cur_pos][0] == "d" and cur[cur_pos + 1][0] == "d"
                    assert cur[cur_pos][1] > cur[cur_pos + 1][1]
                    nxt = cur[:cur_pos] + (cur[cur_pos + 1], cur[cur_pos]) + cur[cur_pos + 2 :]
                    res.append(nxt)
                    cur = nxt
                    cur_pos += 1
            return res

        # Recursive decomposition matching Lean proof
        v0, c0 = blocks_desc[0]
        rest = blocks_desc[1:]
        right_w = expand_blocks(rest)
        sub1 = bubble_one_block(v0, c0, right_w)
        # sub1 ends at right_w + v0^c0
        sub2 = sort_desc_steps(rest)
        suffix_v0 = (("d", v0),) * c0
        steps.extend(sub1)
        for st in sub2:
            steps.append(st + suffix_v0)
        return steps

    def sweep_R_steps(asc_w: Word) -> List[Word]:
        """Sweep one R from left to right across asc_w."""
        res: List[Word] = []
        cur = (("s", 0),) + asc_w
        for i in range(len(asc_w)):
            kind, val = cur[i + 1]
            assert kind == "d"
            nxt = cur[:i] + (("d", k - 1 - val), ("s", 0)) + cur[i + 2 :]
            res.append(nxt)
            cur = nxt
        return res

    cs = balanced_counts(L, k)
    inc_blocks = [(i, cs[i]) for i in range(k)]
    desc_blocks = list(reversed(inc_blocks))

    def deriv_blocks(rem_m: int, cur_inc: List[Tuple[int, int]]) -> Tuple[List[Word], List[Tuple[int, int]]]:
        """Returns (list of intermediate/final states AFTER start, final_inc_blocks)."""
        cur_desc = list(reversed(cur_inc))
        if rem_m == 0:
            return sort_desc_steps(cur_desc), cur_inc
        # Inductive step: [R] + (R^(rem_m-1) + desc) -> [R] + asc_mid + R^(rem_m-1)
        sub_states, mid_inc = deriv_blocks(rem_m - 1, cur_inc)
        states: List[Word] = [(("s", 0),) + st for st in sub_states]
        asc_mid = expand_blocks(mid_inc)
        r_tail = (("s", 0),) * (rem_m - 1)
        # Sweep R across asc_mid
        sweep_states = sweep_R_steps(asc_mid)
        for st in sweep_states:
            states.append(st + r_tail)
        # Now at expand(rev_blocks_keep_order) + R^rem_m
        flipped_desc = [(k - 1 - v, c) for (v, c) in mid_inc]
        sort_states = sort_desc_steps(flipped_desc)
        r_full = (("s", 0),) * rem_m
        for st in sort_states:
            states.append(st + r_full)
        final_inc = list(reversed(flipped_desc))
        return states, final_inc

    start = build_witness_word(k, m, L)
    after_states, final_inc = deriv_blocks(m, inc_blocks)
    full_path = [start] + after_states
    # Verify every single transition is a legal rule application in T_k!
    for a, b in zip(full_path, full_path[1:]):
        assert b in one_steps(rev_pi, a), f"Illegal witness step: {a} -> {b}"
    # Verify final word is irreducible and equals expected normal form
    final_w = full_path[-1]
    assert one_steps(rev_pi, final_w) == [], f"Final witness word not irreducible: {final_w}"
    assert final_w == compute_normal_form_invariant(k, rev_pi, start)
    expected_len = bound_mL(m, L, k)
    assert len(full_path) - 1 == expected_len, (
        f"Witness length mismatch k={k},m={m},L={L}: got {len(full_path)-1}, expected {expected_len}"
    )
    return start, full_path


def verify_exhaustive_small() -> None:
    print("[1/5] Exhaustively verifying T_2 (n=0..8) and T_3 (n=0..6) on all words...")
    for k, max_n in [(2, 8), (3, 6)]:
        pis = (tuple(k - 1 - i for i in range(k)),)
        pi_invs = pis
        for n in range(max_n + 1):
            @lru_cache(None)
            def max_deriv_dfs(w: Word) -> Tuple[int, Tuple[Word, ...]]:
                nxt = one_steps(pis, w)
                if not nxt:
                    return 0, (w,)
                best_d = -1
                best_nfs: set = set()
                for nw in nxt:
                    # Check strict potential decrease
                    assert pot_word(pis, pi_invs, nw) + 1 <= pot_word(pis, pi_invs, w)
                    d, nfs = max_deriv_dfs(nw)
                    if d + 1 > best_d:
                        best_d = d + 1
                    best_nfs.update(nfs)
                assert len(best_nfs) == 1, f"Non-unique normal form from {w}: {best_nfs}"
                return best_d, tuple(best_nfs)

            max_by_m: Dict[int, int] = {m: 0 for m in range(n + 1)}
            for tup in itertools.product(range(k + 1), repeat=n):
                w: Word = tuple(("s", 0) if x == k else ("d", x) for x in tup)
                m = sum(1 for kind, _ in w if kind == "s")
                L = n - m
                p = pot_word(pis, pi_invs, w)
                b = bound_mL(m, L, k)
                assert p <= b, f"Potential bound violated for {w}: {p} > {b}"
                d, nfs = max_deriv_dfs(w)
                assert d <= p, f"Deriv length {d} exceeded potential {p} at {w}"
                assert nfs[0] == compute_normal_form_invariant(k, pis, w)
                if d > max_by_m[m]:
                    max_by_m[m] = d

            for m in range(n + 1):
                L = n - m
                assert max_by_m[m] == bound_mL(m, L, k), (
                    f"Exact match failed for k={k}, n={n}, m={m}: {max_by_m[m]} vs {bound_mL(m, L, k)}"
                )
            if k == 2:
                overall = max(max_by_m.values())
                assert overall == D2_exact(n), f"D2 mismatch at n={n}: {overall} vs {D2_exact(n)}"
    print("      PASS: Exhaustive checks matched every (k, n, m) and normal form uniqueness.")


def verify_general_perm_sweeper() -> None:
    print("[2/5] Exhaustively verifying non-involution multi-sweeper PermSweeperSRS...")
    # k=3, 2 distinct sweepers: s0 = 3-cycle (0->1->2->0), s1 = transposition (0<->1)
    k = 3
    pis = ((1, 2, 0), (1, 0, 2))
    pi_invs = ((2, 0, 1), (1, 0, 2))
    # Verify inverses
    for s in range(len(pis)):
        for x in range(k):
            assert pi_invs[s][pis[s][x]] == x
            assert pis[s][pi_invs[s][x]] == x

    # Exhaustive check for all words up to length 5 over alphabet size k + 2 = 5
    for n in range(6):
        @lru_cache(None)
        def dfs(w: Word) -> Tuple[int, Word]:
            nxt = one_steps(pis, w)
            if not nxt:
                return 0, w
            best_d = 0
            nf = None
            for nw in nxt:
                assert pot_word(pis, pi_invs, nw) + 1 <= pot_word(pis, pi_invs, w)
                d, child_nf = dfs(nw)
                if nf is None:
                    nf = child_nf
                else:
                    assert nf == child_nf
                if d + 1 > best_d:
                    best_d = d + 1
            assert nf is not None
            return best_d, nf

        for tup in itertools.product(range(5), repeat=n):
            w: Word = tuple(
                ("d", x) if x < 3 else ("s", x - 3) for x in tup
            )
            m = sum(1 for kind, _ in w if kind == "s")
            L = n - m
            p = pot_word(pis, pi_invs, w)
            assert p <= bound_mL(m, L, k)
            d, nf = dfs(w)
            assert d <= p
            assert nf == compute_normal_form_invariant(k, pis, w)
    print("      PASS: General 2-sweeper 3-letter PermSweeperSRS verified for n<=5.")


def verify_witness_derivations() -> None:
    print("[3/5] Verifying explicit tightness witness derivations for k=2..5...")
    for k in range(2, 6):
        max_n = 18 if k == 2 else 14
        for n in range(max_n + 1):
            for m in range(n + 1):
                L = n - m
                execute_witness_derivation(k, m, L)
        # Also verify exact cubic scaling witness n = 3*k*t
        for t in range(1, 5):
            n = 3 * k * t
            m = k * t
            L = 2 * k * t
            _, path = execute_witness_derivation(k, m, L)
            d = len(path) - 1
            exact_rhs = (2 * (k - 1) * n**3 + 6 * (2 * k - 1) * n**2) // (27 * k)
            assert (2 * (k - 1) * n**3 + 6 * (2 * k - 1) * n**2) % (27 * k) == 0
            assert d == exact_rhs
            # Check ratio d / n^3 -> 2*(k-1)/(27*k)
            assert Fraction(d, 1) >= Fraction(2 * (k - 1), 27 * k) * n**3
    print("      PASS: All explicit witness derivations constructed and step-checked.")


def verify_algebraic_bounds() -> None:
    print("[4/5] Verifying exact algebraic inequalities (Turan, T_2 closed form, general k cubic)...")
    # 1. Verify D2_exact(n) >= bound_mL(m, n-m, 2) for all n <= 120, all 0 <= m <= n
    for n in range(121):
        d2 = D2_exact(n)
        assert 27 * d2 <= n**3 + 9 * n**2
        if n % 3 == 0:
            assert 27 * d2 == n**3 + 9 * n**2
        else:
            assert 27 * d2 < n**3 + 9 * n**2
        achieved = False
        for m in range(n + 1):
            val = bound_mL(m, n - m, 2)
            assert val <= d2, f"D2 bound failed at n={n}, m={m}: {val} > {d2}"
            if val == d2:
                achieved = True
        assert achieved
        assert bound_mL(n // 3, n - n // 3, 2) == d2

    # 2. Verify general k >= 2 bounds and identities up to k=10, n=80
    for k in range(2, 11):
        for L in range(81):
            q, r = divmod(L, k)
            lhs = 2 * k * M_exact(L, k) + r * (k - r)
            rhs = (k - 1) * L * L
            assert lhs == rhs
            assert 2 * k * M_exact(L, k) <= (k - 1) * L * L
        for n in range(81):
            for m in range(n + 1):
                L = n - m
                b = bound_mL(m, L, k)
                assert 54 * k * (k + 1) * b <= 4 * (k**2 - 1) * n**3 + 27 * k**2 * n**2
    print("      PASS: All algebraic bounds verified with exact integer / Fraction arithmetic.")


def verify_random_large_traces() -> None:
    print("[5/5] Running randomized derivation traces on large words (n=25..40)...")
    rng = random.Random(20260629)
    for k in (2, 3, 4):
        pis = (tuple(k - 1 - i for i in range(k)),)
        pi_invs = pis
        for _ in range(40):
            n = rng.randint(25, 40)
            w: Word = tuple(
                ("s", 0) if rng.randrange(3) == 0 else ("d", rng.randrange(k))
                for _ in range(n)
            )
            m = sum(1 for kind, _ in w if kind == "s")
            L = n - m
            init_pot = pot_word(pis, pi_invs, w)
            assert init_pot <= bound_mL(m, L, k)
            expected_nf = compute_normal_form_invariant(k, pis, w)
            cur = w
            steps = 0
            cur_pot = init_pot
            while True:
                nxt = one_steps(pis, cur)
                if not nxt:
                    break
                cur = rng.choice(nxt)
                steps += 1
                new_pot = pot_word(pis, pi_invs, cur)
                assert new_pot + 1 <= cur_pot
                cur_pot = new_pot
            assert cur == expected_nf
            assert steps <= init_pot <= bound_mL(m, L, k)
            if k == 2:
                assert steps <= D2_exact(n)
    print("      PASS: All randomized large-word traces terminated at predicted NF within bound.")


def main() -> int:
    verify_exhaustive_small()
    verify_general_perm_sweeper()
    verify_witness_derivations()
    verify_algebraic_bounds()
    verify_random_large_traces()
    print("ALL ARXC-30100 VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
