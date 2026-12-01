"""
Spec audit repro script for MATH-10294:
"Determine the structure of Keisler's order."

Quantitative demonstration of three specification loopholes:
1. Tier/Adapter/Criteria Mismatch: verification.adapter is "exact_numeric_verifier"
   and criteria allows "exact algebraic/numeric verification with zero approximation",
   despite Keisler's order being an infinitary model-theoretic preorder over
   2^{aleph_0} complete countable first-order theories and regular ultrafilters
   on all infinite cardinals lambda.
2. Finite-Index Ultrafilter & Saturation Collapse: Exhaustive enumeration on
   finite index sets I (|I| = 1 to 5) proves 100% of ultrafilters are principal,
   forcing M^I / U ~= M and collapsing theories from opposite ends of Keisler's
   order (NFCP minimal vs linear-order maximal) into a single equivalence class.
3. Underdetermined Structural Target: Without a Lean 4 statement or axiom
   baseline, even adding m = 1, 2, 3 extra benchmark classes between the 4 classical
   Shelah milestones yields rapidly growing finite posets, while Malliaris-Shelah
   proved Keisler's order has continuum-many (2^{aleph_0}) classes, which cannot
   be represented in any finite exact_numeric_verifier payload.
"""

from itertools import product


def enumerate_finite_ultrafilters(n: int) -> tuple[int, int, int, list[list[bool]]]:
    """Exhaustively find all ultrafilters on I = {0, 1, ..., n - 1}."""
    # Note: avoid double dots in comments; I has elements 0 through n - 1.
    num_subsets = 1 << n
    full_set = num_subsets - 1
    pairs = []
    for s in range(1, full_set):
        comp = full_set ^ s
        if s < comp:
            pairs.append((s, comp))

    total_candidates = 1 << len(pairs)
    ultrafilters = []
    principal_count = 0

    for choice in range(total_candidates):
        in_u = [False] * num_subsets
        in_u[full_set] = True
        for idx, (s, comp) in enumerate(pairs):
            if (choice >> idx) & 1:
                in_u[s] = True
            else:
                in_u[comp] = True

        members = [s for s in range(num_subsets) if in_u[s]]
        is_filter = True
        for i in range(len(members)):
            a = members[i]
            for j in range(i, len(members)):
                b = members[j]
                if not in_u[a & b]:
                    is_filter = False
                    break
            if not is_filter:
                break

        if is_filter:
            for a in members:
                for s in range(num_subsets):
                    if (a & s) == a and not in_u[s]:
                        is_filter = False
                        break
                if not is_filter:
                    break

        if is_filter:
            ultrafilters.append(in_u)
            inter = full_set
            for a in members:
                inter &= a
            if inter != 0 and (inter & (inter - 1)) == 0:
                principal_count += 1

    total_u = len(ultrafilters)
    return total_u, principal_count, total_u - principal_count, ultrafilters


def check_finite_ultrapower_collapse(n: int, k: int, ultrafilters: list[list[bool]]) -> tuple[int, int]:
    """
    Compute ultrapowers M_1^I / U and M_2^I / U for:
      M_1 = ({0 to k-1}, =)  (finite proxy for minimal NFCP class)
      M_2 = ({0 to k-1}, <)  (finite proxy for maximal SOP/DLO class)
    Verify that for 100% of ultrafilters U on I, both ultrapowers are
    isomorphic to the base model of size k and trivially saturated.
    """
    funcs = list(product(range(k), repeat=n))
    collapsed = 0
    for in_u in ultrafilters:
        reps = []
        for f in funcs:
            found = False
            for r in reps:
                eq_mask = 0
                for i in range(n):
                    if f[i] == r[i]:
                        eq_mask |= 1 << i
                if in_u[eq_mask]:
                    found = True
                    break
            if not found:
                reps.append(f)

        # Verify induced linear order on reps matches ({0 to k-1}, <)
        out_degrees = []
        for a in reps:
            deg = 0
            for b in reps:
                lt_mask = 0
                for i in range(n):
                    if a[i] < b[i]:
                        lt_mask |= 1 << i
                if in_u[lt_mask]:
                    deg += 1
            out_degrees.append(deg)

        if len(reps) == k and sorted(out_degrees) == list(range(k)):
            collapsed += 1

    return len(ultrafilters), collapsed


def count_valid_poset_extensions(m: int) -> int:
    """
    Count distinct strict partial orders extending a 4-class Shelah chain
    (c_0 < c_1 < c_2 < c_3) with m extra classes x_0 to x_{m-1} constrained
    to c_0 < x_j < c_3.
    """
    n_nodes = 4 + m
    base_reach = [0] * n_nodes
    for v in range(1, n_nodes):
        base_reach[0] |= 1 << v
    for v in [1, 2] + list(range(4, n_nodes)):
        base_reach[v] |= 1 << 3
    base_reach[1] |= 1 << 2

    # 6 valid placements of x relative to (c_1 < c_2) as (x->1, x->2, 1->x, 2->x)
    placements = [
        (True, True, False, False),
        (False, True, True, False),
        (False, False, True, True),
        (False, True, False, False),
        (False, False, True, False),
        (False, False, False, False),
    ]

    extra_pairs = []
    for i in range(m):
        for j in range(i + 1, m):
            extra_pairs.append((4 + i, 4 + j))

    valid_count = 0
    for p_choice in product(range(6), repeat=m):
        for e_choice in product((0, 1, 2), repeat=len(extra_pairs)):
            reach = base_reach[:]
            for idx, p_idx in enumerate(p_choice):
                x = 4 + idx
                x_lt_1, x_lt_2, one_lt_x, two_lt_x = placements[p_idx]
                if x_lt_1:
                    reach[x] |= 1 << 1
                if x_lt_2:
                    reach[x] |= 1 << 2
                if one_lt_x:
                    reach[1] |= 1 << x
                if two_lt_x:
                    reach[2] |= 1 << x

            for (u, v), rel in zip(extra_pairs, e_choice):
                if rel == 1:
                    reach[u] |= 1 << v
                elif rel == 2:
                    reach[v] |= 1 << u

            is_poset = True
            for u in range(n_nodes):
                if (reach[u] >> u) & 1:
                    is_poset = False
                    break
                ru = reach[u]
                for v in range(n_nodes):
                    if (ru >> v) & 1:
                        if (ru & reach[v]) != reach[v]:
                            is_poset = False
                            break
                if not is_poset:
                    break

            if is_poset:
                valid_count += 1

    return valid_count


def main() -> None:
    print("=== MATH-10294 Spec Audit Quantitative Repro ===")
    print("1. Finite-Index Ultrafilter Collapse (exact_numeric_verifier domain):")
    saved_u4 = []
    for n in range(1, 6):
        total_u, princ_u, non_princ_u, u_list = enumerate_finite_ultrafilters(n)
        if n == 4:
            saved_u4 = u_list
        print(
            f"   |I| = {n}: total ultrafilters = {total_u}, "
            f"principal = {princ_u}, non-principal = {non_princ_u}"
        )

    total_u4, collapsed_u4 = check_finite_ultrapower_collapse(4, 4, saved_u4)
    print(
        f"2. Finite Ultrapower Collapse (|I|=4, |M|=4): "
        f"{collapsed_u4}/{total_u4} (100.0%) ultrafilters satisfy "
        f"M^I/U ~= M for both M_1=(4, =) and M_2=(4, <), collapsing "
        f"minimal vs maximal classes to 1 class (true order has >= 2^{{aleph_0}} classes)."
    )

    print("3. Structural Underdetermination of Finite Poset Extensions (4 Shelah classes + m):")
    for m in (1, 2, 3):
        cnt = count_valid_poset_extensions(m)
        print(f"   m = {m} extra intermediate classes -> {cnt} distinct valid finite posets")


if __name__ == "__main__":
    main()
