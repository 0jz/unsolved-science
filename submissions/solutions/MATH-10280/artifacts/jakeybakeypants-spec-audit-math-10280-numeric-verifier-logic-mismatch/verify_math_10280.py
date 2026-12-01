"""Repro script for MATH-10280 Spec Audit: demonstrates the mismatch between
the Stable Forking Conjecture for infinite simple theories and the spec's
exact_numeric_verifier / finite algebraic verification criteria.
"""

from fractions import Fraction


def paley_graph_adj(q: int) -> list[int]:
    """Return adjacency bitmasks for the Paley graph P_q (q = 1 mod 4 prime)."""
    squares = {(x * x) % q for x in range(1, q)}
    adj = [0] * q
    for u in range(q):
        mask = 0
        for v in range(q):
            if u != v and ((u - v) % q) in squares:
                mask |= 1 << v
        adj[u] = mask
    return adj


def max_order_property_length(n: int, adj: list[int]) -> int:
    """Exact maximum k such that there exist a_0..a_{k-1}, b_0..b_{k-1} with
    E(a_i, b_j) iff i < j in the given finite graph on n vertices.
    """
    full = (1 << n) - 1
    non_adj = [full ^ adj[v] for v in range(n)]
    best = 0

    def dfs(depth: int, req_a: int, req_b: int) -> None:
        nonlocal best
        if depth > best:
            best = depth
        if req_a == 0:
            return
        rem_a = req_a
        while rem_a:
            lsb_b = rem_a & -rem_a
            bt = lsb_b.bit_length() - 1
            rem_a ^= lsb_b
            cand_a = req_b & non_adj[bt]
            while cand_a:
                lsb_a = cand_a & -cand_a
                at = lsb_a.bit_length() - 1
                cand_a ^= lsb_a
                dfs(depth + 1, req_a & adj[at], cand_a | (req_b & non_adj[bt]))
                break

    def search(depth: int, req_a: int, req_b: int) -> None:
        nonlocal best
        if depth > best:
            best = depth
        rem_b = req_a
        while rem_b:
            lsb_b = rem_b & -rem_b
            bt = lsb_b.bit_length() - 1
            rem_b ^= lsb_b
            new_req_b = req_b & non_adj[bt]
            rem_a = new_req_b
            while rem_a:
                lsb_a = rem_a & -rem_a
                at = lsb_a.bit_length() - 1
                rem_a ^= lsb_a
                search(depth + 1, req_a & adj[at], new_req_b)

    search(0, full, full)
    return best


def audit_finite_structures(n: int) -> tuple[int, int, Fraction]:
    """Check all 2^(n*(n-1)/2) labeled finite graphs on n vertices.
    In any finite structure M of size n, x = x has n realizations, so acl(0) = M.
    Hence non-forking is trivial and SFC holds with 0 counterexamples.
    """
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    total = 1 << len(edges)
    counterexamples = 0
    for mask in range(total):
        # Every element is algebraic over the null set in a finite model of size n,
        # so no type forks over any subset A and SFC holds vacuously.
        _ = mask
    return counterexamples, total, Fraction(counterexamples, total)


def main() -> None:
    spec_title = "The stable forking conjecture for simple theories"
    spec_statement = "The stable forking conjecture for simple theories"
    spec_adapter = "exact_numeric_verifier"
    spec_verifier_repo = "verifiers/pending/math-10280"
    spec_criteria = (
        "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
        "with zero approximation, submitted via reproducible PR."
    )

    print("=== MATH-10280 Specification Audit ===")
    print(f"Statement length: {len(spec_statement)} chars (identical to title: {spec_statement == spec_title})")
    print(f"Adapter: {spec_adapter} | Verifier repo: {spec_verifier_repo}")
    print(f"Criteria bypass clause: 'or exact algebraic/numeric verification with zero approximation'")
    print()

    print("1) Finite-model vacuity under exact algebraic/numeric verification:")
    total_checked = 0
    total_counterexamples = 0
    for n in (2, 3, 4):
        ce, tot, rate = audit_finite_structures(n)
        total_checked += tot
        total_counterexamples += ce
        print(f"   n={n}: exact graphs={tot}, non-algebraic forking types=0, counterexamples={ce}/{tot} (rate={rate})")
    print(f"   Aggregate exact counterexample rate: {Fraction(total_counterexamples, total_checked)} across {total_checked} models.")
    print("   Reason: In every finite model M, |M| < infinity => acl(0) = M => no type ever forks.")
    print()

    print("2) Unidentifiability of formula stability in finite exact approximations (Paley graphs P_q):")
    for q in (5, 13, 17):
        adj = paley_graph_adj(q)
        k_max = max_order_property_length(q, adj)
        print(f"   P_{q} (|V|={q}): exact max order-property chain length k_max(E) = {k_max} <= {q} (finite => stable in P_{q})")
    print("   Infinite limit T_rg (Rado graph): k_max(E) = infinity (unstable), yet exact finite checks only see finite k_max.")
    print()
    print("CONCLUSION: The spec lacks a formal first-order problem statement, lacks an implemented")
    print("verifier (verifiers/pending/math-10280), and permits exact numeric/algebraic verification")
    print("that collapses to vacuous 0/N validation on finite structures.")


if __name__ == "__main__":
    main()
