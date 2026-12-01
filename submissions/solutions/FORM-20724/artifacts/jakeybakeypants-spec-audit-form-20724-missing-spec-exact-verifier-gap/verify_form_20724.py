import math


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def invert(p):
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def generate_group(gens, n):
    ident = tuple(range(n))
    seen = {ident}
    queue = [ident]
    idx = 0
    while idx < len(queue):
        cur = queue[idx]
        idx += 1
        for g in gens:
            nxt = compose(cur, g)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return queue


def is_soluble_via_derived_series(elements, n):
    ident = tuple(range(n))
    cur = list(elements)
    for _ in range(10):
        if len(cur) == 1 and cur[0] == ident:
            return True
        invs = {g: invert(g) for g in cur}
        comm_gens = set()
        for a in cur:
            ia = invs[a]
            for b in cur:
                c = compose(compose(ia, invs[b]), compose(a, b))
                comm_gens.add(c)
        nxt = generate_group(list(comm_gens), n)
        if len(nxt) == len(cur):
            return False
        cur = nxt
    return False


def is_simple_via_conjugacy_classes(elements):
    remaining = set(elements)
    classes = []
    invs = {g: invert(g) for g in elements}
    while remaining:
        rep = next(iter(remaining))
        cclass = set()
        for g in elements:
            conj = compose(compose(g, rep), invs[g])
            cclass.add(conj)
        classes.append(len(cclass))
        remaining -= cclass
    classes.sort()
    order = len(elements)
    non_id = classes[1:]
    m = len(non_id)
    for mask in range(1, (1 << m) - 1):
        size = 1
        for bit in range(m):
            if (mask >> bit) & 1:
                size += non_id[bit]
        if order % size == 0:
            return False, classes
    return True, classes


def prime_factors(n):
    factors = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.add(d)
            n //= d
        d += 1
    if n > 1:
        factors.add(n)
    return sorted(factors)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def is_sigma_soluble(comp_prime_supports, partition_fn):
    for support in comp_prime_supports:
        blocks = {partition_fn(p) for p in support}
        if len(blocks) > 1:
            return False
    return True


def main():
    groups_spec = [
        ("S_3", 3, [(1, 2, 0), (1, 0, 2)]),
        ("A_4", 4, [(1, 2, 0, 3), (0, 2, 3, 1)]),
        ("S_4", 4, [(1, 2, 3, 0), (1, 0, 2, 3)]),
        ("A_5", 5, [(1, 2, 0, 3, 4), (1, 2, 3, 4, 0)]),
        ("PSL(2,7)", 8, [(1, 2, 3, 4, 5, 6, 0, 7), (7, 6, 3, 2, 5, 4, 1, 0)]),
    ]

    group_data = []
    for name, n, gens in groups_spec:
        elems = generate_group(gens, n)
        order = len(elems)
        pfs = prime_factors(order)
        soluble = is_soluble_via_derived_series(elems, n)
        if soluble:
            comp_supports = [{p} for p in pfs]
            kind = "soluble"
        else:
            simple, cclasses = is_simple_via_conjugacy_classes(elems)
            if not simple:
                raise RuntimeError(f"Unexpected non-simple group {name}")
            comp_supports = [set(pfs)]
            kind = f"simple non-abelian (classes={cclasses})"
        group_data.append((name, order, pfs, kind, comp_supports))

    print("=== FORM-20724 Spec Audit Quantitative Proof ===")
    print("1. Exact finite-group structure verification:")
    for name, order, pfs, kind, comp_supports in group_data:
        print(f"   {name:10s} | order={order:3d} | primes={pfs} | {kind}")

    partitions = {
        "sigma_trivial {P}": lambda p: 0,
        "sigma_discrete {{p}}": lambda p: p,
        "sigma_{2,3,5}": lambda p: 0 if p in (2, 3, 5) else p,
        "sigma_{2,3,7}": lambda p: 0 if p in (2, 3, 7) else p,
    }

    print("\n2. Partition-ambiguity divergence (sigma unspecified in catalog):")
    for pname, pfn in partitions.items():
        results = [
            is_sigma_soluble(comp_supports, pfn)
            for _, _, _, _, comp_supports in group_data
        ]
        rate = 100.0 * sum(results) / len(results)
        statuses = ", ".join(
            f"{group_data[i][0]}={results[i]}" for i in range(len(group_data))
        )
        print(f"   {pname:22s} -> {sum(results)}/{len(results)} ({rate:5.1f}%) | {statuses}")

    print("\n3. Bounded-order collapse of exact_numeric_verifier vs universal (tier1_formal):")
    for cutoff in (59, 167, 1000):
        p = cutoff + 1
        while not is_prime(p):
            p += 1
        psl_order = p * (p * p - 1) // 2
        assert psl_order % 2 == 0 and psl_order % p == 0
        # Under sigma^(cutoff) = {{q <= cutoff}, {q} for q > cutoff}:
        # Every group of order <= cutoff has all prime factors <= cutoff (100% sigma-soluble).
        # Yet simple group PSL(2, p) has prime factors 2 <= cutoff and p > cutoff.
        sigma_cutoff = lambda q, c=cutoff: 0 if q <= c else q
        all_le_cutoff_pass = all(
            is_sigma_soluble(comp_supports, sigma_cutoff)
            for _, order, _, _, comp_supports in group_data
            if order <= cutoff
        )
        psl_passes = is_sigma_soluble([{2, p}], sigma_cutoff)
        print(
            f"   Order bound N={cutoff:4d}: all tested groups |G|<=N pass={all_le_cutoff_pass} "
            f"(100.0%), but simple PSL(2,{p}) (order={psl_order}, primes 2 & {p}) "
            f"passes={psl_passes}"
        )


if __name__ == "__main__":
    main()
