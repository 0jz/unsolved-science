"""Certify Grimm’s assignment on maximal composite intervals and prove the length-three case

Factor each composite into its set of distinct prime divisors. A valid assignment is a matching covering the interval, and an assignment on a maximal composite interval restricts to every contained interval. To certify a finite range it therefore suffices to check each maximal interval once. The program constructs each matching by alternating paths and independently verifies divisibility and injectivity.

Three consecutive composites always have distinct representatives. Adjacent vertices have disjoint nonempty prime sets. If the three together have only two primes, the endpoints must both be powers of the same prime, which divides their difference 2. The only positive powers of two differing by two are 2 and 4, and 2 is prime. This verifies all Hall inequalities for three vertices. The finite computation through 100,000 illustrates the certificates; Laishram and Shorey report substantially stronger computations.

Run with Python 3.10 or later.
"""

N = 100_000
factors = [[] for _ in range(N+1)]
for p in range(2, N+1):
    if not factors[p]:
        for n in range(p, N+1, p):
            factors[n].append(p)


def assignment(block):
    owner = {}
    def place(n, seen):
        for p in factors[n]:
            if p in seen:
                continue
            seen.add(p)
            if p not in owner or place(owner[p], seen):
                owner[p] = n
                return True
        return False
    for n in sorted(block, key=lambda n: len(factors[n])):
        assert place(n, set())
    assert set(owner.values()) == set(block)
    assert len(owner) == len(block) and all(n % p == 0 for p,n in owner.items())
    return owner


run, count, longest = [], 0, []
for n in range(2, N+2):
    if n <= N and factors[n] != [n]:
        run.append(n)
    elif run:
        matched = assignment(run)
        count += 1
        if len(run) > len(longest):
            longest = list(run)
        run.clear()
print(count, "composite runs;", "longest:", longest[0], longest[-1])
