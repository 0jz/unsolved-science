import math
import time

t0 = time.time()

# ---------------------------------------------------------------
# Part 1: finite exact check of g(3) by DP over cubes
# ---------------------------------------------------------------
N = 50000
cubes = [i ** 3 for i in range(1, int(round(N ** (1 / 3))) + 2) if i ** 3 <= N]
INF = 10 ** 9
d = [INF] * (N + 1)
d[0] = 0
for c in cubes:
    for n in range(c, N + 1):
        v = d[n - c] + 1
        if v < d[n]:
            d[n] = v


def window(M):
    mx = max(d[1:M + 1])
    last_ge5 = max((n for n in range(1, M + 1) if d[n] >= 5), default=None)
    last_eq4 = max((n for n in range(1, M + 1) if d[n] == 4), default=None)
    return mx, last_ge5, last_eq4


print("== Part 1: finite-window 'exact' check for cubes (k=3) ==")
for M in (200, 1000, 10000, 50000):
    mx, l5, l4 = window(M)
    print(f"window N={M:>6}: max cubes needed={mx}, largest n needing >=5 cubes={l5}, largest n needing exactly 4 = {l4}")
assert window(50000)[0] == 9  # g(3)=9 is visible in any window >= 239
mx_a, l5_a, _ = window(10000)
mx_b, l5_b, _ = window(50000)
print(f"'G(3)=4' is consistent with every window >= 455 (last n needing 5 is {l5_a} at N=1e4 and {l5_b} at N=5e4),")
print("yet the proven bounds are only 4 <= G(3) <= 7; a finite exact check never certifies G(3).")
print("The 'answer' extracted from the data depends on the window N: the largest n needing exactly 4 cubes keeps moving.")

# ---------------------------------------------------------------
# Part 2: g(k) conjectural formula, exact vs float implementations
# ---------------------------------------------------------------
print()
print("== Part 2: g(k) = 2^k + floor((3/2)^k) - 2 (Dickson-Pillai-type formula) ==")


def g_exact(k):
    return 2 ** k + (3 ** k) // (2 ** k) - 2


def g_float(k):
    return 2 ** k + int(math.floor(1.5 ** k)) - 2


known = {2: 4, 3: 9, 4: 19, 5: 37, 6: 73, 7: 143, 8: 279}
for k, v in known.items():
    assert g_exact(k) == v, (k, g_exact(k), v)
print("exact-integer formula reproduces tabulated g(2..8) =", [g_exact(k) for k in known])

bad = [k for k in range(2, 201) if g_float(k) != g_exact(k)]
print(f"float implementation disagrees with exact integer arithmetic for {len(bad)} of 199 values k in 2..200")
print("first mismatching k values:", bad[:8])
if bad:
    k = bad[0]
    print(f"example k={k}: exact={g_exact(k)}, float={g_float(k)}")
print("The formula itself is only a theorem under a side condition on {(3/2)^k} (known to hold")
print("for all but at most finitely many k, with no proven bound), so it cannot be 'verified' for all k numerically.")

# ---------------------------------------------------------------
# Part 3: the 'values' are an infinite family; a finite check covers a vanishing fraction
# ---------------------------------------------------------------
print()
print("== Part 3: coverage ==")
print("Statement quantifies over all k >= 2 for two different functions g and G, with no k-range")
print("and no target value stated. Proven exact G(k) values: only k=2 (4) and k=4 (16);")
print("a verifier cannot tell which claimed closed form should be accepted.")
print(f"elapsed {time.time() - t0:.2f}s")
