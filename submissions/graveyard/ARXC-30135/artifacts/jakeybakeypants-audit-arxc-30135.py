# ARXC-30135: toy Bayesian security game, defender with 1 resource covering one of n targets
# (detection prob 1), attacker with private type theta (k types, prob q_theta) attacks the
# target maximizing v_theta(t)*(1-x_t). Zero-sum, defender minimizes expected attacker payoff
# U(x) = sum_theta q_theta * max_t v_theta(t)(1-x_t) (convex, piecewise linear in x).
# This is MY toy instance, not the definition from the source paper (not verified here).
import random, math
random.seed(1)
n, k = 3, 3
q = [0.5, 0.3, 0.2]
v = [[random.uniform(1, 10) for _ in range(n)] for _ in range(k)]
def U(x): return sum(q[a] * max(v[a][t] * (1 - x[t]) for t in range(n)) for a in range(k))
# exact-ish minimum: grid on the simplex, resolution 1/R, then local refinement
R = 600
best, bx = 1e9, None
for i in range(R + 1):
    for j in range(R + 1 - i):
        x = (i / R, j / R, (R - i - j) / R)
        u = U(x)
        if u < best: best, bx = u, x
step = 1.0 / R
for _ in range(60):
    improved = False
    for dx in (-step, 0, step):
        for dy in (-step, 0, step):
            x0, x1 = bx[0] + dx, bx[1] + dy
            x2 = 1 - x0 - x1
            if min(x0, x1, x2) < 0: continue
            u = U((x0, x1, x2))
            if u < best - 1e-15: best, bx, improved = u, (x0, x1, x2), True
    if not improved: step /= 2
print("values v:", [[round(z, 3) for z in row] for row in v])
print(f"min_x U(x) = {best:.6f} at x = {tuple(round(z,4) for z in bx)}")
# fictitious play: defender picks target to cover (pure), attacker types best-respond
cnt_def = [0] * n
cnt_att = [[0] * n for _ in range(k)]
for T in range(1, 100001):
    # defender best response to empirical attacker mix: cover target maximizing expected loss avoided
    avoid = [0.0] * n
    for a in range(k):
        tot = max(1, sum(cnt_att[a]))
        for t in range(n): avoid[t] += q[a] * v[a][t] * cnt_att[a][t] / tot
    d = max(range(n), key=lambda t: avoid[t]); cnt_def[d] += 1
    x = [c / T for c in cnt_def]
    for a in range(k):
        t = max(range(n), key=lambda t: v[a][t] * (1 - x[t])); cnt_att[a][t] += 1
    if T in (100, 1000, 10000, 100000):
        print(f"FP T={T:6d}: U(x_T) - min = {U(x)-best:.3e}")
