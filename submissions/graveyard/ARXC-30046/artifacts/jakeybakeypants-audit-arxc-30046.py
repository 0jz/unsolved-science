# ARXC-30046: baseline for model selection in contextual bandits (stdlib only).
# Nested linear classes: the true reward depends only on the first d*=2 of D=12 context
# features. Compare LinUCB run on dimension 2 (oracle), 12 (no selection), 1 (misspecified).
# This measures the price of NOT adapting; it is not a model-selection algorithm.
import math, random

def run(dim, D, dstar, K, T, seed):
    rng = random.Random(seed)
    theta = [rng.gauss(0, 1) for _ in range(dstar)]
    nrm = math.sqrt(sum(t * t for t in theta)); theta = [t / nrm for t in theta]
    Ainv = [[1.0 if i == j else 0.0 for j in range(dim)] for i in range(dim)]
    b = [0.0] * dim
    regret = 0.0
    for t in range(T):
        arms = []
        for _ in range(K):
            x = [rng.gauss(0, 1) / math.sqrt(D) for _ in range(D)]
            arms.append(x)
        mean = [sum(theta[i] * x[i] for i in range(dstar)) for x in arms]
        th = [sum(Ainv[i][j] * b[j] for j in range(dim)) for i in range(dim)]
        best, bi = -1e18, 0
        for k, x in enumerate(arms):
            z = x[:dim]
            Az = [sum(Ainv[i][j] * z[j] for j in range(dim)) for i in range(dim)]
            w = math.sqrt(max(0.0, sum(z[i] * Az[i] for i in range(dim))))
            u = sum(th[i] * z[i] for i in range(dim)) + 0.5 * w
            if u > best: best, bi = u, k
        r = mean[bi] + rng.gauss(0, 0.1)
        z = arms[bi][:dim]
        Az = [sum(Ainv[i][j] * z[j] for j in range(dim)) for i in range(dim)]
        den = 1.0 + sum(z[i] * Az[i] for i in range(dim))
        for i in range(dim):
            for j in range(dim):
                Ainv[i][j] -= Az[i] * Az[j] / den
            b[i] += r * z[i]
        regret += max(mean) - mean[bi]
    return regret

D, dstar, K, T, S = 12, 2, 5, 1500, 5
for dim in (1, 2, 12):
    rs = [run(dim, D, dstar, K, T, s) for s in range(S)]
    m = sum(rs) / S
    sd = math.sqrt(sum((r - m) ** 2 for r in rs) / (S - 1))
    print(f"LinUCB dim={dim:2d}: mean cumulative regret over T={T}: {m:.2f} (sd {sd:.2f}, {S} seeds)")
