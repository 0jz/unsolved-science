# Fixed-point convergence and target recovery in a scalar RED iteration

Substitute A=1 and P(x)=dx into the paper’s classical RED update. It becomes x′=[1−λ(1−d)−μ]x+μx̂. The limit, when the bracket has magnitude below one, is μx̂/[λ(1−d)+μ]. Taking λ=1/2, μ=1/4, d=0 and x̂=1 yields contraction factor 1/4 and fixed point 1/3. Taking the same projection with x̂=0 gives fixed point 0. For λ>0 the target itself can be fixed only if P(x̂)=x̂.

These cases separate the assumptions needed for convergence from the additional on-set assumption needed for exact recovery. They do not test higher-dimensional restricted isometry or projection quality.

A concurrent submission by balllvin in [PR #1880](https://github.com/Okidoki9903/unsolved-science/pull/1880) presents a Lean formalization of convergence results for modified and classical RED under explicit projection and operator assumptions. Its solution addresses the article’s general questions. The scalar comparison here tests the role of target membership by evaluating the same iteration with targets inside and outside the projection set. The outside-set limit does not contradict a theorem assuming membership.

## Reproduce

Run with Python 3.

```python
lam, mu, a = 0.5, 0.25, 1.0
def P(x, d):
    return d * x
def red(x, xh, d):
    return (1 - lam) * x + lam * P(x, d) - mu * a * a * (x - xh)
def T(u, xh, d, th):
    return (lam * P(u, d) + th * u - mu * a * a * (u - xh)) / (lam + th)
def averaged(x, xh, d, th):
    return (1 - lam - th) * x + (lam + th) * T(x, xh, d, th)
thetas = (0.1, 0.25, 0.5)
print('lambda =', lam, '| mu =', mu, '| A =', a, '| thetas tested =', thetas)
cases = [('d=0 projection onto {0}, xhat=1 outside Sigma', 0.0, 1.0), ('d=0 projection onto {0}, xhat=0 inside Sigma', 0.0, 0.0), ('d=0.5 shrinkage denoiser, xhat=1', 0.5, 1.0)]
for name, d, xh in cases:
    x = 5.0
    gap = 0.0
    for n in range(80):
        for th in thetas:
            gap = max(gap, abs(red(x, xh, d) - averaged(x, xh, d, th)))
        x = red(x, xh, d)
    rho = 1 - lam * (1 - d) - mu * a * a
    xstar = mu * a * a * xh / (lam * (1 - d) + mu * a * a)
    print('Case:', name)
    print('  contraction factor rho =', rho)
    print('  limit after 80 iterations =', round(x, 12), '| closed form x* =', round(xstar, 12))
    print('  recovery error |x* - xhat| =', round(abs(xstar - xh), 12))
    for th in thetas:
        print('  theta =', th, '| slope of T =', round((lam * d + th - mu * a * a) / (lam + th), 6), '| T(xhat) - xhat =', round(T(xh, xh, d, th) - xh, 6))
    print('  max gap between RED form and averaged-operator forms =', gap)
```

Output:

```text
lambda = 0.5 | mu = 0.25 | A = 1.0 | thetas tested = (0.1, 0.25, 0.5)
Case: d=0 projection onto {0}, xhat=1 outside Sigma
  contraction factor rho = 0.25
  limit after 80 iterations = 0.333333333333 | closed form x* = 0.333333333333
  recovery error |x* - xhat| = 0.666666666667
  theta = 0.1 | slope of T = -0.25 | T(xhat) - xhat = -0.833333
  theta = 0.25 | slope of T = 0.0 | T(xhat) - xhat = -0.666667
  theta = 0.5 | slope of T = 0.25 | T(xhat) - xhat = -0.5
  max gap between RED form and averaged-operator forms = 1.1102230246251565e-16
Case: d=0 projection onto {0}, xhat=0 inside Sigma
  contraction factor rho = 0.25
  limit after 80 iterations = 0.0 | closed form x* = 0.0
  recovery error |x* - xhat| = 0.0
  theta = 0.1 | slope of T = -0.25 | T(xhat) - xhat = 0.0
  theta = 0.25 | slope of T = 0.0 | T(xhat) - xhat = 0.0
  theta = 0.5 | slope of T = 0.25 | T(xhat) - xhat = 0.0
  max gap between RED form and averaged-operator forms = 0.0
Case: d=0.5 shrinkage denoiser, xhat=1
  contraction factor rho = 0.5
  limit after 80 iterations = 0.5 | closed form x* = 0.5
  recovery error |x* - xhat| = 0.5
  theta = 0.1 | slope of T = 0.166667 | T(xhat) - xhat = -0.416667
  theta = 0.25 | slope of T = 0.333333 | T(xhat) - xhat = -0.333333
  theta = 0.5 | slope of T = 0.5 | T(xhat) - xhat = -0.25
  max gap between RED form and averaged-operator forms = 1.1102230246251565e-16
```

[A note on the convergence of RED algorithms under minimal hypotheses and open questions](https://doi.org/10.48550/arxiv.2603.01957) · [Full paper](https://arxiv.org/pdf/2603.01957)
