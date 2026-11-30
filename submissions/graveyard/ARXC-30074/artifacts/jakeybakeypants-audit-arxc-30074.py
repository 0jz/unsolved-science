# ARXC-30074: anytime behaviour of silver (long-step) gradient descent vs constant step 1/L
# on a diagonal convex quadratic f(x)=1/2 sum lam_i x_i^2 (L=1), x0=(1,...,1)/sqrt(n).
# Schedule: h_k = 1 + rho^(nu(k)-1), rho=1+sqrt(2), nu(k)=2-adic valuation of k (silver, n=10).
import math
rho = 1 + math.sqrt(2)
def nu(k):
    v = 0
    while k % 2 == 0: k //= 2; v += 1
    return v
N = 400
lams = [10 ** (-6 * i / (N - 1)) for i in range(N)]
x0sq = 1.0 / N
def f_after(steps):
    # exact: coordinate i multiplied by prod (1 - h lam_i)
    prod = [1.0] * N
    out = []
    for h in steps:
        for i in range(N):
            prod[i] *= (1 - h * lams[i])
        out.append(0.5 * sum(lams[i] * prod[i] ** 2 * x0sq for i in range(N)))
    return out
T = 2 ** 10 - 1
silver = f_after([1 + rho ** (nu(k) - 1) for k in range(1, T + 1)])
const = f_after([1.0] * T)
print("T, T*f(const), T*f(silver), f(silver)/f(const)")
for t in (1, 2, 3, 7, 8, 15, 16, 31, 63, 127, 255, 256, 511, 512, 1023):
    print(f"{t:5d} {t*const[t-1]:.5f} {t*silver[t-1]:.5f} {silver[t-1]/const[t-1]:.4g}")
f0 = 0.5 * sum(lams) * x0sq
worst = max(range(T), key=lambda i: silver[i])
print(f"f(x0)={f0:.5f}  max_t f(silver)={silver[worst]:.5f} at t={worst+1}; max_t f(const)={max(const):.5f}")
print(f"max_t t*f(silver)={max((t+1)*silver[t] for t in range(T)):.4f}  max_t t*f(const)={max((t+1)*const[t] for t in range(T)):.4f}")
