# A gauge-invariance check on time-dependent Hubbard-dimer densities

The paper uses local gauge transformations to exchange onsite potentials for phases on the hopping terms and illustrates lattice dynamics using pulsed or stepped potentials. The calculation here uses a separate two-site, two-electron singlet benchmark with U=8 and unit hopping. A common shift on both sites changes the many-particle phase by the integral of twice that shift. Transforming a site-local pulse into the hopping phase changes the representation of the same evolution.

The calculation propagates the three-state singlet basis by fourth-order Runge–Kutta and compares the resulting site density traces. A step confined to one site changes the density and serves as a control. A two-site system has no plaquette, so this comparison tests gauge equivalence of density evolution without testing flux round a loop.

## Reproduce

Run with Python 3.

```python
import math, cmath

U = 8.0        # interaction of Fig. 7a (source)
HOP = 1.0      # hopping, used as the energy unit (assumption)
W_AMP = -5.0   # Gaussian pulse amplitude (source, Fig. 7)
W_T0 = 5.0     # Gaussian pulse centre (source, Fig. 7)
C_STEP = -2.0  # spatially uniform shift, size of the Fig. 8b step (source)
T_END = 15.0   # time window shown in the source figures
DT = 0.001
S = math.sqrt(2.0) * HOP

def w(t):
    return W_AMP * math.exp(-0.5 * (t - W_T0) ** 2)

def w_int(t):
    r2 = math.sqrt(2.0)
    return W_AMP * math.sqrt(math.pi / 2.0) * (math.erf((t - W_T0) / r2) + math.erf(W_T0 / r2))

# singlet basis: both electrons on site 1, both on site 2, covalent singlet
def h_onsite(v1, v2):
    return [[U + 2 * v1, 0.0, -S], [0.0, U + 2 * v2, -S], [-S, -S, v1 + v2]]

def h_a(t):
    return h_onsite(w(t), 0.0)

def h_b(t):
    return h_onsite(w(t) + C_STEP, C_STEP)

def h_c(t):
    ph = cmath.exp(1j * w_int(t))
    pc = ph.conjugate()
    return [[U, 0.0, -S * ph], [0.0, U, -S * pc], [-S * pc, -S * ph, 0.0]]

def h_d(t):
    return h_onsite(w(t) + C_STEP, 0.0)

def deriv(h, psi):
    return [-1j * (h[k][0] * psi[0] + h[k][1] * psi[1] + h[k][2] * psi[2]) for k in range(3)]

def rk4(hf, t, psi):
    h1 = hf(t)
    hm = hf(t + DT / 2)
    h2 = hf(t + DT)
    k1 = deriv(h1, psi)
    k2 = deriv(hm, [psi[i] + 0.5 * DT * k1[i] for i in range(3)])
    k3 = deriv(hm, [psi[i] + 0.5 * DT * k2[i] for i in range(3)])
    k4 = deriv(h2, [psi[i] + DT * k3[i] for i in range(3)])
    return [psi[i] + DT * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) / 6 for i in range(3)]

def n1(psi):
    return 2 * abs(psi[0]) ** 2 + abs(psi[2]) ** 2

e0 = (U - math.sqrt(U * U + 16 * HOP * HOP)) / 2
x = 1.0
y = (U - e0) / (2 * HOP)
nrm = math.sqrt(x * x + y * y)
psi0 = [x / math.sqrt(2.0) / nrm + 0j, x / math.sqrt(2.0) / nrm + 0j, y / nrm + 0j]
print('unperturbed dimer ground energy (U=8, hop=1):', round(e0, 6))
print('initial site-1 density:', round(n1(psi0), 10))

pa = list(psi0)
pb = list(psi0)
pc = list(psi0)
pd = list(psi0)
steps = int(round(T_END / DT))
mab = 0.0
mac = 0.0
mad = 0.0
mph = 0.0
for n in range(steps):
    t = n * DT
    pa = rk4(h_a, t, pa)
    pb = rk4(h_b, t, pb)
    pc = rk4(h_c, t, pc)
    pd = rk4(h_d, t, pd)
    t1 = (n + 1) * DT
    na = n1(pa)
    mab = max(mab, abs(n1(pb) - na))
    mac = max(mac, abs(n1(pc) - na))
    mad = max(mad, abs(n1(pd) - na))
    g = cmath.exp(-2j * C_STEP * t1)
    mph = max(mph, max(abs(pb[i] - g * pa[i]) for i in range(3)))
    if (n + 1) % 2500 == 0:
        print('tau', round(t1, 3), '| n1 A', round(na, 8), '| B', round(n1(pb), 8), '| C', round(n1(pc), 8), '| D control', round(n1(pd), 8))

print('max |n1(B) - n1(A)|, uniform shift c(tau) = -2:', mab)
print('max |n1(C) - n1(A)|, Peierls-phase gauge:', mac)
print('max |psi_B - exp(-2i*int c)*psi_A|:', mph)
print('max |n1(D) - n1(A)|, control with non-uniform shift:', mad)
print('gauge-equivalent runs agree within 1e-6:', mab < 1e-6 and mac < 1e-6 and mph < 1e-6)
print('control differs by more than 1e-3:', mad > 1e-3)
```

Output:

```text
unperturbed dimer ground energy (U=8, hop=1): -0.472136
initial site-1 density: 1.0
tau 2.5 | n1 A 1.00254141 | B 1.00254141 | C 1.00254141 | D control 1.0412899
tau 5.0 | n1 A 1.13533267 | B 1.13533267 | C 1.13533267 | D control 1.40876465
tau 7.5 | n1 A 1.00100653 | B 1.00100653 | C 1.00100653 | D control 1.02446597
tau 10.0 | n1 A 0.99160918 | B 0.99160918 | C 0.99160918 | D control 0.9955397
tau 12.5 | n1 A 1.01286824 | B 1.01286824 | C 1.01286824 | D control 1.11482937
tau 15.0 | n1 A 0.98824676 | B 0.98824676 | C 0.98824676 | D control 1.07165133
max |n1(B) - n1(A)|, uniform shift c(tau) = -2: 3.932254521998857e-11
max |n1(C) - n1(A)|, Peierls-phase gauge: 1.1398881838431407e-11
max |psi_B - exp(-2i*int c)*psi_A|: 1.2482669562202943e-09
max |n1(D) - n1(A)|, control with non-uniform shift: 0.28334068307193916
gauge-equivalent runs agree within 1e-6: True
control differs by more than 1e-3: True
```

[Some open questions in TDDFT: Clues from lattice models and Kadanoff–Baym dynamics](https://doi.org/10.1016/j.chemphys.2011.04.035) · [Full paper](https://arxiv.org/pdf/1103.2291)
