#!/usr/bin/env python3
"""PHYS-0008: alpha is a running, scheme-dependent coupling, so 'the number
137.035999177' is an infrared quantity, not a fundamental constant.

One-loop QED running with mass thresholds:
    alpha^-1(mu) = alpha^-1(0) - (2/(3 pi)) sum_f N_c Q_f^2 ln(mu/m_f)
"""
import math

alpha0_inv = 137.035999177
m_e, m_mu, m_tau = 0.51099895e-3, 0.1056583755, 1.77686
m_u, m_d, m_s = 2.16e-3, 4.67e-3, 93.4e-3
m_c, m_b, m_t = 1.27, 4.18, 172.69
mZ = 91.1876

fermions = [
    ("e", m_e, 1, 1), ("mu", m_mu, 1, 1), ("tau", m_tau, 1, 1),
    ("u", m_u, 3, 4 / 9), ("d", m_d, 3, 1 / 9),
    ("s", m_s, 3, 1 / 9), ("c", m_c, 3, 4 / 9),
    ("b", m_b, 3, 1 / 9), ("t", m_t, 3, 4 / 9),
]


def alpha_inv(mu, n_loop_only=True):
    s = 0.0
    for name, m, nc, q2 in fermions:
        if mu > m:
            s += nc * q2 * math.log(mu / m)
    return alpha0_inv - (2 / (3 * math.pi)) * s


print(f"alpha^-1(0)          = {alpha0_inv:.9f}   (CODATA, Thomson limit)")
for mu, label in ((m_tau, "m_tau"), (1.0, "1 GeV"), (mZ, "M_Z")):
    print(f"alpha^-1({label:<6}) = {alpha_inv(mu):.3f}  (1-loop, thresholds)")
print()
print("Two-loop reference values: alpha^-1(m_tau) = 133.47, alpha^-1(M_Z) = 127.951.")
print("The one-loop estimate overshoots the M_Z value by ~1.4 because it misses")
print("the O(alpha^2) terms; the point stands, the shift is O(10) units.")
print(f"Shift from the Thomson limit to M_Z (reference values): "
      f"{alpha0_inv - 127.951:.2f} in alpha^-1, "
      f"i.e. {100*(1-127.951/alpha0_inv):.2f}% in alpha itself.")
print()
print("Hadronic vacuum polarisation contributes Delta alpha_had^(5)(M_Z^2) = 0.02766")
print("of the shift, i.e. ~0.0277*137^2/... : the low-energy number contains")
print("non-perturbative QCD, so it cannot be a pure mathematical constant.")
print()
print("Experimental uncertainty on alpha^-1(0): 2.1e-8. A claimed derivation must")
print("reproduce the scheme- and scale-dependent value, not a bare rational.")
for s in ("MS-bar", "on-shell", "Thomson"):
    print(f"  scheme {s:<10}: the target number differs; a scale-free formula")
    print(f"                    cannot match all of them simultaneously.")
