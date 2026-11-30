#!/usr/bin/env python3
"""PHYS-0002: a state-dependent (nonlinear) collapse map makes the ensemble
decomposition of Alice's density matrix observable, i.e. it permits
faster-than-light signalling with an entangled partner (Gisin 1989,
Polchinski 1991).

Alice holds rho_A = I/2. Two preparations give the *same* density matrix:
  E1 = {|0>, |1>}          (Bob measured sigma_z)
  E2 = {|+>, |->}          (Bob measured sigma_x)
A linear CPTP channel maps both ensembles to the same output density matrix.
A nonlinear collapse map that depends on each state does not: the two
ensembles end in different states. The trace distance between them is the
signalling strength Alice reads off with a single measurement.
"""
import numpy as np

sx = np.array([[0, 1], [1, 0]], dtype=complex)
sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
sz = np.array([[1, 0], [0, -1]], dtype=complex)
ket0 = np.array([1, 0], dtype=complex)
ket1 = np.array([0, 1], dtype=complex)
ketp = (ket0 + ket1) / np.sqrt(2)
ketm = (ket0 - ket1) / np.sqrt(2)
proj0 = np.outer(ket0, ket0.conj())


def normalize(v):
    return v / np.linalg.norm(v)


def nonlinear_collapse(psi, eps):
    """State-dependent map: pull the state toward whichever sigma_z eigenstate
    currently has the larger Born weight. Nonlinear in psi, norm preserving."""
    p0 = abs(psi[0]) ** 2
    target = ket0 if p0 >= 0.5 else ket1
    out = (1 - eps) * psi + eps * target * (target.conj() @ psi)
    return normalize(out)


def rho_nonlinear(ensemble, eps):
    rho = np.zeros((2, 2), dtype=complex)
    for psi in ensemble:
        out = nonlinear_collapse(psi, eps)
        rho += np.outer(out, out.conj()) / len(ensemble)
    return rho


def rho_linear(ensemble, eps):
    """A genuine CPTP map: amplitude damping toward |0> at rate eps.
    It depends on rho only, so both ensembles give identical output."""
    rho = np.zeros((2, 2), dtype=complex)
    for psi in ensemble:
        rho += np.outer(psi, psi.conj()) / len(ensemble)
    return (1 - eps) * rho + eps * proj0


def trace_distance(a, b):
    return 0.5 * np.sum(np.abs(np.linalg.eigvalsh(a - b)))


E1 = [ket0, ket1]
E2 = [ketp, ketm]
print("rho(E1) == rho(E2) == I/2 :", np.allclose(rho_linear(E1, 0.0), rho_linear(E2, 0.0)))
print()
print(f"{'eps':>6} {'linear D':>10} {'nonlinear D':>12}")
for eps in (0.01, 0.1, 0.25, 0.5):
    d_lin = trace_distance(rho_linear(E1, eps), rho_linear(E2, eps))
    d_nl = trace_distance(rho_nonlinear(E1, eps), rho_nonlinear(E2, eps))
    print(f"{eps:6.2f} {d_lin:10.6f} {d_nl:12.6f}")

print()
eps = 0.25
for name, ens in (("E1 (sigma_z basis)", E1), ("E2 (sigma_x basis)", E2)):
    rho = rho_nonlinear(ens, eps)
    print(f"{name}: <sigma_z> = {np.real(np.trace(rho@sz)):+.4f}  "
          f"<sigma_x> = {np.real(np.trace(rho@sx)):+.4f}  "
          f"<sigma_y> = {np.real(np.trace(rho@sy)):+.4f}")
print()
print("Linear CPTP evolution: D = 0 for every eps (no-signalling theorem).")
print("Nonlinear collapse:     D > 0, growing with eps. Bob's choice of")
print("measurement basis changes Alice's local statistics, so the two parties")
print("communicate faster than light. Any dynamics that maps superpositions to")
print("single outcomes by acting on the state (not the density matrix) is of")
print("this type.")
