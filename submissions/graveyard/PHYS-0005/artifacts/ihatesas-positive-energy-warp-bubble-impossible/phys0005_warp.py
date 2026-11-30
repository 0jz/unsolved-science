#!/usr/bin/env python3
r"""PHYS-0005: in the Alcubierre family (unit lapse, flat slices, a single
shift component beta = (beta^x(x,y,z), 0, 0)) the Eulerian energy density is
non-positive for every shape function, and the ADM energy is exactly negative.

For ds^2 = -dt^2 + (dx - beta^x dt)^2 + dy^2 + dz^2 the extrinsic curvature of
the t = const slices is K_ij = (1/2)(d_i beta_j + d_j beta_i).  Only the x-row
is non-zero, so K = K_xx and

    K_ij K^ij = K_xx^2 + 2 K_xy^2 + 2 K_xz^2 = K^2 + 2 (K_xy^2 + K_xz^2) >= K^2,

    T_00 = (K^2 - K_ij K^ij) / (16 pi) = -(K_xy^2 + K_xz^2) / (8 pi) <= 0.

No shape function and no sign or magnitude of v can make T_00 positive here.

SCOPE (deliberate): the general unit-lapse case is NOT sign-definite.
Cauchy-Schwarz gives only K_ij K^ij >= K^2/3, and the isotropic shift
beta^i = H x^i gives K_ij = H delta_ij, K = 3H, K_ij K^ij = 3H^2, hence
T_00 = (9H^2 - 3H^2)/(16 pi) = 6H^2/(16 pi) > 0.  The script checks both the
no-go and that counterexample, so the boundary of the claim is explicit.

For Alcubierre's beta^x = -v f(rho) the ADM energy is the closed form
    E = -(v^2/12) \int_0^\infty (f')^2 r^2 dr < 0,
checked below on a 3D grid.
"""
import numpy as np

# --- Alcubierre shape function ------------------------------------------------
def f(r, R=1.0, sigma=4.0):
    return 0.5 * (np.tanh(sigma * (r - R)) + 1.0)


def fp(r, R=1.0, sigma=4.0):
    return 0.5 * sigma / np.cosh(sigma * (r - R)) ** 2


# --- 1D check of the closed form ---------------------------------------------
R, sigma = 1.0, 4.0
r = np.linspace(1e-6, 6.0, 400000)
integral = np.trapezoid(fp(r, R, sigma) ** 2 * r**2, r)
v = 1.0
E_closed = -(v**2 / 12) * integral
print(f"1D: integral (f')^2 r^2 dr = {integral:.6f}")
print(f"    E_geom = -(v^2/12)*integral = {E_closed:.6f}   (negative by construction)")
print()

# --- 3D check: build K_ij from beta^x = -v f(rho) and integrate T_00 ---------
N, L = 81, 4.0
xs = np.linspace(-L, L, N)
h = xs[1] - xs[0]
X, Y, Z = np.meshgrid(xs, xs, xs, indexing="ij")
rho = np.sqrt(X**2 + Y**2 + Z**2)

betax = -v * f(rho, R, sigma)
dbetax = -v * fp(rho, R, sigma)
# d_i beta_j for beta = (betax, 0, 0), beta depends on rho only
d = np.zeros((3, 3) + rho.shape)
for i in range(3):
    coords = (X, Y, Z)[i]
    # d_i betax = dbetax * d rho / d x_i
    with np.errstate(invalid="ignore", divide="ignore"):
        drho = np.where(rho > 0, coords / np.maximum(rho, 1e-30), 0.0)
    d[i, 0] = dbetax * drho
K = 0.5 * (d + np.transpose(d, (1, 0, 2, 3, 4)))
Ktr = sum(K[i, i] for i in range(3))
K2 = sum(K[i, j] * K[j, i] for i in range(3) for j in range(3))
T00 = (Ktr**2 - K2) / (16 * np.pi)
E_grid = np.sum(T00) * h**3
print(f"3D: sum T_00 dV = {E_grid:.6f}   (1D closed form {E_closed:.6f})")
print(f"    max T_00 on grid = {T00.max():.3e}, min = {T00.min():.3e}")
print(f"    fraction of cells with T_00 > 0: {np.mean(T00 > 1e-14):.6f}")
print()

# --- Boundary of the claim: isotropic shift beta^i = H x^i gives T_00 > 0 ----
# K_ij = H delta_ij, K = 3H, K_ij K^ij = 3H^2  =>  T_00 = 6H^2/(16 pi).
# This is why the no-go is stated for the single-component (Alcubierre) family
# only; Cauchy-Schwarz alone gives K_ij K^ij >= K^2/3, which does not fix a sign.
H = 1.0
Kiso = H * np.eye(3)
Ktr_iso = np.trace(Kiso)
K2_iso = np.sum(Kiso * Kiso)
T00_iso = (Ktr_iso**2 - K2_iso) / (16 * np.pi)
print(f"isotropic beta^i = H x^i: T_00 = {T00_iso:.6f}  (= 6H^2/16pi = {6 * H**2 / (16 * np.pi):.6f})")
print(f"    Cauchy-Schwarz floor K^2/3 = {Ktr_iso**2 / 3:.3f} < K^2 = {Ktr_iso**2:.3f}"
      f"  -> no sign is implied in the general case")
print()

# --- Physical magnitude for a 10c bubble -------------------------------------
c = 2.998e8
G = 6.674e-11
for vfac, Rb, Delta in ((10, 100.0, 1.0), (10, 100.0, 1e-22), (1, 100.0, 1.0)):
    sig = 1.0 / Delta
    # E = -(v^2 sigma R^2 / 9) in geometric units (G=c=1), convert to kg
    E_geom = -(vfac * c) ** 2 * sig * Rb**2 / 9.0
    E_kg = E_geom * c**2 / G
    print(f"v={vfac:>2}c, R={Rb:.0f} m, wall={Delta:.0e} m:  E = {E_kg:.3e} kg "
          f"({abs(E_kg)/1.989e30:.2e} M_sun)")
print()
print("Sign is set by v^2, not by (v^2 - c^2): the negative energy is required for")
print("subluminal bubbles too. Pfenning-Ford (1997) quantum-inequality analysis")
print("gives |E| ~ 6.2e70 kg for v = 10c with a wall of ~1e-22 m.")
