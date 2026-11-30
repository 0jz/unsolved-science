import math

G = 6.67430e-11
M_SUN = 1.98847e30
K_B = 1.380649e-23
M_PROTON = 1.67262192e-27
C = 2.99792458e8
SIGMA_T = 6.6524587e-29
MYR = 3.15576e13
H0 = 67.4e3 / 3.0856775814913673e22
OMEGA_M = 0.315
F_B = 0.0493 / OMEGA_M
MU = 1.22
LAMBDA = math.exp(1.5) / 4
EFFICIENCY = 0.1
M0 = 1e6 * M_SUN
Z0 = 25.0
Z_OBS = 7.64


def matter_age(redshift):
    return 2 / (3 * H0 * math.sqrt(OMEGA_M)) * (1 + redshift)**(-1.5)


t0 = matter_age(Z0)
t_obs = matter_age(Z_OBS)
t_sal = EFFICIENCY / (1 - EFFICIENCY) * SIGMA_T * C / (4 * math.pi * G * M_PROTON)
s = t_sal / t0
x_obs = t_obs / t0


def growth_parameter(overdensity, temperature):
    sound_speed_squared = K_B * temperature / (MU * M_PROTON)
    coefficient = (1 - EFFICIENCY) * (2 / 3) * LAMBDA * overdensity * F_B * G
    return coefficient * M0 / (sound_speed_squared**1.5 * t0)


def bondi_mass_ratio(pi, x):
    return 1 / (1 - pi + pi / x)


def capped_mass_ratio(pi, x, steps=100_000):
    # Integrate y = log(M/M0) as a function of u = log(t/t0).
    def derivative(u, y):
        return min(pi * math.exp(y - u), math.exp(u) / s)

    step = math.log(x) / steps
    y = 0.0
    for index in range(steps):
        u = index * step
        k1 = derivative(u, y)
        k2 = derivative(u + step / 2, y + step * k1 / 2)
        k3 = derivative(u + step / 2, y + step * k2 / 2)
        k4 = derivative(u + step, y + step * k3)
        y += step * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return math.exp(y)


pi_50 = growth_parameter(50, 1e4)
pi_warm = growth_parameter(400, 4e4)
pi_198 = growth_parameter(198, 1e4)
pi_200 = growth_parameter(200, 1e4)
pi_required = x_obs**2 / (x_obs**2 - x_obs + s)
assert pi_200 * s < 1
assert pi_50 < 1 < pi_198 < pi_required < pi_200

mass_50 = bondi_mass_ratio(pi_50, x_obs)
assert math.isclose(pi_50, pi_warm, rel_tol=1e-14)
assert math.isclose(capped_mass_ratio(pi_50, x_obs), mass_50, rel_tol=1e-8)
assert math.isclose(capped_mass_ratio(pi_warm, x_obs), mass_50, rel_tol=1e-8)
assert math.isclose(capped_mass_ratio(pi_198, x_obs), bondi_mass_ratio(pi_198, x_obs), rel_tol=1e-8)

# The larger root is the upward crossing for this initially uncapped seed.
discriminant = pi_200**2 - 4 * (pi_200 - 1) * pi_200 * s
x_cross = (pi_200 + math.sqrt(discriminant)) / (2 * (pi_200 - 1))
assert max(1, 2 * s) < x_cross < x_obs
mass_cross = bondi_mass_ratio(pi_200, x_cross)
assert math.isclose(mass_cross, x_cross**2 / (pi_200 * s), rel_tol=1e-12)
mass_200 = mass_cross * math.exp((x_obs - x_cross) / s)
assert math.isclose(capped_mass_ratio(pi_200, x_obs), mass_200, rel_tol=1e-7)
z_cross = (1 + Z0) * x_cross**(-2 / 3) - 1

print(f't0={t0 / MYR:.2f} Myr, t_obs={t_obs / MYR:.2f} Myr, t_Sal={t_sal / MYR:.2f} Myr')
print(f'f=50: Pi={pi_50:.5f}, M_obs={mass_50 * M0 / M_SUN:.5g} M_sun, formal M_inf={M0 / ((1 - pi_50) * M_SUN):.5g} M_sun')
print(f'Pi_required={pi_required:.5f}, f_required={50 * pi_required / pi_50:.2f}, formal f_boundary={50 / pi_50:.2f}')
print(f'f=200: t_cross={x_cross * t0 / MYR:.2f} Myr, z_cross={z_cross:.2f}, M_cross={mass_cross * M0 / M_SUN:.3g} M_sun, M_obs={mass_200 * M0 / M_SUN:.3g} M_sun')
