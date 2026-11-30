import math

mu0 = 4e-7 * math.pi
proton_mass = 1.67262192e-27
field_1, density_1 = 20e-9, 20e6
field_2, density_2 = 50e-9, 0.5e6
electric_field = 0.5e-3
mass_density_1 = proton_mass * density_1
mass_density_2 = proton_mass * density_2

alfven_1 = field_1 / math.sqrt(mu0 * mass_density_1)
alfven_2 = field_2 / math.sqrt(mu0 * mass_density_2)
outflow = math.sqrt(
    field_1 * field_2 * (field_1 + field_2)
    / (mu0 * (mass_density_1 * field_2 + mass_density_2 * field_1))
)
hybrid_field = 2 * field_1 * field_2 / (field_1 + field_2)
rate_1 = electric_field / (field_1 * alfven_1)
rate_2 = electric_field / (field_2 * alfven_2)
rate_hybrid = electric_field / (hybrid_field * outflow)
assert rate_2 < 0.01 <= rate_hybrid <= 0.1 < rate_1
assert math.isclose(rate_1 / rate_2, 6.25 * math.sqrt(40), rel_tol=1e-12)
print(f'Alfven speeds {alfven_1 / 1000:.2f}, {alfven_2 / 1000:.2f} km/s')
print(f'Two-sided outflow {outflow / 1000:.2f} km/s, field {hybrid_field * 1e9:.2f} nT')
print(f'Normalized rates {rate_1:.4f}, {rate_2:.6f}, {rate_hybrid:.4f}')
print(f'One-sided rate ratio {rate_1 / rate_2:.2f}')
