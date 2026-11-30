from fractions import Fraction

published_regions = 14_838
published_anti_hale = 367
pooled_rate = Fraction(published_anti_hale, published_regions)

# The synthetic cohort uses the published count ratio as its target.
cohort_size = published_regions
disagreement_share = Fraction(1, 100)
disagreement_size = cohort_size * disagreement_share
magnetic_rate = (pooled_rate - disagreement_share) / (1 - 2 * disagreement_share)

# Each model lists the heliographic violation rates in the two subsets.
models = (
    ('Heliographic reference', pooled_rate, pooled_rate),
    ('Magnetic reference', magnetic_rate, 1 - magnetic_rate),
)
expected_counts = (
    (Fraction(367, 100), Fraction(14_471, 100)),
    (Fraction(716_131, 4_900), Fraction(10_931, 4_900)),
)

print(f'Published count ratio: {float(pooled_rate):.5%}')
print(f'Magnetic-reference model rate: {float(magnetic_rate):.5%}')
for (label, agreement_rate, disagreement_rate), expected in zip(models, expected_counts):
    pooled_heliographic = (1 - disagreement_share) * agreement_rate + disagreement_share * disagreement_rate
    heliographic_count = disagreement_size * disagreement_rate
    magnetic_count = disagreement_size * (1 - disagreement_rate)
    assert pooled_heliographic == pooled_rate
    assert (heliographic_count, magnetic_count) == expected
    print(f'{label}: disagreement-subset counts under heliographic and magnetic classification '
          f'{float(heliographic_count):.3f}, {float(magnetic_count):.3f}')
