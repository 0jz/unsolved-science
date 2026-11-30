# Identical river profiles can encode different uplift ages and rates

A rational-arithmetic upwind calculation at Courant number 1 compares two synthetic 1,000-χ-unit profiles with a grid spacing of 5 χ units. It checks equality at all 201 nodes against the characteristic solution and checks the common head relief of 2.10 km. Independent cumulative uplift since 30 Ma differs by 0.60 km between the two histories. The calculation checks that uncertainty bands of ±0.29 km are disjoint and that bands of ±0.30 km touch at 1.20 km. It also checks the 1.20 km prediction at both ends of the clock-factor interval from 7/6 to 5/3. Cumulative uplift is nondecreasing with the clock factor for these positive uplift pulses, so the matching endpoints establish the plateau throughout the interval.

## Acceptance rule

For a river-profile test of tectonic history, specify the profile observations, drainage geometry, uplift model, erosion law and boundary and initial conditions. Test whether rescaling celerity by a positive factor a, dividing all ages by a and multiplying all rates by a preserves the predicted profiles. When it does, require an independent observation that can distinguish the resulting histories before reporting absolute ages and rates. For the two example histories, compare cumulative rock uplift since 30 Ma relative to the same stable datum. The predictions are 0.90 km and 1.50 km. Their prediction intervals are disjoint when the same total absolute uncertainty bound is less than 0.30 km for each. Within the wider rescaling family, uplift since 30 Ma equals 1.20 km for every a from 7/6 to 5/3, so that measurement value leaves a range of clock factors possible.

Run `python3 check.py` to reproduce the numerical example.

[An uplift history of the Colorado Plateau and its surroundings from inverse modeling of longitudinal river profiles](https://doi.org/10.1029/2012tc003107)
