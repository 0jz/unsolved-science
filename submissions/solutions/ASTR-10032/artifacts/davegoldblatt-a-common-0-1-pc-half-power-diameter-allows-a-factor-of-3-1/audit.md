# A common 0.1 pc half-power diameter allows a factor of 3.14 in Plummer flat radius

Set the intrinsic half-power diameter W to 0.1 pc and evaluate p = 1.5, 2.0, and 2.5. The endpoints are limiting cases of the slope interval quoted by the Herschel study. The flat radii are 0.012910, 0.028868, and 0.040557 pc. The endpoint radius ratio is 3.14157. At projected radius W/4, the unconvolved column fractions N/N0 for the endpoint cases are 0.67737 and 0.78542, a difference of 0.10805 inside the half-power radius. At p = 2, the analytic derivative d ln R_flat/dp is 4 ln(2)/3 = 0.924196. Inverting the width relation at 0.9 and 1.1 times the fiducial radius gives the slope bounds 1.89534 and 2.11184. For a hypothetical background-subtracted H2 crest column of 10^22 cm^-2, an untruncated axisymmetric Plummer cylinder viewed perpendicular to its axis gives line-of-sight factors of 5.244115, 3.141593, and 2.396280. Using 1 pc = 3.0857 × 10^18 cm gives central H2 number densities of 47,868, 35,734, and 33,346 cm^-3, with an endpoint density ratio of 1.43553. The central sightline integral converges for p > 1. A finite outer radius is needed to assign a finite line mass for p ≤ 2.

## Acceptance rule

Identify the intrinsic profile quantity predicted by the formation model. Compare predicted and observed half-power diameters using the same beam, background treatment, and width estimator. For a predicted flat radius, fit p and R_flat jointly to transverse column-density profiles, using the same physical fitting range and forward-convolving with the observing beam. Propagate the joint fit uncertainty and the distance and background uncertainties into the radius comparison. At fixed W and a fiducial p of 2, a 10% radius tolerance requires approximately 1.89534 ≤ p ≤ 2.11184.

Run `python3 check.py` to reproduce the numerical example.

[The typical width of Herschel filaments](https://doi.org/10.1051/0004-6361/202244541)
