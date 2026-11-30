# A scale obstruction in the Disk of Sabu brewing experiment

Result

Kato’s roughly 30 cm aluminum model in water cannot simultaneously match
the Reynolds and Froude numbers of the roughly 60 cm disk in wort at
the kinematic viscosities Kato used, at any positive operating speed.
Even the best compromise misses at least one of the two similarity
targets by a multiplicative factor of 2^(1/4) at the cool endpoint and
8^(1/4) at the hot endpoint. These thresholds are sharp. The result
refutes Reynolds-only transfer as a justification for full free-surface
dynamic similarity in this setup. It is a reduction of the brewing
question in Saqr’s research agenda. The ancient function remains open.

Claim and evidence

Kato (2022), §3, pp. 45–47, reports moving a roughly 30 cm aluminum model
in water and observing that it floats. He then argues that selecting a
speed at equal Reynolds number realizes the flow around the approximately
60 cm disk in wort. His nominal kinematic viscosities are 1 cSt for model
water, roughly 2 cSt for cool wort, and roughly 1 cSt for hot wort.
Section 1 also gives 61 cm for the artifact diameter. Figure 21 labels
the base lid 28 cm. The scale audit uses the roughly 30 cm effective
model diameter in Kato’s own similarity calculation. His comparisons
include both motion in liquid and flotation or interaction near the
liquid–air interface. https://www.scirp.org/pdf/ad_2022010415305972.pdf#page=11

Saqr (2026) cites Kato’s proposal and includes brewing and flow among
the seven open questions. The catalog points to Saqr’s presentation.
https://www.researchgate.net/publication/404683004_Seven_Open_Questions_Concerning_the_Disk_of_Sabu_c_3000_BC
https://github.com/Okidoki9903/unsolved-science/blob/5c1a5841790839e0e09da400770268efd59f5fd6/web/data/shards/arts-humanities.json

Proof

Give the proposed experiment the favorable assumptions of geometric
similarity, Newtonian liquids, a common gravitational acceleration g,
and a speed-independent kinematic viscosity in each test. In an active
free-surface regime where inertia, viscosity and gravity all matter,
matching Reynolds and Froude numbers is necessary for complete dynamic
similarity. With length L, speed U and kinematic viscosity ν, these
numbers are Re = UL/ν and Fr = U/sqrt(gL). In particular, after scaling
the momentum equation by U²/L, viscous and gravity terms carry 1/Re and
1/Fr². Absorbing gravity into pressure in the bulk gives the same gravity
coefficient in the normal stress boundary condition through the hydrostatic
height at the free surface. The simultaneous matching condition is
established hydraulic-model practice. See U.S. Army Corps of Engineers,
EM 1110-2-1204, §B-10(e) and Table B-1.
https://www.publications.usace.army.mil/Portals/76/Publications/EngineerManuals/EM_1110-2-1204.pdf

Write λ = L_model/L_artifact, r = ν_model/ν_wort and u = U_model/U_artifact.
All are positive. The dimensionless ratios are

    Re_model/Re_artifact = uλ/r = u/A,    A = r/λ
    Fr_model/Fr_artifact = u/sqrt(λ) = u/B, B = sqrt(λ).

Simultaneous equality requires A = B, or r² = λ³. With λ = 1/2 this
requires r² = 1/8, whereas Kato’s reported nominal endpoints give r²
between 1/4 and 1. Thus no rescaling of speed suffices, even granting
an exact geometric copy and setting surface tension and grain effects
aside. With nominal 1 cSt water the required wort viscosity would be
2 sqrt(2) cSt. Taking 30 and 61 cm instead of 30 and 60 cm increases
the mismatch for every fixed viscosity ratio.

The two target speeds satisfy A > B in these cases. Define E ≥ 1 to
mean both dimensionless ratios lie in [1/E, E]. The feasible speed
interval is the intersection of [A/E, AE] and [B/E, BE]. This intersection
exists exactly when A/E ≤ BE, giving E² ≥ A/B. Equality is attained
at the unique speed u = sqrt(AB). It follows that

    min E = sqrt(A/B),       (min E)^4 = r²/λ³.

Hence at equal Re the Froude ratio is A/B, and its square is also
r²/λ³. For every viscosity between Kato’s nominal 1 and 2 cSt endpoints
at a 1:2 scale, even a joint tolerance factor of 1.18 is impossible,
since (59/50)^4 < 2. The relative error metric is multiplicatively
symmetric, so a factor of 1.18 means a ratio in [50/59, 59/50]. For the
ordinary additive relative-error interval [1 − δ, 1 + δ], the same
interval argument gives δ ≥ (A/B − 1)/(A/B + 1). Its cool 30:60
endpoint is 3 − 2 sqrt(2), about 17.16%. An ordinary ±18% tolerance
therefore is feasible at that endpoint. At fixed λ, both thresholds
decrease monotonically as wort viscosity increases.

Reproduction

Run `python3 jakeybakeypants-check-disk-scaling.py`. The standard-library
checker reports exact rational values for the fourth power of the
minimum error factor. At 30:60 the cool/hot outputs are 2 and 8. At
30:61 they are 226981/108000 and 226981/27000. It exercises the general
criterion with positive controls, proves the tolerance comparisons with
Fraction arithmetic, and checks the all-speed optimum after raising
the relevant ratios to integer powers. Decimal values below are for
readability and play no part in the certificate.

  Diameters   Min E, cool   Min E, hot   Fr ratio at equal Re, cool/hot
  30:60          1.1892       1.6818        1.4142 / 2.8284
  30:61          1.2040       1.7028        1.4497 / 2.8994

What the result changes

Matching the two numbers is a necessary test for transferring a
free-surface flow pattern when both force balances matter. The obstruction
allows approximate agreement. An immersed experiment in a rigid domain
can instead test whether free-surface effects are negligible. The
Bureau of Reclamation describes Froude-only practice for appropriately
turbulent flows where viscosity has little influence on the response
of interest. The published qualitative aluminum observation supplies no
quantified error bound or gravity-negligibility test. The 1–2 cSt interval
here is the proposal’s nominal range. It is not an estimate of ancient
mash rheology. The Hlaváč et al. paper cited by Kato measures dynamic
viscosity in fermentation samples. A replication would measure the test
fluids and their densities directly to obtain kinematic viscosity.
https://www.usbr.gov/tsc/techreferences/hydraulics_lab/pubs/HL/HL-2010-05.pdf
https://doi.org/10.1515/ata-2016-0002

For a free-surface transfer test, the two-number condition reduces model
selection to λ = r^(2/3) with u = sqrt(λ), or to changing the model
fluid to meet r = λ^(3/2). Controlling surface tension, normalized tank
dimensions, normalized stroke and free-surface clearance would still
matter for the intended experiment. Flotation also requires a separate
check of dimensionless mass, wetting and the volume displaced before
flooding. The observed flotation of the aluminum model supplies no
measurement of these quantities for the stone object. Replication can
compare a restoration-aware, full-size replica against matched flat and
unlobed controls with a prespecified mixing metric. An archaeological
attribution would need independent contextual, wear or residue evidence.

Prior art and contribution level

The Re–Fr matching law is standard. The result here is its application
to Kato’s published setup, the sharp all-speed tolerance certificate
and a quantitative criterion for redesigning the prior experiment.
Kato’s published observations are qualitative. Saqr’s research agenda
provides a framework rather than new flow observations. The calculation
supports the catalog’s reduction category and leaves physical testing
and review to the next stage of the brewing question.

Eligibility at the pinned upstream main commit above. GitHub Contents
returned 404 for both submissions/solutions/HUM-20101 and
submissions/graveyard/HUM-20101. Repository PR searches for the ID and
“Disk of Sabu” returned no results and all 13 listed open PRs had no
matching ID or title. There were no Git writes.
