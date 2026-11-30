# Upstream normalization changes an asymmetric reconnection benchmark

Use B1 = 20 nT, n1 = 20 cm⁻³, B2 = 50 nT, n2 = 0.5 cm⁻³, and E = 0.500 mV/m in a synthetic proton plasma. The one-sided Alfvén speeds are 97.55 and 1542.34 km/s. The two-sided outflow speed is 181.59 km/s and B_h is 28.57 nT. The normalized rates are 0.2563, 0.006484, and 0.0964, respectively. Relative to the same illustrative interval, the first is above, the second is below, and the third is inside. These classifications measure sensitivity to the rate definition.

## Acceptance rule

Declare the reference model, geometry, upstream sampling, and rate definition before comparing theory and observations. Use the reconnection electric field associated with flux transfer in a declared X-line frame. For a quasi-steady, two-dimensional, asymmetric layer where the Cassak–Shay scaling is applicable, use E/(B_h v_out), with B_h = 2 B1 B2/(B1 + B2) and v_out² = B1 B2 (B1 + B2)/[mu0 (rho1 B2 + rho2 B1)]. Use the magnitudes of the reconnecting components and the upstream mass densities on the two sides. Normalize the observation and reference prediction identically. Establish any acceptance interval for that regime and rate definition before scoring, and propagate measurement uncertainty when assigning a classification.

Run `python3 check.py` to reproduce the numerical example.

[Electron-Scale Quadrants of the Hall Magnetic Field Observed by the Magnetospheric Multiscale spacecraft during Asy](https://doi.org/10.1103/physrevlett.118.175101)
