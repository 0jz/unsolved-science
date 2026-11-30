# First vocal-tract resonance is not identifiable from one steady periodic waveform with an unconstrained source

Constructed example. Use a real periodic source with fundamental 880 Hz and nonzero coefficients at 880, 1760, and 2640 Hz and their negative-frequency counterparts. Use stable second-order band-pass filters with frequency response H_R(f) = i(f/R) / [1 − (f/R)² + i(f/R)], whose magnitude peaks at f = R for positive frequencies. Set R to 1100 Hz for H1 and 1300 Hz for H2. Both peaks fall between the first two positive harmonics, and both filters are nonzero at all occupied harmonics. At each occupied frequency set S2 = S1·H1/H2, and set all remaining coefficients to zero. Conjugate symmetry gives a real second source, and S2·H2 = S1·H1 gives identical output waveforms. Verify equality at all six occupied frequencies and check that the filter peaks differ by 200 Hz. Any waveform-only point estimate incurs at least 100 Hz absolute error on one member. An estimate of 1100 Hz passes an exact-match test for the first member and misses the second by 200 Hz. This tests a linear, steady-state model with unconstrained source coefficients. The abstract supplies no singer measurements for this example.

## Proposed acceptance rule

Use known generating filters as reference labels in simulations and an independent resonance reference in any follow-up recording study. Include matched-waveform pairs with different reference resonances. State any source or filter constraints used to resolve ambiguity, and test whether both members of each pair satisfy those constraints before scoring recovery.

## Exact checks

- `2*880 = 1760`
- `3*880 = 2640`
- `1300-1100 = 200`
- `(1300-1100)/2 = 100`

[Publication](https://doi.org/10.2174/157489311796904709)
