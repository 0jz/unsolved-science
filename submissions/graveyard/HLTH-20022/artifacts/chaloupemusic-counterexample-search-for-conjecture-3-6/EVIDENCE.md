# HLTH-20022, Conjecture 3.6: counterexample search (none found)

Statement: x_{n+1} = x_n f(x_{n-1}) + h_n, with h_n >= 0 p-periodic and f satisfying A1-A3. The p-periodic solution is globally attracting for every p > 2.

Searched, with no second attractor found:
- f = Pielou b/(1+t), b/(1+t)^0.5, Skellam b(1-e^-t)/t;
- b from 1.2 to 2000, p from 3 to 12, quotas from 1e-4 to 5 (log scale, 30% zeros);
- 64 initial conditions per trial, runs up to 4e4 + 400b steps;
- Newton on the k-fold p-step map (k = 1, 2, 3, 6) with 2x2 multipliers, 1000 trials;
- a drift scan on 75 single- or double-quota Skellam configurations.

Results:
- Pielou and b/(1+t)^0.5: every trial converged.
- Skellam with large b and one nonzero quota: x f(x) ~ b, so the unforced linearisation is a rotation of order 6 with
  |lambda|^2 = 1 - b e^-x*. The orbits sit on a one-parameter family of nearly neutral cycles.
  - The measured drift points to the p-cycle from both sides, about -1e-4 from above and +1e-5 to +4e-8 from below.
  - The cycle determinant is 1/prod(1 + h_n x_{n-1}/(b x_n)) < 1.
  - So this is slow convergence, not a second attractor.

**Trap (why float scans fail here).** In double precision, 1 - e^-x rounds to exactly 1 for x > ~36.7. Skellam's f then
becomes b/t, the neutral family has exactly zero drift, and orbits freeze, for instance at (64.62, 60.0). That produces
false counterexamples.

Not covered: Skellam with b > ~40 and small, unequal quotas, where the drift is below float resolution. Deciding it
needs 60-digit arithmetic along the family.

## Second pass (high precision, 2026-11-30)
- **Where the neutral families live.** With f = b/t, a one-parameter line of fixed points of the lcm(6,p)-step map
  exists only when every nonzero quota sits at phases congruent mod 3, so in practice p in {3, 6, 9, 12}.
  - Unforced, x_n x_{n+3} = b^2, with period 6.
  - The families the float pass reported for p = 4, 5, 7, 8, 11 were artefacts: only one of the two fixed-point
    equations was being solved. A residual check removes them.
- **Exact reduction on the family.** Fix the neutral parameter c, solve the L-step return with Newton on the exact
  Skellam map, and set G(c) = x_{L+1} - c. G was evaluated in 250-digit decimal, which covers e^{-2x} for x <= 150.
  - The first-order Melnikov-type drift matches G to 1e-9 at p = 3.
  - It fails at p = 9, where its leading coefficient cancels and spurious sign changes appear. Do not use it there.
- **Scan.** 247 random configurations: p in {3, 6, 9, 12}, b from 40 to 400, 1 to 3 quotas, quota spacing from 1e-3
  to 1, cycle minimum x between 8 and 150.
  - 106 configurations show exactly one attracting zero of G and no repelling zero.
  - 0 configurations show more than one zero.
  - The other 141 decided nothing: no sign change in the window (63), empty window (10), family not found (68).
- **Not covered:** cycles with minimum x below 8 or above 150; f other than Skellam; an exhaustive scan.
