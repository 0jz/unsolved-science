# The two Fig. 2 systems share a .99 load index, and System 1 has a rate-2 limit

Boon and Winands describe two queues with Poisson arrivals at rate .2475 per queue and a one-customer limit per visit. System 1 has deterministic service times of 2 and zero switch-over times. System 2 has deterministic service and switch-over times of 1. The paper reports an exponential rate-2 limit for the scaled total in System 1 and a different simulated distribution in System 2.

In System 1, the combined Poisson arrival rate is .495. Equal service times and zero switch-over times make the total customer count that of a work-conserving M/D/1 queue with service load ρ = .495 × 2 = .99. The heavy-traffic limit of (1 − ρ)N has exponential mean (1 + 0)/2 = .5, using the squared coefficients of variation of Poisson interarrival times and deterministic service times. Its rate is 2. At the simulated load, the M/D/1 stationary mean scaled count, including any customer in service, is (1 − ρ)ρ + ρ²/2 = .49995. In System 2, a cycle serving one customer at each queue takes four time units, including two switch-overs. The offered arrivals per queue during that cycle are .2475 × 4 = .99 against one available service slot. The service load is .495 × 1 = .495. The common .99 load index therefore corresponds to different fractions of time spent serving customers.

The calculation uses the Fig. 2 inputs. The value .49995 is a finite-load model mean, and rate 2 describes the System 1 heavy-traffic limit. The System 2 limit law remains open in the supplied extract.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `2 * .2475` | `.495` | `99/200` |
| `.495 * 2` | `.99` | `99/100` |
| `(1 - .99) * .99 + .99**2 / 2` | `.49995` | `9999/20000` |
| `1 / ((1 + 0) / 2)` | `2` | `2` |
| `.2475 * (1 + 1 + 1 + 1)` | `.99` | `99/100` |
| `.495 * 1` | `.495` | `99/200` |

### Evidence locations

- Article search phrase “an exponential random variable with rate 2”.
- Article search phrase “System 2 has deterministic switch-over times”.

[Catalog source](https://doi.org/10.1007/s11134-022-09770-x) · [Full text](https://pure.uva.nl/ws/files/120928955/Open_problems_for_critically_loaded_k_limited_polling_systems.pdf)
