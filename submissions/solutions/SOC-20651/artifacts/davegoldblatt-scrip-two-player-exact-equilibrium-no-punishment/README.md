# Always-trade is an exact two-player equilibrium without bans when players are sufficiently patient

The extract describes Johnson et al.’s discounted repeated game with homogeneous players, a randomly chosen requester, and the minimum-scrip provider rule. It attributes to Johnson et al. an always-trade equilibrium under permanent exclusion after one refusal. For the constructed two-player case, assume independent uniform requester draws, a fixed total of K ≥ 1 scrips, a price of one scrip, requester benefit β, service cost α with β > α > 0, and no availability shocks. A trade requires the requester to hold at least one scrip. A round without trade leaves balances unchanged, yields zero current payoff, and carries no penalty.

Let k be one player’s balance. Under always-trade, each feasible move to a neighboring balance has probability 1/2. At either endpoint, the remaining probability is a self-loop. The stationary distribution is uniform, and the player’s average per-period payoff is g = K(β−α)/(2(K+1)). For the relative value h, write dₖ = h(k+1)−h(k). The boundary equations give d₀ = α+2g and d_{K−1} = β−2g. At interior balances, dₖ−d_{k−1} = 2g−(β−α). These equations give dₖ = α+(K−k)(β−α)/(K+1) for 0 ≤ k < K. Discounted value differences converge to these relative-value differences as δ approaches one. At every feasible service balance, the limiting gain from providing service is dₖ−α > 0. If requesting is optional, the limiting gain from requesting at any k ≥ 1 is β−d_{k−1} = k(β−α)/(K+1) > 0. These gains remain positive at every feasible balance for δ sufficiently close to one. With the other player following always-trade, the prescribed actions therefore maximize the discounted Bellman value in every state, making always-trade a best response for each player. For a constructed pair with K = 1, β = 3, and α = 1, both balances have the same transition probabilities under always-trade, so the discounted value difference is 2. At δ = 3/4, serving gains 1/2 and requesting gains 3/2, so always-trade is an exact equilibrium. At δ = 1/4, serving loses 1/2 relative to refusing, so always-trade fails the equilibrium test.

The equilibrium calculation applies to the specified two-player model. It establishes that two players suffice for an exact equilibrium without a refusal penalty under those assumptions.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `3*(3-1)/(2*(3+1))` | `3/4` | `3/4` |
| `1+3*(3-1)/(3+1)` | `5/2` | `5/2` |
| `1+(3-2)*(3-1)/(3+1)` | `3/2` | `3/2` |
| `(3/4)*2-1` | `1/2` | `1/2` |
| `3-(3/4)*2` | `3/2` | `3/2` |
| `(1/4)*2-1` | `-1/2` | `-1/2` |

### Evidence locations

- Author summary search phrase “use an infinitely repeated game with discounting”.
- Author summary search phrase “If a player selected to provide service refuses to do so even once”.

[Catalog source](https://doi.org/10.1287/opre.2017.1689)
