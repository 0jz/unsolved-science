# SOC-20016 · Uniform-traffic scaling up to logarithmic factors

## Result

Consider the discrete-time switch in Shah, Tsitsiklis and Zhong (2011), with independent Bernoulli arrivals of rate `ρ/n` at every queue and `δ = 1−ρ`. A causal policy starting empty satisfies, uniformly in time,

```text
E[total backlog] ≤ C n log(2n/δ) / δ
```

for a numerical constant `C`, uniformly in `n ≥ 2` and `0 < ρ < 1`. A deterministic stationary policy attains the same bound on its steady-state mean in the class reachable from empty. The heavy-load comparison below sharpens that mean bound to `O(n log(2n)/δ)` uniformly over all loads. This establishes the uniform-traffic, optimal-policy version of the 2011 joint-scaling conjecture up to one logarithmic factor. The unrestricted arrival-matrix version and the joint-scaling conjecture for MaxWeight remain open here.

The policy is the nested batching construction of [Ameen and Wang (2026), §3.1](https://arxiv.org/html/2610.37521v1), with a depth that grows with load and block lengths chosen to give successive levels a geometric budget. Their Theorem 1 fixes the depth before taking the limit. The argument below controls all the constants that enter when it grows. It uses their deterministic scheduling and residual-count identities and their graph factor criterion (Lemmas 11 and 16). The logarithmic exponent is an upper bound. No matching logarithmic lower bound is claimed.

## Integer block lengths

First assume `δ ≤ 2^−32`. Set `B = ceil(log₂(1/δ))`, `H = ceil(log₂(144n 2^B))`, `k = floor(log₂ B)−2`, `K = 144`, `c = 108`, and `P = 34`. Set

```text
bⱼ = Σ B/2^(i−1) over 1 ≤ i ≤ j
Tⱼ = H 2^(P+floor(bⱼ)+2(j−k)−2)       for 1 ≤ j ≤ k
L₁ = T₁,  Lⱼ = Tⱼ/Tⱼ₋₁                 for 2 ≤ j ≤ k.
```

Here `k ≥ 3` and `8 ≤ B/2^(k−1) < 16`. Since `bⱼ−bⱼ₋₁ = B/2^(j−1) ≥ 8`, each `Lⱼ` for `j≥2` is an integer power of two at least `2^10≥K`. Also `T₁/H=2^(P+B−2k)≥K 2^20`, since `2k≤B` for `B≥32` and `2^P≥K 2^20`. At the top `floor(bₖ)≥2B−16` and `bₖ<2B`, so

```text
K² H/δ² ≤ H 2^(16+2B) ≤ Tₖ ≤ H 2^(32+2B) ≤ 2^34 H/δ².
```

We also have `Tₖ ≤ 2^(8H) ≤ exp(8H)` by `B≤H`, `H≥32` and `H≤2^H`. These bounds apply even when `δ` vanishes faster than any power of `n`.

Use the service counts and initial levels of Ameen–Wang equations (4)–(8), with `H` in place of `h` and the lengths above. In particular, if `d₁=ρT₁` and `dⱼ=Lⱼ aⱼ₋₁` for `j>1`, then for `j<k` set `Sⱼ=floor(dⱼ−c√(TⱼH))` and `aⱼ=dⱼ−Sⱼ`. The initial level is `r+1` with probability `aᵣ/(2ρTᵣ)` for `1 ≤ r ≤ k−2`, and otherwise is 1. The level-`k` service allocation is `Sₖ=δTₖ+Lₖaₖ₋₁`.

## The factor tests with growing depth

Write `mⱼ=(Tⱼ/2) Σ_(r=j)^(k−2) aᵣ/Tᵣ`, `μⱼ=dⱼ−mⱼ`, and `νⱼ=ρTⱼ−mⱼ`. The first quantity is the mean per port of arrivals in a level-`j` block marked above level `j`. Since `c√(TⱼH) ≤ aⱼ ≤ (c+1)√(TⱼH)` and `Lⱼ≥K`, the successive ratios of `aⱼ/Tⱼ` are at most `109/(108√K)<1/10`. Thus `mⱼ ≤ 5aⱼ/9 ≤ 2aⱼ/3`. Also

```text
d₁/a₁ ≥ ρ √(T₁/H)/(c+1) > 8
dⱼ/aⱼ ≥ c √K/(c+1) > 8                 for j ≥ 2
d₁/H ≥ K 2^20/2
dⱼ/H ≥ Kc √(K 2^20)                    for j ≥ 2
```

The initial probabilities sum to less than one since `m₁<ρT₁`. Each `Sⱼ` is positive, and the lower-level allocations in a level-`j` block use exactly `ρTⱼ−aⱼ` slots through level `j` by telescoping. In particular they leave `δTⱼ+aⱼ>0` for higher levels. For each factor test these estimates give `μⱼ ≥ 24aⱼ/9`, `μⱼ−aⱼ/3 ≥ Sⱼ`, `μⱼ ≥ 4608H`, and `aⱼ/9 ≤ νⱼ ≤ Tⱼ`. Here `νⱼ ≥ μⱼ` because prescribed lower-level service is nonnegative.

Conditional on success of all lower tests in the arrival block, eligible degrees are `μⱼ+(N_{v,j}−νⱼ)`, where `N_{v,j}` counts original arrivals through initial level `j` at port `v`. The protected subgraph of arrivals initially marked at level `j` is included regardless of lower-level failures. It has independent binomial edge counts and per-port mean `dⱼ/2≥μⱼ/2` for `j≥2`. For `j=1` use the entire eligible graph, of mean `μ₁`. These are the degree and protected-subgraph hypotheses of Ameen–Wang Lemma 11 with degree tolerance `b=aⱼ/9`. The Chernoff bound and that lemma give a failure probability, apart from failure of a lower test, of at most

```text
4n exp(−aⱼ²/(243νⱼ)) + 4 exp(−μⱼ/96)
≤ 4n exp(−48H) + 4 exp(−48H) ≤ exp(−40H).
```

This is an unconditional bound on the exceptional degree and cut events. It does not condition the arrivals on lower-level success.

A level-`j` arrival block contains `Mⱼ=Σ_(i=1)^j Tⱼ/Tᵢ ≤ 2Tⱼ/T₁` constituent blocks of all levels, since the length ratios are at least 2. By a union bound the probability of any failed test in that tree is at most `Mⱼ exp(−40H)`. Let `Fⱼ` count all unused slots reserved for jobs of that block due to such failures, through level `j<k`. Then `E[Fⱼ]≤TⱼMⱼ exp(−40H)≤2Tₖ² exp(−40H)≤1≤aⱼ`. For the last block, let `Fₖ` count failures only through level `k−1`. Using the same bound on the constituent tests gives `0≤Fₖ≤Tₖ` and `E[Fₖ]≤1≤H`. These bounds need no fixed-depth limits.

## Terminal queue and total population

Write `T=Tₖ` and `Z=max_v N_v(T)−ρT`, where the maximum covers all `2n` ports. The variable `V=max_v |N_v(T)−ρT|` is at most `nT`. Each port count is binomial with mean `ρT`. The threshold `8√(TH)` is at most `ρT` by the lower bound on `T`. A two-sided Chernoff bound gives

```text
E[V²] ≤ 64TH + 4n³T² exp(−64H/3) ≤ 65TH.
```

For the last inequality, divide the second term by `TH` and use `n≤exp(H)`, `T≤exp(8H)`, and `H≥20`. Consequently `0≤E[Z]≤9√(TH)` and `E[Z²]≤65TH`.

The number of matchings formed at the last level is `A=Lₖaₖ₋₁+Z+Fₖ` by the port-count identity and bipartite edge coloring. The blocks give iid values of `A`. The service slack `s=Sₖ−E[A]` satisfies `δT/2≤s≤δT` because `9√(TH)+H≤(9/K+δ/K²)δT≤δT/2`. Also `Var(A)≤2E[Z²]+2E[Fₖ²]≤132TH`. The scalar Lindley queue starting empty has expected pre-insertion length at most `Var(A)/(2s)+s/2≤132H/δ+δT/2` (Ameen–Wang Lemma 10). In particular its arrivals are bounded and its slack is positive.

The deterministic population count works at each finite depth. Level 1 counts at most two blocks of arrivals. For `2≤j≤k`, jobs waiting at level `j`, outside the terminal matching queue, can be charged to at most `2Lⱼ` level-`(j−1)` residual batches. Each such batch has expected size `n(aⱼ₋₁+E[Fⱼ₋₁])≤2naⱼ₋₁` by the port-count identity. The terminal queue has at most `n` jobs per matching, and the pre-insertion count increases by at most `A` upon insertion. Combining these bounds gives

```text
E[total backlog] ≤ n(2T₁+4Σ_(j=2)^(k−1)Lⱼaⱼ₋₁
                      +5Lₖaₖ₋₁+132H/δ+δTₖ).
```

For `j≥2`, the identity `bⱼ−bⱼ₋₁/2=B` gives

```text
Lⱼ aⱼ₋₁ ≤ (c+1)√H Tⱼ/√Tⱼ₋₁
         ≤ (c+1) 2^((P+1)/2) H 2^(B+j−k).
```

The extra factor `2^(1/2)` covers the flooring of `bⱼ₋₁`. Thus the sum of level contributions is bounded by an absolute constant times `H 2^B`, since `Σ_(j=2)^k 2^(j−k)<2`. We also have `T₁≤2^P H 2^B`, `2^B≤2/δ`, and `δTₖ≤2^34 H/δ`. The displayed population bound is therefore `O(nH/δ)=O(n log(2n/δ)/δ)`. The geometric budget is the step that permits a single logarithm when the number of levels grows.

At lighter loads pad the arrivals to uniform load `1−2^−32`. Independently in each slot and queue, add a dummy only when there is no real arrival, with the conditional probability that gives the desired Bernoulli rate. Simulate the higher-load policy and physically serve the real jobs scheduled by it. The real backlog is bounded by the simulated backlog on every sample path. At the fixed gap `2^−32` the bound is `O(n log(2n))`, with an absolute constant, which implies the claimed lighter-load inequality.

## Stationary policies in the 2011 formulation

Let `M` denote the time-uniform expected backlog bound from empty just proved. We show that a deterministic stationary policy attains mean backlog at most `M` in its invariant law on the class reachable from empty. This supplies the policy class used by the original problem. [Shah, Tsitsiklis and Zhong (2011), §§2–3](https://www.mit.edu/~jnt/Papers/J132-11-switch-open.pdf)

Write `c(q)=Σqᵢⱼ` and `L(q)=Σqᵢⱼ²/2`. MaxWeight gives a reference policy under which the expected cumulative cost to first hit zero from any fixed initial state is finite. Indeed, averaging the weights over all full permutation matchings gives `c(q)/n`. With uniform arrival rates, the one-step quadratic drift under MaxWeight is at most `n²/2−δc(q)/n`. Outside a finite set `K={c(q)≤m}`, with integer `m>n³/δ`, the drift is at most `−δc(q)/(2n)`. Summing up to the first visit to `K` bounds the expected cost before that visit by `2nL(q)/δ`. From `K`, try `m` consecutive slots. With fixed positive probability all arrivals are zero, and MaxWeight drains the switch because it serves a packet in each nonempty slot. On failure, the cost during the attempt and its ending state size are uniformly bounded. The expected return cost to `K` is therefore uniformly finite. The geometric tail in the number of attempts proves the claim. Denote this finite expected hitting cost by `W(q)`.

For discount `a∈(0,1)`, let `Vₐ(q)` be the optimal sum of discounted expected costs, and put `hₐ(q)=Vₐ(q)−Vₐ(0)`. The Bellman equation follows by finite-horizon iteration, since `c(Q(t))≤c(q)+tn²` for every policy. Each finite-horizon value is monotone in the queue entries by induction. Hence `hₐ≥0`. Following MaxWeight to zero gives `hₐ(q)≤W(q)`. The causal batching policy bounds `(1−a)Vₐ(0)≤M`. Take a common subsequence as `a↑1` along which these bounded scalars tend to `g≤M` and all `hₐ(q)` tend to finite values `h(q)`. The action set and the next-state support are finite, so the limit of the Bellman equation gives

```text
g + h(q) = c(q) + min_σ E[h((q−σ)⁺+A)].
```

Choose a minimizing matching with the largest count of actual departures. At every nonempty state, this matching serves at least one packet. If a minimizer served none, a singleton matching serving one positive queue would give a coordinatewise smaller next state under each arrival and would also minimize, by monotonicity of `h`. Telescoping the equation from zero and using `h≥0` bounds the expected time-average costs of this deterministic rule by `g`. The averaged queue laws are tight because `c` has finite sublevel sets. Each subsequential limit is invariant by the one-step balance equation and has cost at most `g` by Fatou's lemma. All states reachable from zero can return to zero along a path of positive probability with no arrivals. Zero has a self-loop. Thus the reachable class is irreducible, aperiodic, and positive recurrent, with the claimed stationary mean.

## Dependence on the number of ports alone

The logarithm in the batching bound contains `1/δ`. To connect it to the simultaneous exponent in the original §3, it suffices to treat `δ<n⁻²` separately. The heavy-load comparison below also yields the uniform bound `O(n log(2n)/δ)` for the optimal stationary mean.

Shah, Walton and Zhong proved that a switch with independent Poisson arrivals at per-port load `r` admits a causal slot-boundary scheduling policy with stationary mean at most `n/(1−r)+n(n²+2)`. Their policy uses a stationary augmented state, which can be sampled independently of future arrivals. We include the transfer to Bernoulli arrivals to retain the precise input model. [Shah, Walton and Zhong (2014), Theorem 5.2 and equation (33)](https://devavrat.mit.edu/wp-content/uploads/2017/10/Optimal-queue-size-scaling-in-switched-networks.pdf)

For a real Bernoulli edge-slot arrival `A` of mean `λ=ρ/n`, couple a virtual Poisson count `P` of mean `μ=(1+ρ)/(2n)` by a common uniform quantile, independently over edges and slots. Implement the coupling at slot end by sampling `P` conditional on the realized `A`, and sampling its within-slot arrival times as independent uniforms. At the slot boundary match held real packets, including the new arrival, to as many of these virtual packets as possible. Mark the excess virtual packets as dummy. Begin with only dummies in a stationary virtual switch. Use each subsequent virtual service of a tagged packet to serve its matching real packet. All virtual events needed for that decision lie before the service slot. The real queue count is bounded by the total virtual count plus the unassigned real packets in edge-specific holding queues.

Each holding queue starts empty and obeys `H′=(H+A−P)⁺`, with mean increment `−d=−δ/(2n)`. Writing `I=1{P>0}`, the quantile coupling nests the events `A=1` and `I=1`. Thus `E[(A−I)²]=|λ−(1−exp(−μ))|≤d+μ²/2` and `E[(P−I)²]≤E[P(P−1)]=μ²`. Hence `E[(A−P)²]≤2d+3μ²`. Squared drift gives an expected time-average holding bound `1+3μ²/(2d)`. Starting empty, the holding laws are stochastically nondecreasing by the monotone update and iid increments, so the same bound holds at every time. Summing over edges gives at most `n²+3n/δ`. The virtual load is `r=(1+ρ)/2`. This constructs a causal real policy from empty with time-uniform bound `5n/δ+n²+n(n²+2)`, which is `O(n/δ)` when `δ≤n⁻²`. The preceding stationary-policy argument applies with this bound as `M`.

For `δ≥n⁻²`, the batching logarithm is `O(log(2n))`. Taking the better of the two policies proves the stated logarithmic bound in `n` alone. At `n=1` the work-conserving queue contains at most one packet from empty. Every positive power of `n` eventually dominates a fixed power of `log(2n)`. At fixed load `ρ=1/2`, the last slot's arrivals give the lower bound `n/2`. Therefore, the uniform-traffic specialization of the simultaneous infimum `β₀*` is one. That exponent alone can also be obtained by combining the fixed-depth Ameen–Wang bounds with the heavy-load bound and choosing a sufficiently large fixed depth for each desired power of `n`. The quantitative improvement from growing the depth is a single logarithmic factor across all joint scalings of load and switch size. Section 3 of the 2011 paper also asks about all admissible arrival matrices and about MaxWeight. The upper bound here uses uniform arrivals and a choice of policy. [2011 problem statement, §3](https://www.mit.edu/~jnt/Papers/J132-11-switch-open.pdf) [Ameen and Wang, §1.1 and Theorem 1](https://arxiv.org/html/2610.37521v1)

## Reproduction

Run `python3 jakeybakeypants-check-switch-batching.py` from the artifact directory with Python 3.8 or later. The program constructs the integer blocks and service counts with exact arithmetic and checks the factor-test margins, slot accounting, terminal slack, and backlog bound for 198 rational parameter cases, including gaps as small as a constant times `2⁻¹⁰²⁴`. The proof handles the probabilistic estimates, arbitrary real loads, and the passage to steady state.
