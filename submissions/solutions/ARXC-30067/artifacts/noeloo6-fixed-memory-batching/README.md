# Ordinary gradient stationarity for fixed-memory AdamW under a finite p-th moment

Section 3 of Yu et al. asks whether the average ordinary gradient ℓ₁ norm of AdamW can match the sign-method rate under heavy-tailed gradient noise. Work in their core case λ=0. We give a positive bound in the clean coordinate-smooth setting when the batch size can be chosen to fit a total oracle budget, and a counterexample uniform over bounded-memory schedules when the batch size is fixed. The remaining comparison includes schedules with memory approaching one as the horizon increases. This is a reduction of the full question. [Source, §§2–4](https://arxiv.org/pdf/2606.23676)

## A growing batch attains the target oracle-budget exponent

Take fixed equal exponential averages β₁=β₂=β∈(0,1), ε=0 and step coefficient ηₜ=η/√(1−βᵗ) in equation (1) of the source. The resulting direction uₜ is the normalized exponentially weighted mean divided by the root normalized second moment (both histories use weights summing to one); define 0/0=0. In particular |uₜᵢ|≤1. Assume the clean global (GC), (HT) with L₁=σ₁=0 and conditionally independent unbiased samples within each batch. Write L=ΣL₀ᵢ, σ=Σσ₀ᵢ, α=(p−1)/p, A=1/(1−√β) and D=√β/(1−√β)². For every T,B≥1,

    (1/T) Σ E‖∇f(xₜ)‖₁ ≤ Δ/(ηT) + (1/2+2D)ηL + 4Aσ B^{-α}.       (1)

Here the second-moment *statistic* is computed from the samples even when its population expectation is infinite. No bound on the true gradients is assumed.

**Proof.** At time t write aₛ=(1−β)β^{t−s}/(1−βᵗ), hᵢ=∇ᵢf(xₜ), and Rᵢ²=Σₛaₛ(gₛᵢ−hᵢ)². The differences between the normalized mean and hᵢ, and between the normalized RMS and |hᵢ|, are each at most Rᵢ by Cauchy–Schwarz and the reverse triangle inequality. Since |uₜᵢ|≤1 and multiplying uₜᵢ by the RMS recovers the normalized mean, hᵢuₜᵢ≥|hᵢ|−2Rᵢ, including zero RMS.

For B independent centered scalar observations with p-th moments bounded by σᵢᵖ, the mean absolute error of their average is at most 2σᵢB^{-α}. Indeed, introduce independent copies by symmetrization and independent random signs for the symmetric differences. The sign-averaged absolute sum is at most its root sum of squares, at most its ℓₚ norm pointwise. Jensen and the triangle inequality in Lᵖ give the bound. Apply this conditionally at each iterate.

The clean (GC) implies ‖∇f(xₛ)−∇f(xₜ)‖₁≤Lη(t−s): first apply weighted Cauchy–Schwarz in the inverse curvature metric, then the forward metric bound and ‖xₛ−xₜ‖∞≤η(t−s). Bound Rᵢ by Σₛ√aₛ |gₛᵢ−hᵢ| and sum coordinates. Since √aₛ≤β^{(t−s)/2}, summing the geometric series and its first moment gives EΣRᵢ≤2AσB^{-α}+DηL. The (GC) descent inequality contributes at most η²L/2 per step. Telescope the expected objective decrease and divide by ηT to obtain (1).

Optimizing η yields Oβ(√(ΔL/T)+σB^{-α}). For a total budget K choose B of order (σ²K/(ΔL))^{p/(3p−2)} and T=⌊K/B⌋. For fixed positive problem scales and sufficiently large K, integer rounding costs only a constant. The resulting ordinary-gradient rate is

    Oβ((ΔL)^{(p−1)/(3p−2)} σ^{p/(3p−2)} K^{−(p−1)/(3p−2)}).

This is the oracle-budget exponent and scale dependence in source equation (2) along this batch schedule. Equation (1) displays the separate iteration and batch terms.

## Fixed batches can fail at every horizon

Fix any finite batch size B≥1, memory refresh floor 0<ρ≤1, stabilizer cap E≥0 and step cap H>0. There is **one** differentiable convex lower-bounded function on the real line with 1-Lipschitz derivative and a bounded unbiased i.i.d.-sample additive oracle such that

    (1/T) Σ E|f′(xₜ)| ≥ μ/2  for every T≥1,

for every deterministic parameter schedule with 0≤β₁,ₜ,β₂,ₜ≤1−ρ, 0≤εₜ≤E and nonnegative nonincreasing step coefficients ηₜ≤H in the source update. The same function and oracle work if those schedules are selected separately for each horizon. The conclusion covers positive memory in both accumulators and all relative orderings of the two memory parameters.

**Drift of a frozen oracle.** Put K₀=4B−1, c=ρ²/[K₀(K₀+E)²], and μ=min(1,c√ρ/2). A single raw draw Y is K₀ with probability (1+μ)/(4B), and −1 otherwise. Its mean is μ. The batch mean G equals −1+4k where k is the count of large draws. Its absolute value is at least one and G² is strictly increasing over its ordered support. Bernoulli's inequality gives Pr[G=−1]≥1/2 and Pr[G=3]≥1/8.

Initially drive Adam's two accumulators with independent copies Gₜ, without changing this law at different x. Denote Uₜ=mₜ/(√vₜ+εₜ). We claim EUₜ≤−c/2. For each past batch i condition on all other batches. Its coefficient b in vₜ is nonnegative, so the inverse denominator is a nonincreasing function of Gᵢ. The covariance with Gᵢ is therefore nonpositive by the independent-copy covariance identity. For the current batch b=1−β₂,ₜ≥ρ. Write its inverse-denominator values at G=−1 and G=3 as 1/(x+ε) and 1/(y+ε). Both x,y≤K₀ and y²−x²=8b; hence their difference is at least 4b/[K₀(K₀+E)²]. The pair (−1,3) and its reversal then give a negative covariance of magnitude at least b/[K₀(K₀+E)²]. The current coefficient in mₜ is at least ρ, so the combined covariance contribution is at most −c. The remaining mean contribution is at most μ/√ρ because the numerator weights sum to at most one and vₜ≥ρ. This proves the claim.

**One corridor for all horizons.** Write Sₙ=Σₜ₌₁ⁿUₜ. Changing batch i changes mₜ by at most 2K₀(1−ρ)^{t−i} and vₜ by at most K₀²(1−ρ)^{t−i} for t≥i (the factor at t=i is one). On v≥ρ the inverse denominator is 1/(2ρ^{3/2})-Lipschitz. Since |mₜ|≤K₀, changing one input changes Sₙ by at most

    C = [2K₀/√ρ + K₀³/(2ρ^{3/2})]/ρ.

McDiarmid's bounded-differences inequality and ESₙ≤−cn/2 give Pr[Sₙ≥J]≤exp(−2(J+cn/2)²/(nC²)). Summing over n gives an upper bound tending to zero as J→∞, uniformly over the schedules: factor out exp(−2Jc/C²) and sum the remaining geometric series exp(−c²n/(2C²)). Choose one finite J>0 making the sum at most 1/2. With probability at least 1/2, every Sₙ≤J. Summation by parts and nonincreasing steps then give Σₜ₌₁ⁿηₜUₜ≤η₁J≤HJ for all n.

Take x₁=0 and define f via f′(x)=min(μ,max(0,x+HJ+μ)), choosing the additive constant so its minimum is zero. The function has a plateau of **constant positive derivative** μ on x≥−HJ, and a finite initial gap μHJ+μ²/2. A stochastic sample at x is f′(x)+Y−μ. While x is in this half-line every sample is exactly Y. On the preceding event, induction shows xₙ₊₁=−ΣηₜUₜ≥−HJ for every n, so its gradient magnitude stays μ. This proves the claimed expectation bound. Bounded noise satisfies every p-moment condition in the source.

## Attribution and verification

Reddi, Kale and Kumar established stochastic nonconvergence counterexamples for Adam, including fixed hyperparameters in a constrained convex setting. The source gives a SignSGD alignment example and a different lower bound for long memory. Pang studies heavy tails with a relaxed stationarity criterion. Here the lower bound is for the **ordinary unconstrained gradient**, uniform over the displayed deterministic schedules, with one horizon-independent smooth problem for each choice of caps and B. An optimal fixed-B schedule that lets memories approach one remains outside this obstruction. [Reddi et al.](https://openreview.net/forum?id=ryQu7f-RZ) · [Yu et al.](https://arxiv.org/abs/2606.23676) · [Pang](https://proceedings.mlr.press/v337/pang26a.html)

Run `python check.py` for 36 exact expected-update inequalities across 1,059 four-batch paths, including unequal and time-varying memory. Integer square-root enclosures bound each real normalized update. `Alignment.lean` formalizes the deterministic alignment comparison, denominator rationalization, a covariance identity and the exponential-tail algebra. The probability and convergence proofs appear above.
