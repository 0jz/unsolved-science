# A nonredundant information-rate bound for flashing Brownian ratchets

Section III.B asks how to bound the flux and output power using the information acquired per unit **time**, accounting for correlations between repeated actions. Consider an overdamped particle with lifted position Y, phase X=Y mod L, diffusivity D>0 and periodic bounded drifts b₀,b₁. At deterministic measurement times the controller chooses an action C, possibly noisy or history dependent, and holds it until the next decision. The noise on each future segment is Brownian and independent given the physical past. The on/off potential in the source has precisely this form. All information is in nats. [Source §§II.C, III.B](https://arxiv.org/abs/1205.4434)

For any finite measurement grid and horizon T, write Iₜₒₜ for the **sum of new conditional information in the decisions** and let Vₒₚₑₙ(T) be the largest mean displacement per unit time over deterministic open-loop schedules (one may allow all deterministic schedules when taking this supremum). For T an integer multiple of any fixed physical block length τ, the excess velocity obeys

    E[Y_T−Y₀]/T − V_open(T) ≤ √[2(I_tot/T)(σ²/τ + H²/(4T))].                 (1)

The constants σ,H below depend only on L,D,τ and a drift bound B. They do not depend on the number or spacing of observations. The information rate Iₜₒₜ/T can therefore be kept fixed as the actuation grid is refined. For a deterministic initial phase the H²/(4T) term drops out. At fixed opposing load f multiply (1) by f for a rate bound on output power. We also give a linear-in-rate upper bound on load-optimized power for a smooth reflection-symmetric one-particle ratchet. The bounds are upper envelopes, without an optimal-constant claim.

## Why the information in the bound is nonredundant

Let πₖ(c|path through k, past actions) be the actual conditional control kernel and let qₖ(c|past actions) be its marginal predictor in the true experiment P. Construct Q by choosing actions from q, independently of the physical state given past actions; evolve with exactly the same initial law and physical transition kernels as P. Equivalently sample the entire schedule from the true action-sequence marginal **before** drawing the particle trajectory. This is an implementable open-loop comparison. The chain rule cancels the identical conditional physical kernels, giving

    KL(P‖Q) = Σₖ E_P log(πₖ/qₖ) = Σₖ I(Cₖ ; observed physical path through k | earlier actions),

One may take the whole physical past in defining π; for controllers using just the present state and action history the term reduces to the source's I(Cₖ;Xₖ | earlier actions). Independent controller noise is averaged into π. Repeating an already determined action costs zero new information. For deterministic control from the path this sum is the entropy of the action record. Earlier work computes that entropy for a spatially continuous feedback ratchet. Here it controls an improvement against the optimized open-loop physical process. [Cao and Feito](https://arxiv.org/abs/1205.4434) · [Ruiz-Pino et al.](https://arxiv.org/abs/2303.16804)

For Z=Y_T−Y₀ the Gibbs inequality gives λE_P Z≤Iₜₒₜ+log E_Q exp(λZ) for λ>0. Q is a mixture of deterministic schedules, so one may always replace the log moment by the supremum of their log moments. This is already a finite-grid bound computable by open-loop tilted transition kernels, valid beyond Brownian models. To obtain (1) we bound all these moments uniformly per unit physical time. [Relative-entropy response inequality](https://arxiv.org/abs/1804.08250)

## Uniform concentration for open-loop schedules

Take |b|≤B and fix τ>0. The driftless wrapped Brownian transition has density at least m₀=L exp(−L²/(16Dτ))/√(4πDτ) relative to normalized length, by retaining the nearest Gaussian image. Under any bounded deterministic drift schedule, for any event E on one block, Cauchy–Schwarz and Girsanov give P_b(E)≥P₀(E)² exp(−B²τ/(2D)). Indeed the second moment under P_b of the inverse likelihood is at most exp(B²τ/(2D)) by the exponential martingale and bounded quadratic variation. Thus every set of phase length at least L/2 has transition probability at least

    α = (m₀²/4) exp(−B²τ/(2D)).

For an arbitrary set either it or its complement has length at least L/2. Consequently the total variation distance between two transitions with different starting phases is ≤1−α. This bounds the oscillation of the transition operator on functions by 1−α times their oscillation.

For a fixed schedule, let hᵢ(x) denote the expected remaining *displacement* given current phase x at block i. Backwards recursion adds one expected drift integral, whose oscillation is at most 2Bτ, and applies the transition operator to hᵢ₊₁. Since h at the endpoint vanishes, all oscillations are bounded by H=2Bτ/α. The corresponding displacement martingale difference on one block equals a centered Gaussian Brownian increment of variance 2Dτ plus a conditionally centered variable with conditional range at most 2Bτ+H (the integrated drift plus hᵢ₊₁). These variables may be dependent. Conditional Hoeffding and Hölder, with exponents proportional inversely to their respective sub-Gaussian standard deviations, give proxy variance

    σ² = (√(2Dτ) + (2Bτ+H)/2)².

Indeed if the two proxy standard deviations are a,b, use exponents (a+b)/a and (a+b)/b. Iterated conditional expectation gives proxy (T/τ)σ² for the sum. Centering the starting phase's h₀ adds at most H²/4 by the same conditional iteration. Taking the largest deterministic mean inside the open-loop mixture, applying the preceding Gibbs inequality and optimizing λ proves (1). A final partial block satisfies the same single-block bound, giving the same long-time constant. For unrestricted schedules the asymptotic open-loop benchmark can also be approached by repeating long blocks: the possible loss on a fresh block from its starting phase is at most H (with a bounded end correction for incomplete physical blocks).

For a few particles with independent thermal noises and a common flash, condition on the full vector of phases. In the d-dimensional wrapped transition replace m₀ by m₀ᵈ and the drift energy bound by dB². For the center-of-mass displacement the Brownian variance on a block is 2Dτ/d, and its drift remains bounded by B. The same proof yields a finite rate bound for every fixed d.

## Opposing load and optimized power

Let b_c(x)=μ(cF(x)−f), where μ>0 is mobility, |F|≤F₀ and f≥0. Positive mean output requires f≤F₀; choose B=2μF₀ uniformly on this interval. For any periodic force and fixed load, (1) bounds the power gain by f times the velocity bound. Taking a supremum over loads gives a comparison with the load-dependent open-loop power curve. For example its optimized gain is at most F₀ σ√(2R/τ) in the long-time limit when the controller's nonredundant rate is at most R at the load being optimized.

For **smooth odd F** (even periodic potential) one can obtain an O(R) bound on optimized power. Start from a reflection-invariant phase law. Any deterministic flashing schedule gives zero mean displacement at f=0 by reflection. There is a constant a>0, independent of schedule, time and f∈[0,F₀], such that after one block the phase density is at least a times normalized length. This uses the uniform Gaussian lower heat-kernel bound for a uniformly elliptic diffusion with bounded drift: apply it on the line over the last fixed block τ and retain a nearest periodic image. Smoothness in x also ensures differentiability of the scalar stochastic flow in its initial position and load. [Aronson's kernel bounds](https://doi.org/10.1090/S0002-9904-1967-11830-5)

For the same Brownian path the derivative of the lifted final position with respect to f is −μ∫₀ᵀ DₓY_{s,T}(Xₛ) ds, with Y_{s,T} here denoting the flow from s to final time T. This is variation of constants for the linearized scalar equation, valid across deterministic switches. The spatial derivative is positive; the lift increases by L when its input increases by L. Therefore the future flow's derivative averages to one over a uniform input phase, path by path. For s≥τ the current phase density lower bound and independence of future increments imply E DₓY_{s,T}(Xₛ)≥a. At finite T the derivative is bounded by exp(μ‖F′‖∞T), permitting differentiation under expectation. Integrating over load yields V_open(T;f)≤−μa f(1−τ/T). In the long-time limit any achievable power is consequently bounded by

    sup_{f≥0} f [ σ√(2R/τ) − μa f ] = σ²R/(2τμa).

This linear bound uses reflection symmetry and a positive uniform mobility estimate. For an asymmetric potential the earlier load-dependent comparison applies. The source's older per-actuation bounds and the later entropy measurements do not assume this concentration argument. [Per-step flux](https://arxiv.org/abs/cond-mat/0703492) · [Per-step power](https://arxiv.org/abs/cond-mat/0703758)

`python check.py` independently enumerates 1,020 paths in a finite flashing model, checks each likelihood ratio exactly, and compares the replay and direct cumulant calculations for 48 tilted bounds. `FeedbackRate.lean` proves the all-tilts-to-flux inequality, block oscillation induction step and load-optimized envelope. The stochastic physical argument is the proof above.
