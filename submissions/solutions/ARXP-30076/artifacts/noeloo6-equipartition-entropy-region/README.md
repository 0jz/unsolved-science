# Uncertainty at fixed action marginal and entropy

Conjecture 3.22 of the kime formulation asserts that uniform phases minimize every within-degree-of-freedom uncertainty subject to a lower entropy bound and a prescribed action distribution. For **every strict entropy slack**, smooth second-harmonic perturbations of uniform phases decrease all the uncertainties at once. A fourth-harmonic perturbation also disproves the claimed uniqueness at saturation. We give the exact replacement region and a Gaussian nonidentifiability result for the statistics proposed in Problem 3.18(a). These results concern action-marginal constraints; they do not change the symplectic-orbit floor addressed in #1307 and #1538. [Source §§3.4–3.5](https://arxiv.org/abs/2607.07851)

## Counterexamples with the same measured relative phases

Write (qⱼ,pⱼ)=√(2Jⱼ)(cos θⱼ,sin θⱼ), choosing a sign convention for p that does not affect block determinants. Fix an action density η of finite entropy and positive finite means eⱼ. Uniform independent phases give the entropy maximum Sₘₐₓ=S(η)+n log(2π) and uⱼ=√det Cov(qⱼ,pⱼ)=eⱼ. The entropy deficit of any other state with this marginal is exactly its relative entropy from η times uniform phase measure. Thus the entropy maximum and its uniqueness follow from Gibbs' inequality.

Independently in each mode and independently of J use phase density (1+t cos(2θ))/(2π), 0<|t|<1. Its first circular moment vanishes and its second is t/2. The centered block covariance is diag(eⱼ(1+t/2),eⱼ(1−t/2)), so every uⱼ=eⱼ√(1−t²/4)<eⱼ. The entropy deficit is nD(hₜ‖Haar)≤n t²/2 by log x≤x−1, where H denotes normalized Haar measure. Therefore the counterexample fits any entropy threshold s<Sₘₐₓ for sufficiently small nonzero t. In both states Rⱼₖ=E exp(i(θⱼ−θₖ)) is the identity. At s=Sₘₐₓ only equipartition is feasible and at s>Sₘₐₓ the set is empty.

For nonuniqueness in part (iii), use 1+t cos(4θ) instead. Both relevant circular moments vanish. Choose equal eⱼ=e, for example independent exponential actions. All cross-block covariances vanish, so the full covariance is eI, every global symplectic eigenvalue is e and every uⱼ equals e. This genuinely nonuniform state saturates every floor with the same action marginal. It also fits any strict entropy slack by the same estimate. The semigroup fixed-point assertion with positive angular diffusion survives: at each fixed J the Fourier mode m≠0 decays as exp(−ε|m|²t) times a rotation for action-dependent frequencies. Only the zero mode can be stationary.

## Exact region, including noncentered states

Let D=Sₘₐₓ−s≥0. For four real numbers per mode use the conditional feature vector

    Fⱼ = (√(2Jⱼ)cos θⱼ, √(2Jⱼ)sin θⱼ, Jⱼ cos 2θⱼ, Jⱼ sin 2θⱼ).

For λ∈R^(4n) define the finite function

    A(λ) = Σⱼ Eη log ∫ exp(λⱼ·Fⱼ) dH(θⱼ),
    I(m) = supλ { λ·m − A(λ) }.

These integrals are finite under the first-moment assumption because each conditional log integral is bounded by a constant times √Jⱼ+Jⱼ. The **exact attainable set** of mean feature vectors is {m:I(m)≤D}. For each such m write mⱼ=(x,y,c,d). The exact simultaneous uncertainty region is the image of that set under

    uⱼ = √[(eⱼ+c−x²)(eⱼ−c−y²)−(d−xy)²].

This gives a finite-dimensional variational characterization, including the action weighting missed by unweighted first phase correlations. The action law appears in A only through its one-mode marginals; its cross-mode dependence can matter for properties of the full covariance.

**Proof of exactness.** Among probability measures with action marginal η, define G(m) as the infimum of relative entropy from ηHⁿ subject to EF=m, with infinity for infeasibility. It is convex. Its bounded sublevels are compact: all such measures are tight since η is fixed and angles are compact. The features are uniformly integrable over all these measures by the same fixed-marginal bound, so expectations are continuous under weak convergence by truncation. Relative entropy is lower semicontinuous, yielding attainment on bounded sublevels and lower semicontinuity of G. The conditional Gibbs inequality gives G*(λ)≤A(λ). Equality is attained by independently tilting the conditional angle densities by exp(λⱼ·Fⱼ) and normalizing at each J. The optimizing law has finite entropy cost by the integrable bound. Convex biconjugacy yields G=A*, including boundary points. The determinant formula follows directly from cos²θ=(1+cos 2θ)/2 and 2sinθ cosθ=sin 2θ. This uses the standard Gibbs variational formula on each fixed-action fiber.

For an antipodally symmetric state, x=y=0 and uⱼ²=eⱼ²−(c²+d²). Selecting one mode, its largest feasible radius of the weighted second harmonic is

    sup {v∈[0,eⱼ] : sup_{κ≥0} [κv − Eη log I₀(κJⱼ)] ≤ D}.

Here I₀ is the circle integral of exp(κ cos θ). Phase rotations choose the direction, antipodal averaging removes first moments without increasing relative entropy, and other modes can be left uniform. This is an exact one-dimensional version of the boundary formula.

## Why even concentrated Gaussian phases do not identify u

Problem 3.18(a) asks what can be recovered from R and the means of J. The following family consists entirely of nonsingular Gaussian Cartesian states, with arbitrarily small circular dispersion. Take one mode (Q,P)=(1+σZ, τW) for independent standard normals with σ,τ>0. Its first phase moment is real; call it h(σ,τ). For fixed σ the imaginary part vanishes by reflection, and h is strictly decreasing from 2Φ(1/σ)−1 to zero as τ runs from zero to infinity. Indeed, pair positive and negative values of Q in the integral for Q/√(Q²+τ²W²). The weight difference of their Gaussian densities is strictly positive for Q>0. Continuity and the limits follow by dominated convergence.

Fix any desired resultant ρ∈(0,1), as close to one as desired. There is a unique σ* with 2Φ(1/σ*)−1=ρ. For each 0<σ<σ* choose the unique positive τ giving h=ρ. As σ↑σ*, τ tends to zero by strict monotonicity and continuity (for every fixed positive τ the limiting h is below ρ). Now multiply both coordinates by √(2e/(1+σ²+τ²)). This keeps EJ=e fixed and leaves the phases unchanged. The block uncertainty becomes 2eστ/(1+σ²+τ²). It is positive at every interior σ and approaches zero as σ↑σ*. Therefore the measured statistics cannot even impose a positive lower bound uniform over these Gaussians. Take independent such modes to hold Rⱼₖ=ρ² off diagonal and Rⱼⱼ=1 throughout. All eⱼ can be kept fixed while varying an individual uⱼ. The block-diagonal global symplectic spectrum changes as well (take all modes equal to compare two states). Full phase-and-action observations may distinguish the examples; this result concerns the proposed summaries.

Run `python check.py` for 36 exact harmonic/action witnesses and three separate finite-grid checks of conditional entropy duality. `PhaseRegion.lean` verifies the strict determinant drop and the centered and antipodal block identities. The general attainable-region and Gaussian proofs are provided above.

A companion note answers the entropy-probe and equilibrium-transformation question in §4.9, identifies the prior ellipsoid theorem applicable to §4.8, and gives a four-sphere counterexample to the generalized Kähler conclusion in §4.10. [Entropy rigidity and its limits](entropy-rigidity.md)
