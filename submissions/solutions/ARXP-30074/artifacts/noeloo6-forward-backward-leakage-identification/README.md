# What a forward–backward multiplicity hump identifies

Giovannini and Ugoccioni report a hump near total multiplicity 40 and ask whether it indicates a phase transition. Within their symmetric negative-binomial clan model, a strict hump **at exactly 40** can occur with two fixed analytic event classes and constant leakage parameters. We give the exact example and a method to separate leakage from changing class composition. When classes share a common negative-binomial shape, a single fixed-multiplicity histogram identifies up to h distinct leakages exactly once n≥4h−2, assuming the common shape is known. The threshold is sharp. These are population identification results; we do not extract physical class parameters from a plot. [Source paper](https://arxiv.org/abs/hep-ph/0301173) · [Underlying clan generating functions](https://arxiv.org/abs/hep-ph/0207217) · [E735 measurement](https://doi.org/10.1016/0370-2693(95)00554-X)

## Physical model and the observable

In one event class let the total charged multiplicity N have negative-binomial shape k>0 and parameter 0<β<1, with mass (k)ₙ(1−β)ᵏβⁿ/n! (rising factorial). A clan assigns each particle to its own hemisphere with probability p∈[1/2,1], and to the other hemisphere otherwise. The two hemispheres of clan origin have equal weights. In the source's symmetric clan law the joint count generating function is

    [(1−β)/(1−β(pu+(1−p)v))]^{k/2}
    × [(1−β)/(1−β((1−p)u+pv))]^{k/2}.

Equivalently, the two independent hemisphere-of-origin intensities are gamma with shape k/2 and the same rate, and the origin counts are conditionally Poisson. Their fraction T is Beta(k/2,k/2), independent of their sum and hence of N. Given N=n,T, the n observed hemisphere labels are independent with forward probability (1−p)+(2p−1)T. This uses the symmetric source model; arbitrary rapidity cuts need not preserve it.

Write F for the forward count and Z=2F−n. For order s≤n define the signed factorial statistic

    K_s(F,n) = [uˢ] (1+u)^F(1−u)^{n−F} / C(n,s).

It averages the product of s signs drawn at distinct particle positions in that event. Odd expectations are zero by symmetry. For x=(2p−1)² and j≥0 with 2j≤n, the exact class moment is

    E[K_{2j}|n] = b_j(k) xʲ,     b_j(k) = ∏_{i=0}^{j−1}(2i+1)/(k+2i+1).

Indeed the conditional sign mean is (2p−1)(2T−1). Integrating its powers gives the beta-factor ratio (2T−1 has density proportional to (1−t²)^{k/2−1} on [−1,1]). Taking s=2 and expanding the square gives E[Z²|n]=n+n(n−1)x/(k+1).

## An analytic hump and a test with two multiplicity bins

Take two geometric total multiplicity laws (k₁=k₂=1), with β₁=4/5 and β₂=22/25. Fix p₁=1 and p₂=1/2. Let the prior weight α of class 1 satisfy

    ((1−α)/α)(3/5) = (14/11)(10/11)^40.

This gives α≈0.95523. Its posterior class weight w(n), conditional on multiplicity n, has odds (1−w(n))/w(n)=(14/11)(11/10)^{n−40}. Therefore

    E[Z²|n] = n + n(n−1)w(n)/2.

At n=39,40,41 the posterior weights are 121/261, 11/25 and 5/12. The corresponding values are approximately 382.529, **383.200**, and 382.667. All parameters can be held constant in collision energy; both generating functions are analytic near (1,1). This reproduces the qualitative local maximum without a phase transition. It is a mathematical counterexample to inferring a transition from the hump alone, not a fit to UA5 or E735.

More generally let Hₙ=(E[Z²|n]−n)/(n(n−1)) for n≥2. Given the two multiplicity laws and mixing prior, Bayes' rule supplies w(n), and

    Hₙ=w(n)c₁+(1−w(n))c₂,    cᵢ=(2pᵢ−1)²/(kᵢ+1).

Two bins n,m with w(n)≠w(m) determine both c's by a 2×2 linear solve; recover pᵢ=(1+√[(kᵢ+1)cᵢ])/2. Every additional bin must lie on the resulting affine line in the (w,H) plane, and 0≤cᵢ≤1/(kᵢ+1). These conditions are necessary and sufficient for reproducing the supplied **second moments** using admissible leakages. Near-equal posterior weights amplify statistical errors in the inversion. Independent and hemisphere-symmetric binomial tracking efficiency changes each class's negative-binomial mean but leaves its k and p unchanged, by thinning the two Poisson intensities. Geometric acceptance that depends on particle kinematics requires a separate acceptance model.

## A sharp band for the inclusive correlation

Let M=Σαᵢμᵢ be the total mean, A=Σαᵢμᵢ²/kᵢ the within-class excess variance, and B=Σαᵢ(μᵢ−M)² the variance of the class means. Then Var N=M+A+B and the mean squared hemisphere imbalance is M+C, where C=Σαᵢμᵢ²xᵢ/kᵢ ranges over the whole interval [0,A]. This follows by averaging the fixed-n identity with E[N(N−1)|i]=μᵢ²(1+1/kᵢ). Substitution in equation (1) of the source gives the exact inclusive range

    B/(2M+2A+B) ≤ b_total ≤ (A+B)/(2M+A+B).

Continuity and the common choice xᵢ=C/A attain every intermediate value when A>0. A single measured inclusive coefficient thus identifies just one weighted sum of leakages. A value outside the band rules out those specified class means, shapes and weights jointly. It cannot on its own single out a new event class as the explanation. The ALICE collaboration reports how inclusive correlation changes with the pseudorapidity gap and window width; those measurements illustrate why matching the acceptance matters before testing a conditional-histogram model. [ALICE measurement](https://arxiv.org/abs/1502.00230)

## Blind separation in one fixed-multiplicity sample

Assume a known common shape k, at most h distinct leakage values, and positive class weights within the chosen bin. The total multiplicity laws can even coincide. Normalize the measured moments by b_j(k). What remains is the ordinary moment sequence mⱼ=Σwᵢxᵢʲ of a probability measure with at most h atoms in [0,1]. The inferred wᵢ are posterior weights in that bin.

For n≥4h−2 the histogram supplies moments m₀,…,m_{2h−1}. These determine the atomic measure uniquely: the difference of two proposed measures has at most 2h distinct support points and zero moments through degree 2h−1. Its Vandermonde matrix is nonsingular, so all signed weights vanish. For computation, the rank r of the h×h matrix (m_{i+j})_{0≤i,j<h} is the number of distinct atoms because it factors as a Vandermonde matrix times positive diagonal weights times its transpose. Solve the order-r moment recurrence for its monic annihilating polynomial, take its roots and solve for the weights. This is the classical finite moment reconstruction step; the physical identification threshold follows from the fact that only even orders carry leakage information.

For two classes let D=m₂−m₁². When D=0 the contrast is constant. Otherwise a=(m₃−m₁m₂)/D and b=am₁−m₂ give the roots of z²−az+b, namely the two squared leakage contrasts. The first moment then gives both weights. Six particles per event suffice at the population level.

The bound is also necessary for a guarantee across all mixtures. Put M=2h−1 and use support grid i/M for 0≤i≤M. Split binomial weights C(M,i)/2^{M−1} between the even and odd indices, giving two probability measures of h atoms apiece. Their moments agree through degree M−1 and differ at M by the M-th finite difference identity. Both are valid physics parameters by setting p=(1+√x)/2. Choose the same total multiplicity law in all classes so these weights also hold within every bin. For n≤4h−3 all even signed moments available in an n-particle histogram agree; odd ones vanish in both models. This implies equality of the **entire** conditional histogram. To see invertibility, the count generating function is E[(1+u)^F(1−u)^{n−F}]=(1−u)ⁿ E[((1+u)/(1−u))^F]; all its coefficients are determined by the signed moments. Equality therefore implies equality of the histogram polynomial in its own argument. This also precludes distinguishing the two witnesses by combining only lower-multiplicity bins having the same class laws.

## Verification and experimental scope

`python check.py` generates conditional histograms independently by summing over the beta-binomial number of particles from forward-origin clans and applying both binomial leakage laws. It verifies 216 signed moments, recovers a two-class contrast polynomial, checks four orders of the indistinguishable-mixture construction and checks the strict maximum at 40. `Leakage.lean` checks the two-bin elimination, two-class variance and cubic recurrence, a fourth-order ambiguity witness, and both strict hump inequalities.

A test on collision events would require fixed-acceptance hemisphere histograms with uncertainties and efficiency information. The paper itself notes the acceptance mismatch and limited data. Our result identifies what those measurements could resolve within the specified class model; it does not determine whether a phase transition occurred in the measured collisions.
