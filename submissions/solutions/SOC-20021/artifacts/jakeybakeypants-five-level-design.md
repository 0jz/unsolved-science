# A five-level design for Jensen’s 20-run four-factor experiment

Willis A. Jensen’s section 2.6 describes a four-factor quadratic response surface on a ball of radius 1.5. The text specifies 20 runs and explains why more than five settings for each machined factor can be impractical. It asks how to generate a small set of settings while retaining prediction precision and the ability to examine curvature. We use uniform volume to weight prediction locations, independent responses of common variance σ², and ordinary least squares for the complete quadratic. These choices make the prediction objective precise. The number of center replicates is a design choice. [Jensen (2018), section 2.6 and Table 2](https://www.researchgate.net/publication/328371885_Open_problems_and_issues_in_optimal_design)

**Finite result.** The design below uses five settings for each factor, fits the complete quadratic and attains more than 92.54% of the prediction efficiency of the best possible unrestricted 20-run design. The complete quadratic and all four additional pure cubic terms are jointly identifiable. The two runs at the origin provide one degree of freedom for pure experimental error if performed independently. The integrated prediction variance certificate refers to the quadratic fit.

**General result.** Two finite sets of directions on the four-dimensional sphere give a five-level construction at arbitrarily large run counts. With specified multiplicities the angular moments through degree four are exact. The design supports all four pure cubic terms and has relative excess integrated prediction variance of order 1/n² along an explicit sequence of run counts.

## The 20 runs

A = 0.8660 and B = 1.2247 in the physical factor units. Each line gives one independently executed run. Row order is arbitrary.

|Run|Factor 1|Factor 2|Factor 3|Factor 4|
|---:|---:|---:|---:|---:|
|1|−A|−B|0|0|
|2|0|0|−B|−A|
|3|A|0|0|B|
|4|−A|A|0|−A|
|5|B|0|A|0|
|6|−B|0|A|0|
|7|0|A|B|0|
|8|B|0|−A|0|
|9|0|A|−B|0|
|10|0|0|B|−A|
|11|0|B|0|A|
|12|0|−A|A|A|
|13|A|−B|0|0|
|14|0|−A|−A|A|
|15|−B|0|−A|0|
|16|0|−A|0|−B|
|17|A|A|0|−A|
|18|−A|0|0|B|
|19|0|0|0|0|
|20|0|0|0|0|

## Criterion and universal bound

Divide all coordinates by 1.5 to obtain the unit ball. An invertible rescaling of the polynomial basis preserves fitted prediction variance. Let f(u) contain the intercept, four linear terms, four pure squares and six pair products. Set G = Σ f(uᵢ)f(uᵢ)ᵀ and W = E[f(U)f(U)ᵀ] for U uniform in the unit ball. The mean prediction variance divided by σ² is J = tr(WG⁻¹). This uses the variance of the fitted mean. Singular designs have infinite J. For uniform volume, the nonzero coordinate moments needed are E[Uᵢ²] = 1/6, E[Uᵢ⁴] = 1/16 and E[Uᵢ²Uⱼ²] = 1/48 for i ≠ j. They follow by polar integration or the ball moment matrix of Hardin and Sloane. [Hardin and Sloane (1992), equations 1–3](https://neilsloane.com/doc/spher.pdf)

Allow arbitrary nonnegative design masses with total n. Average the design over orthogonal rotations. Convexity of tr(WG⁻¹) in a positive definite G and rotation invariance imply that this can only decrease J. For the convexity, each vᵀG⁻¹v is the supremum over h of 2vᵀh − hᵀGh, and W is a sum of positive outer products. For a rotationally invariant design let T denote squared radius. Replace its radial law with a mass fraction E[T] on the boundary and 1−E[T] at the origin. The intercept, intercept–quadratic block and linear block of G depend only on 1 and E[T]. Odd angular blocks vanish. The quadratic–quadratic block increases by n(E[T]−E[T²]) times a positive semidefinite angular Gram matrix. Thus J decreases or remains constant. This proves that the continuous center–surface comparison applies also to designs that include interior runs.

Write c and b for the continuous masses at the center and boundary, respectively, with c+b=n. For a uniform boundary distribution,

    J(c,b) = 1/(6c) + 23/(3b).

To obtain this expression, use the radial basis 1−r², r² along with four linear functions and nine homogeneous traceless quadratic functions orthonormal on the unit sphere. Orthogonality separates all blocks in G. The radial terms contribute E[(1−r²)²]/c + E[r⁴]/b = 1/(6c)+1/(2b). The four linear and nine traceless quadratic functions contribute (4 E[r²]+9 E[r⁴])/b, with E[r²]=2/3 and E[r⁴]=1/2 under uniform volume. This recovers the four-dimensional specialization of Hardin and Sloane’s formula with the unnormalized Gram matrix used here. The formula and the continuous optimum are classical. [Hardin and Sloane (1992)](https://neilsloane.com/doc/spher.pdf)

Cauchy–Schwarz now gives the unrestricted lower bound

    L_n = (1+√46)²/(6n) ≤ J

for every exact n-run design, even with continuously adjustable settings and arbitrary replication. At n=20 this gives L₂₀ = (47+2√46)/120 ≈ 0.50470550. If J* is the best exact design value, the I-efficiency of a feasible design is J*/J ≥ L₂₀/J.

## Constructing and checking the finite design

On the unit sphere take a = 1/√3 and b = √(2/3). Form all signed permutations of (b,a,0,0) and (a,a,a,0), and add the origin. These two radius-one patterns are available on the same five-level grid because b²+a² = 3a² = 1. The sets contain 48 and 32 directions respectively. For the finite example, an exchange search on these directions and the center selected the listed rows. The displayed physical magnitudes round 1.5a and 1.5b down to four decimal places. The checker evaluates the actual four-decimal design. Search convergence and attainment of the grid optimum are unnecessary for the performance guarantee.

With exact rational Gaussian elimination the design has J ≈ 0.5453720175883298 and L₂₀/J > 0.9254334. To obtain the certified inequality, the executable bounds √46 below by 6.782329 through integer squaring and uses the exact fraction for J. It also verifies all radius constraints, 19 distinct points, each of the five settings in every coordinate, and full rank 19 after adding u₁³ through u₄³ to the 15-column quadratic matrix. For each of the four pure quadratic coefficients in the quadratic model, the standard error is below 0.473σ in the physical factor units. The augmented rank permits individual tests of the four cubic coefficients in the enlarged model when the error assumptions hold, with one residual degree of freedom. It gives no power guarantee for these tests. A symmetric three-level setting {−h,0,h} would have uⱼ³ = h²uⱼ at every run.

## An asymptotically efficient five-level family

Use the ideal unrounded a and b above. At each of the 48 directions in the first set run two replicates and at each of the 32 in the second set run one. This gives 128 boundary observations with orbit masses 3/4 and 1/4. Independent sign symmetry cancels every moment with an odd coordinate exponent. Coordinate symmetry gives E[uᵢ²]=1/4. The within-orbit fourth marginal moments are 5/36 and 1/12, respectively, giving E[uᵢ⁴]=1/8. Expanding (Σuᵢ²)²=1 then gives E[uᵢ²uⱼ²]=1/24 for i≠j. These are precisely the moments of a uniform unit three-sphere in four coordinates through degree four. This construction fits the class of spherical designs used for response surfaces. [Hardin and Sloane (1992)](https://neilsloane.com/doc/spher.pdf)

For m≥1 repeat this entire group of boundary runs m times, let Bₘ=128m, and add Cₘ center replicates where Cₘ is the nearest integer to Bₘ/√46. These exact designs attain J(Cₘ,Bₘ) since their Gram matrix equals that of the continuous angular measure with those same masses. With n=Bₘ+Cₘ, y=Cₘ/n and y*=1/(1+√46), direct simplification yields

    J(Cₘ,Bₘ)/L_n − 1 = (y−y*)²/[y(1−y)].

Rounding gives |Cₘ−ny*| ≤ 1/2, proving the claimed O(n⁻²) excess along this run-count sequence. As L_n ≤ J*, the statement also bounds the excess relative to the best unrestricted exact design at each such n.

To verify identification of the pure cubics in this family, suppose a complete quadratic plus four pure cubics vanishes everywhere on the design. The part odd only in coordinate j isolates αⱼuⱼ+βⱼuⱼ³ by sign averaging. Each coordinate occurs with magnitudes a and b, so both coefficients must vanish. The remaining complete quadratic is identifiable because its information equals that of the continuous center–sphere measure with positive masses, already shown to have full rank. This verifies joint identifiability without increasing the number of permitted settings.

## Scope

Section 2.6 specifies an example and practical constraints, but sets no numerical efficiency threshold and does not require a particular number of center replicates. The 92.54% certificate uses the best unrestricted 20-run quadratic design as its comparator. It does not assert global optimality of the exhibited 20 runs. It addresses the choice of factor settings and leaves the paper’s separate questions about sequential experiments, sample size, robustness and variance components open.
