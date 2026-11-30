# Random samples sufficient to identify a Cayley table

Huh's Open Problem 2 asks whether order n log n random observations suffice for exact Cayley-table recovery with a flatness prior. A table entry reveals the product c of a uniformly sampled pair (a,b). A tensor entry reveals only the Boolean answer to a uniformly sampled triple (a,b,c). Under independent sampling with replacement the information-theoretic sample sizes differ by a factor of n. All probability statements below are uniform over the true order-n group as n grows. [Problem 2 and its observation notation](https://arxiv.org/abs/2605.29885)

| Observation | Samples sufficient to identify the table among all labeled group isotopes | Samples necessary even among relabelings of the true group |
| --- | --- | --- |
| Full product of a uniformly random pair | O(n log n) | Ω(n log n) |
| One Boolean entry of the structure tensor | O(n² log n) | Ω(n² log n) |

A group isotope permits separate permutations of the row, column and output alphabets. Our upper bound covers unknown group type and unknown independent labelings. Our lower bound produces distinct, consistent tables even if the abstract group is known. These are identifiability statements. The final section gives their consequence for constrained flatness and an obstruction for real-valued interpolation with a positive soft penalty.

## A nearby isotope has a short relabeling

Use the actual group G to coordinatize the three true alphabets. A competing isotope of a group H can be written with bijections α,β,γ from G to H. Its agreement condition is α(x)β(y)=γ(xy). Write ε for its failure probability on independent uniform x,y. Suppose ε≤1/24. Choose a row x₀ and column y₀ each having failure fraction ≤ε. Write

    f(s) = α(x₀)⁻¹ γ(x₀ s y₀) β(y₀)⁻¹,
    A(s) = α(x₀)⁻¹ α(x₀ s),     B(s) = β(s y₀) β(y₀)⁻¹.

Each of A,B differs from the bijection f on at most εn inputs, by the chosen column and row. The equation A(s)B(t)=f(st) fails with probability ε. Thus f(s)f(t)=f(st) fails with probability δ≤3ε.

For completeness, set Dₛ(y)=f(sy)f(y)⁻¹. For fixed s and uniform independent y,z the two product tests at (sy,z),(y,z) pass simultaneously with probability ≥1−2δ. They imply Dₛ(y)=Dₛ(yz). Since y and yz are independent uniform, the collision probability of Dₛ is at least 1−2δ. Its most probable value ψ(s) has probability at least 1−2δ. In Dₛₜ(y)=Dₛ(ty)Dₜ(y), all three terms attain their modes simultaneously for some y, since 6δ<1. Consequently ψ is a homomorphism. On every s where ψ(s)≠f(s) the test for f fails with conditional probability ≥1−2δ. The disagreement fraction is therefore ρ≤δ/(1−2δ)≤4ε. As f is bijective and agrees with ψ on more than half of G, the image of ψ cannot be a proper subgroup of H. Equal finite orders give an isomorphism. This uses the classical majority correction idea for finite groups. [Nonabelian homomorphism testing](https://people.csail.mit.edu/ronitt/papers/convd.pdf) · [Group-table distance](https://arxiv.org/abs/1107.0133)

Replace A,B,f by ψ and undo the translations in the display. The resulting maps satisfy the exact agreement equation everywhere. Compared to these maps, the supports of the three permutation corrections total at most ℓ≤n(2ε+3ρ)≤14εn. Composing with the inverses of the exact maps expresses the competitor as three permutations of the **true** table with total support at most 14εn. This repair controls the count of close competitors as well as their isomorphism type.

## Uniform upper bounds

Group the close competitors by the smallest total support ℓ of a triple of such permutations. There are at most binom(ℓ+2,2)n^ℓ triples of total support ℓ: choose three support sizes and bound the permutations moving exactly j labels by binom(n,j)j!≤nʲ. No distinct competitor has ℓ=0. Its probability of surviving m pair observations is (1−ε)ᵐ≤exp(−mℓ/(14n)). For example take m=120n log n rounded up. The sum of these bounds over ℓ≥1 tends to zero.

For ε>1/24 there are at most g(n)(n!)³ tables, where g(n) counts isomorphism types. Pyber's enumeration bound gives log g(n)=O((log n)³). Their total survival probability is at most g(n)(n!)³ exp(−m/24)=o(1). For Boolean triple observations a competing table disagrees on exactly two of the n output bits in each different cell. The one-query rejection probability becomes 2ε/n, so the same argument works, for example with 60n² log n queries rounded up. Sampling without replacement only improves these upper bounds. [Pyber's group enumeration theorem](https://annals.math.princeton.edu/1993/137-1/p06)

## Matching lower orders

**Pair observations.** A nonidentity label g appears as x,y or xy with probability 3/n−3/n² by inclusion-exclusion and cancellation. For two distinct nonidentity labels the chance of missing both is 1−6/n+O(1/n²), uniformly; any two constraints on different roles have a unique completing group triple. After m≤(1−η)n log n/3 observations, for fixed 0<η<1, the expected number of missing nonidentity labels grows at least as n^(η+o(1)). Its second factorial moment divided by the square of its mean tends to one because m/n²=o(1). With probability tending to one at least two labels are missing. Simultaneously swapping them in all three alphabets preserves every observation. For n>4 this cannot be an automorphism: it would fix n−2>n/2 elements and its fixed set is a subgroup. Thus another genuine labeled group law fits.

**Scalar observations.** Fix ⌊n/2⌋ disjoint transpositions of labels and let Dᵢ be the scalar positions where the genuinely relabeled table differs from the target. A changed table cell must have its row, column or true product moved, giving at most 6n changed cells and |Dᵢ|≤12n bits. For i≠j a position in Dᵢ∩Dⱼ must contain a label of each pair in two distinct roles. There are at most 6×2×2 choices of roles and labels. At that position the bit is positive in either the original or the i-th table. Each is Latin, so in each table the third coordinate is determined. Hence |Dᵢ∩Dⱼ|≤48.

If m≤c n² log n for any fixed c<1/12, the expected number of unhit Dᵢ is at least ⌊n/2⌋(1−12/n²)ᵐ→∞. For i≠j, put pᵢ=|Dᵢ|/n³. The ratio of the probability of missing both in one draw to (1−pᵢ)(1−pⱼ) is at most 1+O(1/n³) uniformly by the intersection bound. Raising this to m yields 1+o(1). The second-moment bound now gives an unhit Dᵢ with probability tending to one. Each corresponds to a distinct group law for n>4. These ambiguity arguments also exclude uniform high-probability reconstruction by an estimator below the indicated scales: under a uniform prior on distinctly labeled copies of the group every consistent table has the same likelihood, so ambiguity gives conditional success at most one half.

## Consequence for the flatness objective

Huh's full-target constrained complexity Hinf(D) uses a target's full support and exact reconstruction. Among Latin completions D matching the observed products, the target group attains the universal floor; Theorem 10 says precisely the group isotopes attain it. Hence minimizing **that full-target complexity over Latin completions** identifies the unique target at the indicated sample size. This corollary uses a restriction to discrete Latin outputs and does not give an efficient algorithm or a theorem about gradient descent. [Full-objective theorem](https://arxiv.org/abs/2511.23152)

There is also a direct obstruction to literal real-valued exact interpolation for a finite soft penalty L+λH, λ>0. Scale all three factors by s. Each output scales by s³, and the sensitivity penalty scales by s⁴. The same quartic scaling holds for the real-parameter Hessian trace of the squared fit because a trilinear output has zero pure second derivative in every scalar parameter. At an exact tensor fit with p>0 observed ones, write h=λH>0. Positivity follows already from Euler's identity for a nonzero homogeneous output when its gradient is included. The objective along this ray is p(1−s³)²+hs⁴. For s just below one its difference from h is strictly negative (derivative at one is 4h). Thus no exact fit is a local minimizer of this soft objective, even with full observations. Scaling preserves argmax labels. Whether the unrestricted empirical flatness minimizer gives every correct **decoded** label at the table-entry scale remains open.

Run `python check.py` for all 576 order-four isotopes, all 512 order-three observation masks, uniform-count identities, 326 disjoint-swap intersections and a nonabelian majority repair. `Recovery.lean` checks the correction constant and the strict finite-penalty descent. The probabilistic and group arguments are proved above. The existing site spec audit #490 supplies a small-order group-only oracle. [Prior site audit](https://github.com/Okidoki9903/unsolved-science/pull/490)
