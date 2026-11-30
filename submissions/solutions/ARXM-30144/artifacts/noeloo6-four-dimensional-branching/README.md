# Unbounded Gilbert–Steiner branching degree in four dimensions

For every integer N ≥ 4 there is an optimal Euclidean single-source Gilbert tree in **four dimensions** with a nonterminal vertex of degree N+3. It has two heavy sinks of mass one and N light sinks of equal positive mass. One may take **any exponent** 1−2/N² ≤ p < 1 and choose the light mass sufficiently small. Thus no bound depending only on the dimension can hold in every dimension d>2. In dimension four the maximum degree grows at least on the order of (1−p)⁻¹ᐟ² as p tends to one. The construction embeds isometrically in every d≥4. The three-dimensional case remains open here.

This answers Cherkashin's dimension-only question immediately following Question 1.2 of the Sofia collection. The earlier albertojrigail catalog contribution gave a lower bound growing with dimension and an upper bound for each fixed exponent. The new construction makes degree unbounded while the dimension stays fixed. The distinct Question 3.3 about rectangles is treated in the accompanying [rectangle proof](RECTANGLE.md). [Sofia source, §1 and §3](https://arxiv.org/pdf/2611.03403) · [Prior catalog contribution](https://github.com/Okidoki9903/unsolved-science/pull/382) · [Cherkashin's earlier paper](https://arxiv.org/abs/2507.13532)

## The optimality test

For each sink i choose mass mᵢ and unit direction eᵢ, and locate its terminal at eᵢ. Locate the sole source at −z, with z a unit vector, and the proposed junction at zero. Write M=Σmᵢ. The sufficient star conditions are

    Σ mᵢᵖ eᵢ = Mᵖ z,
    ‖Σ_{i∈I} mᵢᵖ eᵢ‖ ≤ (Σ_{i∈I}mᵢ)ᵖ   for every sink subset I.

This is the sufficiency direction of Theorem 1.3 of the source, attributed there to Volz, Brazil, Ras, Swanepoel and Thomas. Its calibration is direct. On each edge of a competing arborescence take the sum of the vectors mᵢᵖeᵢ of its downstream sinks. Its dot product with the directed edge displacement is at most the edge cost by the subset inequality. Summing telescopes along each source-to-sink path and gives the same lower bound for all competitors. Every star edge attains equality by balance. The source theorem supplies the reduction to arborescences for single-source concave costs. [Original optimality criterion](https://arxiv.org/pdf/2611.03403#page=2)

## Light directions on a circle

Let u₁,…,u_N be the vertices of a regular N-gon on the unit circle in a two-dimensional plane. Their sum is zero. We need a strict inequality ‖Σ_{I}uᵢ‖ < kᵖ for every subset of size k≥2. For mere unboundedness this follows at once by continuity from p=1: finitely many sums are involved and distinct unit vectors give strict triangle inequality. Here is a quantitative version.

For k≤N/2 a largest norm occurs for k consecutive vertices. Project a maximizing sum on its own unit direction and take the k largest projections on that direction. These are a consecutive arc, with ties at its two ends resolved consecutively. The projected sum cannot decrease. The case of a zero maximum satisfies the desired bound directly. For a consecutive arc, pair distances separated by j steps equal 2 sin(πj/N) ≥ 4j/N. Since k²−‖Σuᵢ‖² equals the sum of squared unordered pair distances, this gives

    ‖Σuᵢ‖²/k² ≤ 1−4(k²−1)/(3N²).

Here Σ_{j=1}^{k−1}(k−j)j² = k²(k²−1)/12. For k≥2 we have k²−1>3 log k (compare at 2 and differentiate). For 0<1−p≤2/N² the displayed upper bound is strictly below 1−2(1−p)log k ≤ k^{-2(1−p)}. For k>N/2 use the complementary sum of the zero-sum polygon. If the complement has size zero or one the strict inequality holds directly.

## Heavy and light directions

Choose orthogonal unit vectors z and v, both perpendicular to the polygon plane. Put n=N, let t>0 be the mass of each light sink, and set

    h = p t^{1−p},       x = [(2+nt)ᵖ−npt]/2,       a = 2^{p−1}.
    Heavy:  e₊ = xz + √(1−x²)v,   e₋ = xz − √(1−x²)v.
    Light:  fᵢ = hz + √(1−h²)uᵢ.

As t decreases to zero, h tends to zero and x tends to a∈(0,1), so all vectors are well defined and distinct for sufficiently small t. The light axial weight is exactly tᵖh=pt. The weighted sum of every sink vector is therefore (2+nt)ᵖz.

Fix a subset of k light sinks with polygon sum U. We verify the **squared** splitting inequality, sorting by the number of heavy sinks.

* **Zero heavy sinks.** After dividing by t^{2p}, the squared norm is k²h²+(1−h²)‖U‖². For k≥2 the limit is strictly less than k^{2p}. For k≤1 equality holds identically.
* **One heavy sink.** For k=0 equality is automatic. For k>0 the squared norm is 1+2xkpt+(kpt)²+t^{2p}(1−h²)‖U‖². Subtract this from (1+kt)^{2p} and divide by t. The limit is **2pk(1−a)>0**, since 2p>1.
* **Two heavy sinks.** The squared norm is [(2+nt)ᵖ−(n−k)pt]²+t^{2p}(1−h²)‖U‖². For k<n subtract it from (2+kt)^{2p} and divide by t. Differentiating the smooth powers at 2 and using t^{2p}=o(t) gives **4ap(n−k)(1−a)>0**. For k=n the transverse part vanishes and the axial part is the full balance identity.

There are finitely many subsets for each n. One positive t works simultaneously for all the strict inequalities. This proves optimality, including splits that take only one heavy edge or almost the entire star. There are n+2 outgoing edges and one incoming edge. Taking n=⌊√(2/(1−p))⌋ for p sufficiently near one gives the asserted growth rate.

## Why the two mass scales matter

For comparison, single-source stars with a bounded ratio ρ between largest and smallest outgoing masses have a dimension-only upper bound for each fixed ρ, uniform in 1/2<p<1. Suppose there are n outgoing unit directions and put δ=1−p, wᵢ=mᵢᵖ/Σmⱼᵖ, μ=Σwᵢeᵢ. Balance and concavity give ‖μ‖≥n^{-δ}. Also wᵢ≥1/(nρ). Thus

    (1/n) Σ ‖eᵢ−μ‖² ≤ ρ(1−‖μ‖²) ≤ 2ρδ log n.

For masses A≥B, concavity gives Aᵖ+Bᵖ−(A+B)ᵖ ≥ (2−2ᵖ)Bᵖ, since (A+B)ᵖ−Aᵖ decreases with A. Subtract the squared two-sink splitting bound from (Aᵖ+Bᵖ)²; the other factor Aᵖ+Bᵖ+(A+B)ᵖ is at least 2Aᵖ. Dividing by AᵖBᵖ yields pairwise squared distances ≥2(2−2ᵖ)≥2δ. At least half of the points lie within 2√(ρδ log n) of μ. Pack disjoint balls of radius √(2δ)/2 about these points inside the enlarged ball. Comparison of d-dimensional volumes gives

    n/2 ≤ (1+2√(2ρ log n))ᵈ.

For fixed d and ρ the right side is sublinear as n→∞. The construction above uses an unbounded mass ratio, consistent with this obstruction.

## Reproduction

Run `python check.py` for a degree-11 example. Eight rational light directions replace the regular polygon, with p=31/32 and t=2⁻⁶⁴. Exact integer-root intervals certify all 1,024 subsets, and a separate minimum-chord check certifies all 27 cardinality classes. `Star.lean` checks the axial and squared-norm identities and the positivity of both mixed first-order coefficients. The arbitrary-degree result, limiting argument and optimality calibration are proved above.
