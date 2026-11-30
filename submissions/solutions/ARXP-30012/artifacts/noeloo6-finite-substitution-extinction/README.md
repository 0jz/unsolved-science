# Random finite substitution matrices stop occurring in a fixed positive box

Problem D, equation (18), predicts that the first-two-column counting bound for an n-by-n exponential Riordan matrix is asymptotically attained. For the stated independent uniform positive-integer entries {1,…,r}, the probability is **exactly zero for every n≥4r+1**. Even if r grows arbitrarily with n, the ratio to the proposed equivalent tends to zero uniformly. The result also covers the continuous sampling interpretation and, separately, fixed finite alphabets allowing zero. [Source Problem D](https://arxiv.org/abs/0901.2612) · [Original definition and experiment, §§4.2–4.3](https://arxiv.org/abs/0802.1162)

## The dependency on one subdiagonal

Number rows and columns from zero. In a substitution matrix the kth exponential-generating column is cₖ=gφᵏ/k! modulo zⁿ, with g(0)=1, φ(0)=0 and φ′(0)=1. The first two columns give g=c₀, φ=c₁/c₀ uniquely. Their 2n−3 strict-lower entries are free before constraints on the other columns. Write a=M[1,0], d=M[2,1] and b=φ″(0)=d−2a. Comparing the coefficient one above the leading degree in gφᵏ gives

    M[i,i−1] = Q(i) = i a + binom(i,2) b,     1≤i≤n−1.

Every such entry must stay in [1,r]. For t=⌊(n−1)/2⌋≥1, elimination of b gives

    2t²a = 2(2t−1) Q(t) − (t−1) Q(2t) ≤ 2(2t−1)r.

In particular a<2r/t. If t≥2r this contradicts a≥1. Let D=n(n−1)/2. Among r^(2n−3) first-two-column assignments the fraction satisfying this single requirement is at most min(1,(2t−1)/t²), because a is one of the independent free entries. Each surviving assignment extends to at most one matrix, and there are rᴰ total draws. Consequently

    0 ≤ p(n,r) / r^(2n−3−D) ≤ min(1,(2t−1)/t²) → 0.

This also refutes the conjecture in joint limits where extinction at a fixed cutoff alone would not settle it. The upper cutoff 4r+1 is sufficient; smaller sizes can already be impossible. For a continuous independent draw on an interval there is instead zero probability for n≥4: after conditioning on the first columns, the independent M[3,2] must equal the single value 3(d−a).

## Finite counts and a check against the experiment

At n=4 the only dependent entry is M[3,2]=3(d−a). The number of admissible (a,d) is Σ_{j=1}^h(r−j), with h=⌊r/3⌋. Hence

    p(4,r) = (hr−h(h+1)/2)/r³,       p(4,r) ~ 5/(18r) as r→∞.

For example p(4,3)=2/27 and p(4,10)=3/125. At n=10 and r=10 the source's own first-two-column bound is 10^(17−45)=10⁻²⁸, so its reported 0.0327 is incompatible as a population probability for this discrete exact-equality model. Finite Monte Carlo proportions require separate interpretation. The positive-integer model is the one corresponding to the paper's finite cardinality r and tabulated ranges.

For arbitrary n and r the program enumerates first-two-column assignments only. First recover the EGF coefficients of φ by triangular division; fill column k by multiplying column k−1 by φ and dividing by k in the EGF convention. Keep an assignment precisely when all dependent entries are integers in the box. `brute` is an independent oracle that enumerates entire matrices and checks the cleared polynomial identity k! cₖ c₀^(k−1)=c₁ᵏ directly.

## Other fixed finite alphabets

Let A be any finite bounded real alphabet of size r, sampled independently and uniformly in the lower triangle. If 0∉A, survival is eventually impossible: there are finitely many possibilities for a,b and any fixed nonzero polynomial Q above is unbounded on the positive integers. If 0∈A and r>1, the ratio to the first-two-column bound still tends to zero. Indeed for each fixed h, all sufficiently large valid matrices have g^(j)(0)=φ^(j+1)(0)=0 for 1≤j≤h. Induct on j. After the preceding vanishing the entries of band j are

    M[k+j,k] = ((k+j)!/k!) (g^(j)(0)/j! + k φ^(j+1)(0)/(j+1)!).

There are finitely many possible coefficient pairs, since they are determined by M[j,0] and M[j+1,1] in A. Unless both coefficients vanish the displayed polynomial is unbounded as k increases. Thus, beyond a threshold uniform over this finite alphabet, both must vanish. The first 2h such free entries must be zero, so the limsup of the ratio is at most r^(−2h) for every h. If the alphabet is {0}, the identity always occurs and has probability one.

Run `python count.py` for six complete independent matrix censuses, forty exact size-four counts and forty cutoff checks. `Subdiagonal.lean` verifies the slope elimination, the finite-box contradiction with its inequalities, and the size-four dependency. The generating-series derivation and probabilistic count are given above.
