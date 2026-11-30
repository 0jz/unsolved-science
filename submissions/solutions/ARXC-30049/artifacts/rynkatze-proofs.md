# Deniskin–Benzi, *New results and open problems on subgraph centrality* (arXiv:2111.06944): Open Problems 3 and 4

Notation: SC(i,β) = [e^{βA}]_ii for β > 0, and RC(i,α) = [(I − αA)^{-1}]_ii for α ∈ (0, 1/ρ(A)). An *interlacing value* of vertices i ≠ j is a parameter value where their centralities coincide.

## Problem 4: resolvent interlacing ≤ subgraph interlacing (PROVED)

**Theorem.** Let A be real symmetric, for example the adjacency matrix of any weighted undirected graph, and let i, j be non-cospectral. Then the number of α ∈ (0, 1/ρ) with RC(i,α) = RC(j,α), counted with multiplicity, is at most the number of sign changes of f(β) = SC(i,β) − SC(j,β) on (0,∞). That in turn is at most the number of β > 0 with SC(i,β) = SC(j,β).

**Proof.**
1. *Spectral form of f.* Write f(u) = Σ_k c_k e^{λ_k u}, where the λ_k are the distinct eigenvalues of A, the E_k are their spectral projectors, and c_k = (E_k)_ii − (E_k)_jj. Not every c_k is 0, because i and j are non-cospectral. So f is a nonzero exponential polynomial with real exponents. It has finitely many zeros, and |f(u)| ≤ 2e^{λ_max u}.
2. *Laplace transform.* For x > ρ ≥ λ_max, let F(x) = ∫_0^∞ e^{-xu} f(u) du = Σ_k c_k/(x − λ_k).
3. *Link to RC.* Since 1/(1 − αλ) = x/(x − λ) with x = 1/α, we get RC(i,α) − RC(j,α) = x F(x).
4. *Counting.* The map α ↦ 1/α is a diffeomorphism (0, 1/ρ) → (ρ, ∞), and x > 0. So the RC-interlacing values, with multiplicity, are exactly the zeros of F on (ρ, ∞). F is a nonzero rational function, so these zeros are isolated and have finite multiplicity.

**Lemma (Descartes' rule for Laplace transforms).** Let f be continuous on [0,∞) and not identically zero, with ∫(1+u)^N e^{-xu}|f(u)| du < ∞ for every x > ρ and every N. Suppose f has exactly S sign changes on (0,∞). Then F has at most S zeros on (ρ,∞), counted with multiplicity.

*Proof by induction on S.*
- *S = 0.* Say f ≥ 0. Then f ≥ 0, f ≢ 0 and f is continuous, so F > 0.
- *S ≥ 1.* Let u₁ be a sign change of f. Then h(u) = (u − u₁) f(u) has S − 1 sign changes. Put Φ(x) = e^{u₁x} F(x) = ∫ e^{-x(u−u₁)} f(u) du. Differentiating under the integral gives Φ′(x) = −e^{u₁x} H(x), where H is the transform of h. By induction Φ′ has at most S − 1 zeros, counted with multiplicity. Rolle's theorem, in its multiplicity form, then gives Φ, and hence F, at most S zeros. ∎

Apply the lemma to f = SC(i,·) − SC(j,·). Sign changes ≤ zeros completes the proof. ∎

This is the variation-diminishing property of the Laplace kernel (Pólya–Szegő II, Part V; Karlin, *Total Positivity*).

The same argument applies to any functional centrality whose generating function is a Laplace transform of e^{s} against a positive measure.

Numerical sanity check (`rynkatze-p4check.py`, evidence only): 14,414 non-cospectral vertex pairs in 400 random graphs on 7–11 vertices; never RC-count > SC-count.

## Problem 3: Theorem 2.9 fails for positively weighted digraphs (DISPROVED)

Theorem 2.9 says that non-cospectral vertices have at most d − 1 interlacing values of SC, where d is the number of distinct eigenvalues.

**Counterexample (6 vertices, positive weights).**
- Vertices 0→1→2→0 form a directed 3-cycle with weight 1.
- Vertices 3, 4, 5 carry the circulant B = ¾P + ¼P², i.e. arcs v→v+1 of weight ¾ and v→v+2 of weight ¼.
- Optionally add the arc 2→3 to make the digraph weakly connected. A stays block upper triangular, so the diagonal of e^{βA} does not change.

**Eigenvalues.** The 3-cycle has eigenvalues 1, ω, ω². B has eigenvalues 1 and −½ ± i√3/4. So d = 5.

**Closed form.** Circulants are normal and vertex-transitive, which gives

SC(0,β) − SC(3,β) = (2/3)e^{−β/2}[cos(√3β/2) − cos(√3β/4)] = −(4/3) e^{−β/2} sin(3√3β/8) sin(√3β/8).

This vanishes, with a sign change, at β = 8πk/(3√3) for k = 1, 2, …. So there are infinitely many interlacing values, against the bound d − 1 = 4.

**Not cospectral.** [A²]₀₀ = 0, while [A²]₃₃ = 3/8.

**More generally**, any weight a ∈ (0,1) with a ≠ ½ in place of ¾ works. The authors' remark that the theorem extends to digraphs with real diagonalisable spectrum is therefore the right boundary.

Check (`rynkatze-p3-counterexample.py`): the series value of e^{βA} matches the closed form to about 1e-11 at the first two zeros and at six other points.

*Not done:* a 0/1-weighted, strongly connected example, and Problems 1 and 2 of the paper.
