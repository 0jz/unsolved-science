# The pineapple conjecture for every order

**FORM-22048 · M. Tait and J. Tobin, *Three conjectures in extremal spectral graph theory*, J. Combin. Theory Ser. B 126 (2017), arXiv:1606.01916v2 · Conjecture 3 only**

## The question, verbatim

arXiv:1606.01916v2, p. 2:

> **Conjecture 3** (Aouchiche et al 2008 [3]). The connected graph on n vertices that maximizes
> the spectral radius minus the average degree is a pineapple graph.
>
> In this paper, we prove Conjectures 1, 2, and 3, with the caveat that we must assume n is large
> enough in all of our proofs.

p. 13: "Optimization of a cubic polynomial shows that G is a pineapple with clique size ⌈n/2⌉ + 1
(see [3], section 6)." p. 20: "**Theorem 21.** For sufficiently large n, G is a pineapple graph."

Two of the authors of the conjecture (Aouchiche and Hansen, with others) state it as follows in two
GERAD reports (G-2013-12, Conjecture 4.9; repeated in G-2016-90, Conjecture 7, p. 13): "The most irregular connected graph on n
(n ≥ 10) vertices is a pineapple PA(n, q) in which the clique size q is equal to ⌈n/2⌉ + 1." The
original 2008 article (EJOR 191, 661-676) is behind a paywall and was not read.

## What is proved

With λ₁ the largest adjacency eigenvalue, e the number of edges and `irr G = λ₁(G) − 2e(G)/n`:

* `pineapple_conjecture`. For every n ≥ 10 and every connected graph G on n vertices,
  `irr G ≤ irr PA(n, ⌈n/2⌉+1)`, with equality if and only if G is isomorphic to `PA(n, ⌈n/2⌉+1)`.
* `maximizer_is_pineapple`. For every n ≥ 1, every connected graph on n vertices that maximises `irr`
  among connected graphs on n vertices is a pineapple. (Numerically the maximiser is the star for
  n = 4, …, 7 and has clique size 5 for n = 9, so the explicit clique size does need n ≥ 10.)
* `theorem21_effective`. Theorem 21 with "sufficiently large n" replaced by n ≥ 10.

The proof does not use the asymptotic argument of the paper and needs no computer search.

## Proof

Write v ≥ 0 for a Perron vector of G, x for a vertex of largest weight, and μ = |v|²/n, so that
|v|² · irr G = Σ (v_u v_w − μ) over ordered adjacent pairs.

1. **Comparison.** Let H be the graph in which x is joined to everything and two other vertices are
   adjacent iff v_u v_w ≥ μ. Give each u ≠ x a parent p(u), a neighbour closer to x. Charge the edge
   u p(u) to the edge ux of H: v_u v_{p(u)} ≤ v_u v_x. Every edge at x is a parent edge, so every
   other edge uw avoids x, and v_u v_w − μ ≤ max(0, v_u v_w − μ), which is its contribution to H.
   Hence irr G ≤ irr H by Rayleigh. (`bd_ge`, `bd_sum`, `thr_sum_ge`)

2. **Structure.** Either H is a pineapple, or there are a clique C ∋ x with independent complement and
   w ∉ C such that every outside neighbourhood lies in T = N(w) ⊊ C and |T| ≥ 2 (`thr_cases`, `Near`).
   To see this, take w of largest weight among the vertices of degree at least two (other than x)
   that miss a vertex of degree at least two of weight at least v_w.

3. **Near-pineapples lose.** Put f = |C|−1, e = |T|−1, N = n−1−f, M = Σ_{u∉C}(deg u − 1), λ = λ₁(H),
   X = λ(λ+1), normalise the Perron vector of H by 1 at x, and let a be its value on C∖T. Then
   λ ≥ f, 1 ≤ e ≤ f−1, e ≤ M, the edge count is 2e(H) = f(f+1)+2N+2M, and

   * X(1−a) ≤ N + M (entries on C are at most 1);
   * a(λ+1−(f−e))(X−M) ≤ X(1+ea) (entries outside C are at most the one at w).

   Eliminating a gives X·E ≤ Q(X+E) with Q = N+M and E = X(λ−f) − M(1+λ−f+e). Suppose
   nλ − 2e(H) ≥ n²/4 − 3n/2 + 16/5. With s = λ−f, n = 2f+2s+2y−1 and d = (y²+19/20+3s+s²)/2 this
   hypothesis gives E ≥ M(f−1−e)+λd and Q ≤ λ(1+s)+2(s+y−1)−d, and two polynomial inequalities
   (`psi_pos` for M ≥ f−1, `phi_pos` for M ≤ f−2) contradict X·E ≤ Q(X+E). So n·irr H <
   n²/4 − 3n/2 + 16/5 for every near-pineapple, whatever n is (`near_bound`, `core`).

4. **Pineapples.** PA(n, f+1) has λ₁ = f+s where s ≥ 0 and (f+s)(f+s+1)s = (n−1−f)(1+s), so
   n·irr = n²/4 − 3n/2 + 9/4 + ns − (n/2−f+1/2)² (`IsPine.root`). For n ≥ 10 the choice f = ⌈n/2⌉ is
   strictly best (`pine_cmp`) and reaches the bound of step 3 (`pine_ref`); for 4 ≤ n ≤ 9 the star or
   clique size 5 does (`small_ref`; n = 4 uses the sharper bound in `near_bound`).

5. **Uniqueness.** If irr G = irr H, all charges in step 1 are tight. In a pineapple H with a pendant
   vertex the entry at x is strictly largest, so every parent is x, and a pendant vertex pins down
   λ₁(G) = λ₁(H), which rules out ties. Hence G = H (`eq_thr_of_irr_eq`).

## Definitions compared with the source

| Source | Lean |
| --- | --- |
| adjacency matrix A | `adj G`, Mathlib's `SimpleGraph.adjMatrix ℝ` |
| spectral radius λ₁ | `lam1 G = sSup (spectrum ℝ (adj G))`. `lam1_isGreatest` shows it is the largest eigenvalue and `abs_le_lam1` that it bounds every eigenvalue in absolute value |
| average degree d = 2e(G)/n | `avgDegree G = 2 * G.edgeSet.ncard / Fintype.card V` |
| spectral radius minus average degree | `irr G = lam1 G - avgDegree G` |
| connected graph on n vertices | `G : SimpleGraph (Fin n)`, `G.Connected` |
| pineapple: "a clique … on q vertices and an independent set … on the remaining n − q vertices in which each vertex of the independent set is adjacent to a unique and the same vertex of the clique" (G-2016-90, p. 12) | `pineapple n k`: distinct i, j are adjacent iff one of them is 0 or both are below k |
| "is a pineapple" | `Nonempty (G ≃g pineapple n k)` |

With this definition k = 1 and k = 2 both give the star.

Non-vacuity: `pineapple_conjecture` itself proves that the extremal graph is connected;
`exists_maximizer` shows that the hypothesis of `maximizer_is_pineapple` holds for some G for every
n ≥ 1; `near_example` inhabits the auxiliary structure `Near`.

Independent checks (not part of the proof): all labelled connected graphs on 2 to 7 vertices, by direct
eigenvalue computation, and all connected threshold graphs on up to 15 vertices. The maximiser agreed
with the theorem every time.

## Prior art and searches

* Tait and Tobin (2017) state a proof of Conjecture 3 for sufficiently large n, without an explicit bound.
* Ji, Wang and Guo, Discrete Math. Lett. 18 (2026) 142-149 (published 28 October 2026), Conjecture 4.1,
  restate the conjecture with n ≥ 10 and write "For sufficiently large n, the above conjecture was
  proved by Tait and Tobin". They state the weaker bound irr(G) ≤ n/4 − 1 outside a finite list of graphs.
* Liu, Kang and Shan (arXiv:1802.02146) treat uniform hypergraphs and cite the conjecture as proved by
  Tait and Tobin.
* Searches: titles of all 143 OpenAlex records citing the paper, of the 61 OpenAlex records citing
  Aouchiche et al. 2008 (those from 2010 on), and of the 151 Semantic Scholar citing records (filtered by
  keyword); arXiv queries ("Collatz-Sinogowitz", "spectral radius minus", pineapple, irregularity with
  spectral radius, average degree with spectral radius); several web searches. The likely papers were
  opened. No proof for all n, and no explicit bound on n, was found.

## Scope

Only Conjecture 3 is covered, so this is filed as a reduction. For the other two conjectures of the paper:
Lin and Ning (arXiv:1912.11627) state that they prove Conjecture 2 for all n ≥ 2 except n = 6, and Liu, Ning
and Wang (arXiv:2607.19268, 2026) state that they prove Conjecture 1 for all n ≥ 9. Those proofs were not
checked here.

Files: `Pineapple.lean` (Lean 4.36.0, Mathlib v4.36.0; axioms propext, Classical.choice, Quot.sound).
