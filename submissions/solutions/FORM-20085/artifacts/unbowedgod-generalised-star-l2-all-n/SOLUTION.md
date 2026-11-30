# Equality in Pikhurko's inequality (5) for l = 2, every m ≥ 1 and every n ≥ m + 2

Claim type: **reduction** (one case, l = 2, of one remark in a paper with many open problems).
Lean file: `GeneralisedStarTwo.lean` (namespace `BookSaturation`).

## 1. The question, verbatim

O. Pikhurko, *Results and open problems on minimum saturated hypergraphs*, Ars Combin. 72 (2004)
111–127. Read in the author's copy, <https://opikhurko.warwick.ac.uk/E/Pikhurko04ac.pdf> (17 pages,
dated March 25, 2002), not in the journal. Section 4, "Generalised Stars", page 9 of that copy
(formulas transcribed to plain text):

> The graph S_{l,m} = K_l + K̄_m can be viewed as a generalisation of a star K_{1,m}, so we call it
> a *generalised star*.
> The sat-function for S_{1,m} = K_{1,m} was computed by Kászonyi and Tuza [16]:
> sat(n, K_{1,m}) = C(m,2) + C(n−m,2), if m+1 ≤ n ≤ (3m−1)/2; ⌈(m−1)n/2 − m²/8⌉, n ≥ 3m/2. (4)
> Clearly, G + K_{l−1} is S_{l,m}-saturated for any K_{1,m}-saturated graph G. This shows that
> sat(n, S_{l,m}) ≤ sat(n−l+1, K_{1,m}) + C(l−1,2) + (l−1)(n−l+1). (5)
> We can show that this bound is sharp for all sufficiently large n. **(This may be true for *all*
> n ≥ m + l but the author was not able to work this out.)**
>
> **Theorem 11** There is n_0 = n_0(l,m) such that we have equality in (5) for all n ≥ n_0.

S_{2,m} is the book with m pages. For books the same question is Conjecture 1.1 of G. Chen,
R. J. Faudree, R. J. Gould, *Saturation numbers of books*, Electron. J. Combin. 15 (2008) #R118,
page 3: "**Conjecture 1.1** sat(B_p, n) ≥ ||G(n, p)||." They state a proof for n ≥ p³ + p
(Theorem 3.1).

## 2. What is proved

* `sat_generalised_star_two`: for 1 ≤ m and m + 2 ≤ n,
  `sat n (genStar 2 m) = sat (n - 2 + 1) (genStar 1 m) + (2 - 1).choose 2 + (2 - 1) * (n - 2 + 1)`.
  This is equality in (5) with l = 2, with no "n sufficiently large".
* `sat_book_explicit`: the same value in closed form, `kt (n - 1) m + (n - 1)`.
* `book_values`: the closed form printed by Chen, Faudree and Gould for 2||G(n,p)||, all p ≥ 1 and
  n ≥ p + 2. This gives Conjecture 1.1, with equality.
* `sat_star_explicit`: formula (4). This is the known Kászonyi–Tuza theorem, obtained as a
  by-product.
* `exists_saturated_one`, `exists_saturated_two`, `crit_nonvacuous`: non-vacuity. `sat` is attained,
  so it is never the junk value of `sInf ∅`, and the hypothesis bundle `Crit` is satisfiable for all
  m, q ≥ 1.

No `sorry`, no extra axioms, no `native_decide`.

## 3. Definitions against the paper

| Paper | Lean |
|---|---|
| S_{l,m} = K_l + K̄_m (join) | `genStar l m` on `Fin l ⊕ Fin m`: distinct vertices are adjacent iff at least one lies in the l-part |
| "H is F-free but the addition of any extra edge to H violates this property" (p. 1) | `IsSaturated F G := F.Free G ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → F ⊑ (G ⊔ edge u v)`, with Mathlib's not-necessarily-induced containment `⊑` |
| sat(n, F) = min{e(H) : H ∈ SAT(n, F)}, equation (1) | `sat n F = sInf {k \| ∃ G : SimpleGraph (Fin n), IsSaturated F G ∧ G.edgeSet.ncard = k}`, attained by `exists_saturated_one`, `exists_saturated_two` |
| formula (4) | `kt n m`: the test `2 * n + 1 ≤ 3 * m` is n ≤ (3m−1)/2, and `(4 * (m - 1) * n - m ^ 2 + 7) / 8` in ℕ is ⌈(m−1)n/2 − m²/8⌉ (for m = 1 both are 0) |
| C(l−1,2) + (l−1)(n−l+1) at l = 2 | written out literally in the main theorem |

`sat` ranges over all graphs on `Fin n`. Nothing is assumed about degrees, connectivity or the shape
of the saturated graph.

## 4. Proof

Work in the complement H of an S_{2,m}-saturated graph G on n = m + q + 1 vertices (q ≥ 1). Then
`crit_of_saturated` gives:

(a) Vertices u ≠ v that are not adjacent in H satisfy |N(u) ∪ N(v)| ≥ q.

(b) For every edge xy of H: some w adjacent to neither x nor y has |N(x) ∪ N(w)| ≤ q, or the same
with |N(y) ∪ N(w)| ≤ q, or |N(x) ∪ N(y)| ≤ q + 1.

Let D be the set of vertices of H-degree at most q.

**Deficiency lemma** (`deficiency`). Either Σ_{v∈D} (q − d(v)) ≥ q, or H is a disjoint union of
copies of K_{q+1}.

Suppose the sum is less than q. For a partition of D into classes P, let C(P) be the set of common
neighbours of P. Among partitions with Σ(q − |C(P)|) < q (the partition into single vertices is one)
take one with the fewest classes. Merging two classes shows |C(P) ∪ C(Q)| ≥ q + 1 for P ≠ Q. An edge
between P and C(P) can then satisfy (b) in two ways only. They give "strong" links
(P ⊆ C(Q), Q ⊆ C(P), |C(P) ∪ C(Q)| = q + 1) and "arcs" (P ∩ C(Q) = ∅, |P| + |C(Q)| ≤ q,
Q ⊄ C(P)). Counting C(P) by classes shows that every class has a strong partner (`all_strong`), then
a full one with |K| + |C(K)| = q + 1 (`exists_full`), that no arc points into a full class
(`no_arc`), and that K ∪ C(K) is then a complete component (`full_complete`).

**Extremal bound** (`extremal`). High-degree vertices are independent and each misses a vertex of D,
so 2e(H) ≤ a(2q + m − a) with a = |D| − 1. Hence 8e(H) ≤ (2q + m)², and e(H) ≤ qm if 2q ≤ m. In
the clique case m ≥ q + 1 and the bounds are checked directly.

The upper bound is the cone over a K_{1,m}-saturated graph (`cone_saturated`). Attainment of (4) is
proved with explicit band graphs (`band`, `glue`, `exists_star`).

## 5. Attempts to refute the statement

* SAT solver, all 3 ≤ n ≤ 8 and 1 ≤ m ≤ n − 2: the closed form is attained and nothing smaller
  exists.
* All graphs with at most 9 non-isolated vertices in complement form, all l: no violation of the
  bound. This is the only evidence here about l ≥ 3.
* 338,225 random edge-critical complements for l = 2, 4 ≤ n ≤ 15: the deficiency lemma and the bound
  hold. 400 of them were also checked against the definition of saturation by brute force.
* The printed Chen–Faudree–Gould values agree with the closed form for all p < 60, n < 400 (and for
  all p, n by `book_values`).

These are sanity checks. The Lean proof does not depend on them.

## 6. Prior art and searches (30 November 2026)

* Large n: Pikhurko, Theorem 11 (all l). Chen, Faudree and Gould state n ≥ p³ + p for l = 2 and
  n ≥ 4(p + 2b)^b for general b.
* m = 1 is the Erdős–Hajnal–Moon theorem. For small m, Hua, Luo and Peng (DAM 357, 2024,
  introduction) say that sat(n, K_t − L) is known for L "a graph on at most four vertices" (Faudree,
  Gould, *Saturation numbers for nearly complete graphs*, 2012). S_{2,m} is K_{m+2} minus K_m, so
  this may cover m ≤ 4. That paper is closed access: I did not read it and do not know its range
  of n.
* Survey by Currie, Faudree, Faudree and Schmitt, DS19v2 (2021): K_{1,…,1,s} "exactly for n
  sufficiently large" (Pikhurko), then Chen, Faudree and Gould "giving better estimates on n".
* Opened on arXiv: introductions of 2606.22011, 2611.19835 (15 Nov 2026) and 2605.07179; text search
  in 2606.22006 and 2610.34990. 2606.22011 and 2611.19835 describe the value for K_s ∨ pK_1 as known
  for sufficiently large n. 2511.20213 was seen in search results only.
* OpenAlex citation lists of Pikhurko 2004 (54 items) and of Chen, Faudree, Gould 2008 (30 items),
  checked by title. Web searches: "saturation numbers of books conjecture ... all n",
  "generalized book K_s join pK_1 ... small n", "Pikhurko n_0(l,m)". No result for all n ≥ m + l
  was found. Closed-access papers could be checked by title or abstract only.

## 7. Scope and what stays open

Covered: l = 2 only. Not covered: l ≥ 3 in the same remark, and every other open problem of the
paper (Problem 1, Conjectures 2, 12 and 15, the sat(n, T_k) question for k ≥ 4, Tuza's conjecture
(14)). Behague (arXiv:1803.05799) states that Problem 7 is answered there.
