# FORM-20148: how large must `n` be in Geelen's Lemma 7.2?

Claim type: **reduction**. The source lists many separate problems. This file answers one of them up to the constant in the exponent and leaves the others untouched.

## Question

J. Geelen, *Some open problems on excluding a uniform matroid*, Advances in Applied Mathematics 41 (2008) 628–637, doi:10.1016/j.aam.2008.05.002. Author copy: <https://www.math.uwaterloo.ca/~jfgeelen/Publications/uniform.pdf>. Section 7, page 634, verbatim (subscripts restored from the PDF text layer):

> Let N_1 and N_2 be matroids on a common ground set. If there is a matroid M and an element e ∈ E(M) such that N_1 = M \ e and N_2 = M / e, then we say that N_2 is an *elementary projection* of N_1 and that N_1 is an *elementary lift* of N_2.

> **Lemma 7.2.** For any positive integer k there is an integer n such that if M is an elementary projection of U_{n,2n}, then M has a U_{k,2k}-minor.

> I do not have a nice proof of Lemma 7.2, but it is not difficult to prove Lemma 7.2 as a corollary of Theorem 6.2. It would be nice to know how large n needs to be as a function of k.

## Result

Let `n(k)` be the least `n` for which the statement of Lemma 7.2 holds (`threshold k` in Lean).

| Lean theorem | Statement |
| --- | --- |
| `hasUniformMinor_of_isElemProj`, `forces` | every `n ≥ C(2k-1, k) + k - 1` with `n ≥ k + 1` works, for all `k ≥ 1` |
| `not_forces` | no `n` with `16 n³ (k⁴ + 1) ≤ C(2k, k)` works, for all `k ≥ 1` |
| `not_forces_of_sq_le` | for `k ≥ 72`, no `n` with `n² ≤ 2^k` works |
| `threshold_bounds` | for `k ≥ 72`: `2^k < n(k)²` and `n(k) ≤ C(2k-1, k) + k - 1 < 4^k` |
| `threshold_le` | `n(k) ≤ C(2k-1, k) + k - 1` for all `k ≥ 2` |
| `threshold_one`, `threshold_two` | `n(1) = 2`, `n(2) = 4` (the upper bound is sharp at `k = 2`) |
| `not_forces_of_le` | `n ≤ k` never works |

So `n(k) = 2^{Θ(k)}`: exponential growth is both sufficient and necessary. The general inequality gives a lower bound of order `(4^k)^{1/3}` up to a polynomial factor. The clean form `2^{k/2}` is weaker.

```lean
def IsUniform {α : Type*} (M : Matroid α) (r m : ℕ) : Prop :=
  M.E.Finite ∧ M.E.ncard = m ∧ ∀ I ⊆ M.E, (M.Indep I ↔ I.ncard ≤ r)

def IsElemProj {α : Type*} (M N : Matroid α) : Prop :=
  ∃ L : Matroid α, ∃ e ∈ L.E, N = L ＼ {e} ∧ M = L ／ {e}

def HasUniformMinor {α : Type*} (M : Matroid α) (r m : ℕ) : Prop :=
  ∃ N : Matroid α, N ≤m M ∧ IsUniform N r m

def Forces (n k : ℕ) : Prop :=
  ∀ (α : Type) (N M : Matroid α), IsUniform N n (2 * n) → IsElemProj M N →
    HasUniformMinor M k (2 * k)

noncomputable def threshold (k : ℕ) : ℕ := sInf {n | Forces n k}

theorem threshold_bounds {k : ℕ} (hk : 72 ≤ k) :
    2 ^ k < threshold k ^ 2 ∧ threshold k ≤ (2 * k - 1).choose k + k - 1 ∧
      (2 * k - 1).choose k + k - 1 < 4 ^ k
```

## Correspondence with the paper

* `Matroid`, `＼`, `／`, `≤m` are Mathlib's matroids, deletion, contraction and minor relation (`N ≤m M` means `N = M ／ C ＼ D` for some sets `C`, `D`).
* `IsUniform M r m` says that `M` is isomorphic to `U_{r,m}`: `m` elements, and a set is independent exactly when it has at most `r` elements. "`M` has a `U_{k,2k}`-minor" means, as in the paper (Section 5), that some minor is isomorphic to `U_{k,2k}`.
* `IsElemProj M N` is the paper's definition word for word, with the larger matroid called `L`. The degenerate cases where `e` is a loop or coloop are allowed by the paper's definition and are covered.
* `Forces n k` quantifies over all types `α` (universe 0) and all elementary projections. The upper bound `hasUniformMinor_of_isElemProj` is universe polymorphic.
* Non-vacuity: `exists_isElemProj` gives, for every `n ≥ 1`, a copy of `U_{n,2n}` with a proper elementary projection. `forces` shows that the set in `threshold` is nonempty, so `sInf` is a true minimum.

## Proof idea

*Upper bound.* Let `L \ e = U_{n,2n}` and `M = L / e`, with `e` neither a loop nor a coloop. If `W` is independent in `M` and `|W| ≤ n - 2`, then at most one element `x` makes `W + x` dependent: otherwise augment `W + e` from `W + x + y` in `L`. Contract an independent set `X` of size `n - 1 - k` and grow `S` one element at a time so that `X ∪ T` is independent for every `T ⊆ S` with `|T| ≤ k`. Each `(k-1)`-subset of `S` forbids at most one element, so at most `C(2k-1, k-1)` elements are forbidden at each step and `n ≥ C(2k-1, k) + k - 1` leaves room.

*Lower bound.* For a family `𝓑` of `(n-1)`-subsets of a `2n`-set with no two members at exchange distance one, the sets `{e} ∪ B`, `B ∈ 𝓑`, are the circuit-hyperplanes of a sparse paving matroid `L` of rank `n` with `L \ e = U_{n,2n}`. A `U_{k,2k}`-minor of `L / e` gives disjoint `X`, `S` with `|X| = n-1-k`, `|S| = 2k` such that no `X ∪ T` with `T` a `k`-subset of `S` is in `𝓑`. Colour all sets randomly with `2n²` colours and let `𝓑` be the sets with colour 0 and no neighbour of colour 0. Each set is selected with probability at least `1/(4n²)`, and sets at exchange distance at least three are selected independently. Inside each cube `(X, S)` there are at least `C(2k,k)/(k⁴+1)` such sets, and there are at most `16^n` cubes. The union bound is done in Lean by exact counting.

## Prior art and searches

* J. Geelen and P. Nelson, *The structure of matroids with a spanning clique or projective geometry*, JCTB 127 (2017), doi:10.1016/j.jctb.2017.05.008, arXiv:1602.05132. Theorem 5.3 states that if `dist(M, N) = 1`, `s ≥ 2` and `M` has a `U_{s2^{4s}, 2s2^{4s}}`-minor, then `N` has a `U_{s,2s}`-minor (read in the TeX source, line 294). That already gives `n(k) ≤ k·16^k` and, by duality, covers lifts. The existence of an exponential upper bound is therefore **not** new. The upper bound here is smaller, sharp for `k = 1, 2`, and has a short self-contained proof.
* No lower bound was found in the searches below.
* Searches, 2026-11-30: the works OpenAlex lists as citing Geelen 2008 (titles scanned) and the four citing Geelen–Nelson 2017. Of these, arXiv:2610.41096 was opened and its text contains no bound on projections. arXiv API for "elementary projection" with matroid, "uniform minor" with matroid, and `U_{s,2s}`. Web searches for an explicit bound on elementary projections of uniform matroids. Matroid Union post "The limits of structure theory?" (2015). `git grep` over `submissions/` for "uniform matroid" and "elementary projection": nothing.
* Not read: "Quadratically Dense Matroids" (2020) and the book chapters in the citation list.

## Checks

* `tools/lean_check.py`: PASS. Only `propext`, `Classical.choice`, `Quot.sound`.
* An independent Python brute force (not part of the submission) confirmed that all 21,854 enumerated circuit families for `n = 4`, `k = 2`, up to relabelling the first circuit, have a `U_{2,4}`-minor, and that the `n = 3` example has none. It also checked the numeric side condition for `72 ≤ k < 400`.

## Scope: what stays open

* The base of the exponent. The bounds here are about `4^{k/3}` and `4^k`, up to polynomial factors.
* Every other problem and conjecture in the paper (1.1, 4.1, 4.2, 4.5, 4.6, 5.3, 5.4, 6.1, 8.2, 9.1–9.6, 10.1–10.5 and so on). Nothing is claimed about them.
