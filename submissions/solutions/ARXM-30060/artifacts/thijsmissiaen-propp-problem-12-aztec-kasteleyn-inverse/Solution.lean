import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Propp's Problem 12 (arXiv:math/9801060v3): Inverse Kasteleyn Matrix Sum for the Aztec Diamond

This file formally proves **Problem 12** from James Propp's
*"Twenty Open Problems in Enumeration of Matchings"* (arXiv:math/9801060v3):

> Consider the Kasteleyn matrix $K_n$ for the Aztec diamond of order $n$, in which every
> other vertical domino has its sign flipped (that is, the corresponding $1$'s in the
> bipartite adjacency matrix are replaced by $-1$'s). Show that the sum of the entries of
> the matrix inverse of $K_n$ is
> $$\frac{(n-1)(n+3)}{2} - 2^{n-1} + 2.$$

## Proof Overview

1. **Aztec diamond & Kasteleyn matrix (`inAztec`, `WhiteSquare`, `BlackSquare`, `kasteleynWeight`):**
   We define the order-$n$ Aztec diamond directly on $\mathbb{Z} \times \mathbb{Z}$, its
   checkerboard bipartition into $n(n+1)$ white and $n(n+1)$ black squares, and its
   Kasteleyn edge-weight matrix (with $-1$ on vertical edges having a white square above a
   black square, and $+1$ on all other edges). We verify that every $2 \times 2$ face has
   edge-weight product $-1$.
2. **Rotated coordinates (`whiteEquiv`, `blackEquiv`, `Krot`):**
   Rotating by $45^\circ$ (with an $x$-reflection when $n$ is even so checkerboard parity
   aligns uniformly) puts white squares in bijection with $\operatorname{Fin}(n+1) \times
   \operatorname{Fin} n$ and black squares in bijection with $\operatorname{Fin} n \times
   \operatorname{Fin}(n+1)$. In these coordinates, $K_n$ becomes the block bidiagonal
   difference/average operator $K_{\mathrm{rot}}$:
   $$(K_{\mathrm{rot}} v)_{r,s} = \bigl(v_{r,s+1} - v_{r,s}\bigr) + \bigl(v_{r-1,s} + v_{r-1,s+1}\bigr)$$
   (with boundary terms $v_{-1,\cdot} = v_{n,\cdot} = 0$).
3. **Invertibility via iterated forward differences (`Krot_mulVec_injective`):**
   If $K_{\mathrm{rot}} u = 0$, commutativity of the forward difference $\Delta$ and pair-sum
   $A$ yields $\Delta^{r+1} u_r = 0$ for all $0 \le r < n$, hence $\Delta^n u_r = 0$.
   Downward induction from $r = n-1$ to $0$ gives $A u_r = 0$, so
   $0 = (\Delta^n u_r)(0) = (-2)^n u_r(0)$, forcing $u = 0$. Thus $K_n$ is nonsingular for
   every $n \ge 1$ and every ordering of rows and columns.
4. **Explicit Krawtchouk solution (`vSol`, `Krot_mulVec_vSol`):**
   Let $P_q(X) = (1 + X)^{n - q}(1 - X)^q \in \mathbb{Q}[X]$ and $c_n(k, q) = [X^k] P_q(X)$
   be the Krawtchouk coefficients. The polynomial identity $(1+X)P_{q+1}(X) = (1-X)P_q(X)$
   implies that $v(p, q) = \tfrac{1}{2}(1 - c_n(p+1, q))$ satisfies $K_{\mathrm{rot}} v = \mathbf{1}$.
5. **Exact column-sum evaluation (`sum_vSol`, `propp_problem_12`):**
   Every column $(p, q)$ of $K_{\mathrm{rot}}$ sums to $0$ if $q = 0$ and to $2$ if $q > 0$.
   Double-summing $K_{\mathrm{rot}} v = \mathbf{1}$ therefore yields
   $$2 \sum_{p,q} v(p,q) - 2 \sum_{p=0}^{n-1} v(p,0) = n(n+1).$$
   Evaluating $P_0(X) = (1+X)^n$ at $X = 1$ and $X = 0$ gives
   $\sum_{p=0}^{n-1} c_n(p+1, 0) = 2^n - 1$, hence
   $$\sum_{i,j} (K_n^{-1})_{i,j} = \sum_{p,q} v(p,q) = \frac{n(n+1)}{2} + \frac{n+1}{2} - 2^{n-1}
   = \frac{(n-1)(n+3)}{2} - 2^{n-1} + 2.$$
   By $180^\circ$ rotation symmetry, the identical formula holds when vertical edges with a
   black square on top carry $-1$ (`propp_problem_12_alt`).
-/

namespace ProppProblem12

open scoped BigOperators
open Polynomial Matrix

/-! ### 1. The Aztec diamond and its Kasteleyn matrix -/

/-- A grid square `(x, y) ∈ ℤ × ℤ` belongs to the Aztec diamond of order `n` (having `2n` rows
of lengths `2, 4, ..., 2n, 2n, ..., 4, 2`). -/
def inAztec (n : ℕ) (p : ℤ × ℤ) : Prop :=
  (n : ℤ) - 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 3 * (n : ℤ) - 1 ∧
  p.1 - p.2 ≤ (n : ℤ) ∧ p.2 - p.1 ≤ (n : ℤ)

/-- White squares of the checkerboard-colored Aztec diamond of order `n`. -/
def WhiteSquare (n : ℕ) : Type :=
  { p : ℤ × ℤ // inAztec n p ∧ (p.1 + p.2) % 2 = 0 }

/-- Black squares of the checkerboard-colored Aztec diamond of order `n`. -/
def BlackSquare (n : ℕ) : Type :=
  { p : ℤ × ℤ // inAztec n p ∧ (p.1 + p.2) % 2 = 1 }

/-- Kasteleyn edge weight between a white square `w` and a black square `b`:
`+1` on horizontal edges and on vertical edges with black above white (`b.2 = w.2 - 1`),
`-1` on vertical edges with white above black (`b.2 = w.2 + 1`), and `0` otherwise. -/
def kasteleynWeight (w b : ℤ × ℤ) : ℚ :=
  if (b.1 = w.1 + 1 ∧ b.2 = w.2) ∨ (b.1 = w.1 - 1 ∧ b.2 = w.2) ∨ (b.1 = w.1 ∧ b.2 = w.2 - 1) then
    1
  else if b.1 = w.1 ∧ b.2 = w.2 + 1 then
    -1
  else
    0

/-- Alternative sign convention: `-1` on vertical edges with black above white (`b.2 = w.2 - 1`),
and `+1` on all other edges. -/
def kasteleynWeightAlt (w b : ℤ × ℤ) : ℚ :=
  if (b.1 = w.1 + 1 ∧ b.2 = w.2) ∨ (b.1 = w.1 - 1 ∧ b.2 = w.2) ∨ (b.1 = w.1 ∧ b.2 = w.2 + 1) then
    1
  else if b.1 = w.1 ∧ b.2 = w.2 - 1 then
    -1
  else
    0

/-- Sanity check: `kasteleynWeight` satisfies Kasteleyn's clockwise-odd condition around every
`2 × 2` square face `(x, y), (x+1, y), (x+1, y+1), (x, y+1)`: the product of the four edge
weights is `-1`. -/
theorem kasteleynWeight_face_prod (x y : ℤ) :
    ((x + y) % 2 = 0 →
      kasteleynWeight (x, y) (x + 1, y) *
      kasteleynWeight (x + 1, y + 1) (x + 1, y) *
      kasteleynWeight (x + 1, y + 1) (x, y + 1) *
      kasteleynWeight (x, y) (x, y + 1) = -1) ∧
    ((x + y) % 2 = 1 →
      kasteleynWeight (x + 1, y) (x, y) *
      kasteleynWeight (x + 1, y) (x + 1, y + 1) *
      kasteleynWeight (x, y + 1) (x + 1, y + 1) *
      kasteleynWeight (x, y + 1) (x, y) = -1) := by
  constructor <;> intro _ <;> simp [kasteleynWeight] <;> omega

/-! ### 2. Rotated coordinates and block bidiagonal representation `Krot` -/

private def reflectX (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if n % 2 = 1 then p else (2 * (n : ℤ) - 1 - p.1, p.2)

private lemma reflectX_involutive (n : ℕ) (p : ℤ × ℤ) : reflectX n (reflectX n p) = p := by
  unfold reflectX
  split_ifs
  · rfl
  · apply Prod.ext
    · dsimp; omega
    · rfl

private lemma inAztec_reflectX (n : ℕ) (p : ℤ × ℤ) :
    inAztec n (reflectX n p) ↔ inAztec n p := by
  unfold reflectX inAztec
  split_ifs
  · rfl
  · constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> dsimp at * <;> exact ⟨by omega, by omega, by omega, by omega⟩

private lemma kasteleynWeight_reflectX (n : ℕ) (w b : ℤ × ℤ) :
    kasteleynWeight (reflectX n w) (reflectX n b) = kasteleynWeight w b := by
  unfold reflectX kasteleynWeight
  split_ifs <;> simp_all <;> omega

/-- Explicit bijection between `Fin (n + 1) × Fin n` and `WhiteSquare n`. -/
def whiteEquiv (n : ℕ) : Fin (n + 1) × Fin n ≃ WhiteSquare n where
  toFun rs :=
    let raw : ℤ × ℤ := ((rs.1.val : ℤ) + rs.2.val, (n : ℤ) - 1 + rs.1.val - rs.2.val)
    ⟨reflectX n raw, by
      refine ⟨(inAztec_reflectX n raw).mpr ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [raw] <;> omega
      · unfold reflectX
        split_ifs with h <;> dsimp [raw] <;> omega⟩
  invFun w :=
    let raw := reflectX n w.val
    let r : ℤ := (raw.1 + raw.2 - ((n : ℤ) - 1)) / 2
    let s : ℤ := (raw.1 - raw.2 + ((n : ℤ) - 1)) / 2
    have hraw : inAztec n raw := (inAztec_reflectX n w.val).mpr w.2.1
    have hpar : (raw.1 + raw.2 - ((n : ℤ) - 1)) % 2 = 0 := by
      have hw := w.2.2
      dsimp [raw, reflectX] at *
      split_ifs at * <;> omega
    have hr0 : 0 ≤ r := by dsimp [r]; have := hraw.1; omega
    have hrn : r < n + 1 := by dsimp [r]; have := hraw.2.1; omega
    have hs0 : 0 ≤ s := by dsimp [s]; have := hraw.2.2.2; omega
    have hsn : s < n := by dsimp [s]; have := hraw.2.2.1; omega
    (⟨r.toNat, by omega⟩, ⟨s.toNat, by omega⟩)
  left_inv rs := by
    ext
    · dsimp
      rw [reflectX_involutive]
      omega
    · dsimp
      rw [reflectX_involutive]
      omega
  right_inv w := by
    apply Subtype.ext
    have hraw : inAztec n (reflectX n w.val) := (inAztec_reflectX n w.val).mpr w.2.1
    have hpar : ((reflectX n w.val).1 + (reflectX n w.val).2 - ((n : ℤ) - 1)) % 2 = 0 := by
      have hw := w.2.2
      dsimp [reflectX] at *
      split_ifs at * <;> omega
    have h1 : 0 ≤ ((reflectX n w.val).1 + (reflectX n w.val).2 - ((n : ℤ) - 1)) / 2 := by
      have := hraw.1; omega
    have h2 : 0 ≤ ((reflectX n w.val).1 - (reflectX n w.val).2 + ((n : ℤ) - 1)) / 2 := by
      have := hraw.2.2.2; omega
    dsimp
    suffices hraw_eq :
        ((((((reflectX n w.val).1 + (reflectX n w.val).2 - ((n : ℤ) - 1)) / 2).toNat : ℤ) +
            ((((reflectX n w.val).1 - (reflectX n w.val).2 + ((n : ℤ) - 1)) / 2).toNat : ℤ),
          (n : ℤ) - 1 +
            ((((reflectX n w.val).1 + (reflectX n w.val).2 - ((n : ℤ) - 1)) / 2).toNat : ℤ) -
            ((((reflectX n w.val).1 - (reflectX n w.val).2 + ((n : ℤ) - 1)) / 2).toNat : ℤ)) : ℤ × ℤ) =
        reflectX n w.val by
      rw [hraw_eq, reflectX_involutive]
    ext <;> dsimp <;> omega

/-- Explicit bijection between `Fin n × Fin (n + 1)` and `BlackSquare n`. -/
def blackEquiv (n : ℕ) : Fin n × Fin (n + 1) ≃ BlackSquare n where
  toFun pq :=
    let raw : ℤ × ℤ := ((pq.1.val : ℤ) + pq.2.val, (n : ℤ) + pq.1.val - pq.2.val)
    ⟨reflectX n raw, by
      refine ⟨(inAztec_reflectX n raw).mpr ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [raw] <;> omega
      · unfold reflectX
        split_ifs with h <;> dsimp [raw] <;> omega⟩
  invFun b :=
    let raw := reflectX n b.val
    let p : ℤ := (raw.1 + raw.2 - (n : ℤ)) / 2
    let q : ℤ := (raw.1 - raw.2 + (n : ℤ)) / 2
    have hraw : inAztec n raw := (inAztec_reflectX n b.val).mpr b.2.1
    have hpar : (raw.1 + raw.2 - (n : ℤ)) % 2 = 0 := by
      have hb := b.2.2
      dsimp [raw, reflectX] at *
      split_ifs at * <;> omega
    have hp0 : 0 ≤ p := by dsimp [p]; have := hraw.1; omega
    have hpn : p < n := by dsimp [p]; have := hraw.2.1; omega
    have hq0 : 0 ≤ q := by dsimp [q]; have := hraw.2.2.2; omega
    have hqn : q < n + 1 := by dsimp [q]; have := hraw.2.2.1; omega
    (⟨p.toNat, by omega⟩, ⟨q.toNat, by omega⟩)
  left_inv pq := by
    ext
    · dsimp
      rw [reflectX_involutive]
      omega
    · dsimp
      rw [reflectX_involutive]
      omega
  right_inv b := by
    apply Subtype.ext
    have hraw : inAztec n (reflectX n b.val) := (inAztec_reflectX n b.val).mpr b.2.1
    have hpar : ((reflectX n b.val).1 + (reflectX n b.val).2 - (n : ℤ)) % 2 = 0 := by
      have hb := b.2.2
      dsimp [reflectX] at *
      split_ifs at * <;> omega
    have h1 : 0 ≤ ((reflectX n b.val).1 + (reflectX n b.val).2 - (n : ℤ)) / 2 := by
      have := hraw.1; omega
    have h2 : 0 ≤ ((reflectX n b.val).1 - (reflectX n b.val).2 + (n : ℤ)) / 2 := by
      have := hraw.2.2.2; omega
    dsimp
    suffices hraw_eq :
        ((((((reflectX n b.val).1 + (reflectX n b.val).2 - (n : ℤ)) / 2).toNat : ℤ) +
            ((((reflectX n b.val).1 - (reflectX n b.val).2 + (n : ℤ)) / 2).toNat : ℤ),
          (n : ℤ) +
            ((((reflectX n b.val).1 + (reflectX n b.val).2 - (n : ℤ)) / 2).toNat : ℤ) -
            ((((reflectX n b.val).1 - (reflectX n b.val).2 + (n : ℤ)) / 2).toNat : ℤ)) : ℤ × ℤ) =
        reflectX n b.val by
      rw [hraw_eq, reflectX_involutive]
    ext <;> dsimp <;> omega

/-- The Kasteleyn matrix of the order-`n` Aztec diamond in rotated coordinates. -/
def Krot (n : ℕ) : Matrix (Fin (n + 1) × Fin n) (Fin n × Fin (n + 1)) ℚ :=
  fun rs pq =>
    if pq.1.val = rs.1.val ∧ pq.2.val = rs.2.val + 1 then 1
    else if pq.1.val = rs.1.val ∧ pq.2.val = rs.2.val then -1
    else if pq.1.val + 1 = rs.1.val ∧ pq.2.val = rs.2.val then 1
    else if pq.1.val + 1 = rs.1.val ∧ pq.2.val = rs.2.val + 1 then 1
    else 0

lemma kasteleynWeight_eq_Krot (n : ℕ) (rs : Fin (n + 1) × Fin n) (pq : Fin n × Fin (n + 1)) :
    kasteleynWeight (whiteEquiv n rs).val (blackEquiv n pq).val = Krot n rs pq := by
  change kasteleynWeight
      (reflectX n ((rs.1.val : ℤ) + rs.2.val, (n : ℤ) - 1 + rs.1.val - rs.2.val))
      (reflectX n ((pq.1.val : ℤ) + pq.2.val, (n : ℤ) + pq.1.val - pq.2.val)) = Krot n rs pq
  rw [kasteleynWeight_reflectX]
  unfold kasteleynWeight Krot
  split_ifs <;> first | rfl | omega

/-- Zero-padded extension of `v : Fin n × Fin (n + 1) → ℚ` to `ℕ → ℕ → ℚ`. -/
def padVec {n : ℕ} (v : Fin n × Fin (n + 1) → ℚ) (r q : ℕ) : ℚ :=
  if hr : r < n then
    if hq : q < n + 1 then v (⟨r, hr⟩, ⟨q, hq⟩) else 0
  else 0

lemma padVec_of_not_lt {n : ℕ} (v : Fin n × Fin (n + 1) → ℚ) {r q : ℕ} (hr : ¬ r < n) :
    padVec v r q = 0 := by
  simp [padVec, hr]

lemma Krot_mulVec_apply (n : ℕ) (v : Fin n × Fin (n + 1) → ℚ) (r : Fin (n + 1)) (s : Fin n) :
    (Krot n).mulVec v (r, s) =
      (padVec v r.val (s.val + 1) - padVec v r.val s.val) +
      (if 0 < r.val then padVec v (r.val - 1) s.val + padVec v (r.val - 1) (s.val + 1) else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ p : Fin n,
      (∑ q : Fin (n + 1), Krot n (r, s) (p, q) * v (p, q)) =
        (if p.val = r.val then
          v (p, ⟨s.val + 1, by omega⟩) - v (p, ⟨s.val, by omega⟩)
        else 0) +
        (if p.val + 1 = r.val then
          v (p, ⟨s.val, by omega⟩) + v (p, ⟨s.val + 1, by omega⟩)
        else 0) := by
    intro p
    let q0 : Fin (n + 1) := ⟨s.val, by omega⟩
    let q1 : Fin (n + 1) := ⟨s.val + 1, by omega⟩
    have hne : q0 ≠ q1 := by intro h; have := congrArg Fin.val h; dsimp [q0, q1] at this; omega
    have hsum :
        (∑ q : Fin (n + 1), Krot n (r, s) (p, q) * v (p, q)) =
          Krot n (r, s) (p, q0) * v (p, q0) + Krot n (r, s) (p, q1) * v (p, q1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({q0, q1} : Finset (Fin (n + 1))))]
      · rw [Finset.sum_pair hne]
      · intro q _ hq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        have hq0 : q.val ≠ s.val := fun h => hq.1 (Fin.ext h)
        have hq1 : q.val ≠ s.val + 1 := fun h => hq.2 (Fin.ext h)
        simp [Krot, hq0, hq1]
    rw [hsum]
    by_cases h1 : p.val = r.val
    · simp [Krot, q0, q1, h1]
      ring
    · by_cases h2 : p.val + 1 = r.val
      · simp [Krot, q0, q1, h1, h2]
      · simp [Krot, q0, q1, h1, h2]
  simp_rw [hrow, Finset.sum_add_distrib]
  congr 1
  · by_cases hr : r.val < n
    · rw [Finset.sum_eq_single ⟨r.val, hr⟩]
      · simp [padVec, hr, show s.val < n + 1 by omega, show s.val + 1 < n + 1 by omega]
      · intro p _ hp
        have hne : p.val ≠ r.val := fun h => hp (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · simp [padVec, hr]
      · intro p _
        have hne : p.val ≠ r.val := by omega
        simp [hne]
  · by_cases hr0 : 0 < r.val
    · have hr1 : r.val - 1 < n := by omega
      rw [Finset.sum_eq_single ⟨r.val - 1, hr1⟩]
      · simp [padVec, hr0, hr1, show s.val < n + 1 by omega, show s.val + 1 < n + 1 by omega,
              show r.val - 1 + 1 = r.val by omega]
      · intro p _ hp
        have hne : p.val + 1 ≠ r.val := by
          intro h
          apply hp
          exact Fin.ext (show p.val = r.val - 1 by omega)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · simp [hr0]
      · intro p _
        have hne : p.val + 1 ≠ r.val := by omega
        simp [hne]

/-- Column sum of `Krot n`: `0` when `q = 0`, and `2` when `q > 0`. -/
lemma Krot_col_sum (n : ℕ) (pq : Fin n × Fin (n + 1)) :
    (∑ rs : Fin (n + 1) × Fin n, Krot n rs pq) = if pq.2.val = 0 then 0 else 2 := by
  rcases pq with ⟨p, q⟩
  rw [Fintype.sum_prod_type]
  let r0 : Fin (n + 1) := ⟨p.val, by omega⟩
  let r1 : Fin (n + 1) := ⟨p.val + 1, by omega⟩
  have hrne : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  have houter :
      (∑ r : Fin (n + 1), ∑ s : Fin n, Krot n (r, s) (p, q)) =
        (∑ s : Fin n, Krot n (r0, s) (p, q)) + (∑ s : Fin n, Krot n (r1, s) (p, q)) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({r0, r1} : Finset (Fin (n + 1))))]
    · rw [Finset.sum_pair hrne]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hr0 : p.val ≠ r.val := fun h => hr.1 (Fin.ext h.symm)
      have hr1 : p.val + 1 ≠ r.val := fun h => hr.2 (Fin.ext h.symm)
      apply Finset.sum_eq_zero
      intro s _
      simp [Krot, hr0, hr1]
  rw [houter]
  have hs_r0 : (∑ s : Fin n, Krot n (r0, s) (p, q)) =
      (if 0 < q.val then (1 : ℚ) else 0) + (if q.val < n then (-1 : ℚ) else 0) := by
    have hterm : ∀ s : Fin n, Krot n (r0, s) (p, q) =
        (if s.val + 1 = q.val then (1 : ℚ) else 0) + (if s.val = q.val then (-1 : ℚ) else 0) := by
      intro s
      unfold Krot
      change (if p.val = p.val ∧ q.val = s.val + 1 then (1 : ℚ)
        else if p.val = p.val ∧ q.val = s.val then -1
        else if p.val + 1 = p.val ∧ q.val = s.val then 1
        else if p.val + 1 = p.val ∧ q.val = s.val + 1 then 1
        else 0) = _
      by_cases h1 : s.val + 1 = q.val
      · rw [← h1]; simp
      · by_cases h2 : s.val = q.val
        · rw [← h2]; simp
        · have h1' : ¬ (q.val = s.val + 1) := fun h => h1 h.symm
          have h2' : ¬ (q.val = s.val) := fun h => h2 h.symm
          simp [h1, h2, h1', h2']
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · by_cases hq : 0 < q.val
      · have hql : q.val - 1 < n := by omega
        rw [Finset.sum_eq_single ⟨q.val - 1, hql⟩]
        · simp [hq, show q.val - 1 + 1 = q.val by omega]
        · intro s _ hs
          have hne : s.val + 1 ≠ q.val := by
            intro h
            apply hs
            exact Fin.ext (show s.val = q.val - 1 by omega)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · simp [hq]
        · intro s _
          have hne : s.val + 1 ≠ q.val := by omega
          simp [hne]
    · by_cases hq : q.val < n
      · rw [Finset.sum_eq_single ⟨q.val, hq⟩]
        · simp [hq]
        · intro s _ hs
          have hne : s.val ≠ q.val := fun h => hs (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · simp [hq]
        · intro s _
          have hne : s.val ≠ q.val := by omega
          simp [hne]
  have hs_r1 : (∑ s : Fin n, Krot n (r1, s) (p, q)) =
      (if q.val < n then (1 : ℚ) else 0) + (if 0 < q.val then (1 : ℚ) else 0) := by
    have hterm : ∀ s : Fin n, Krot n (r1, s) (p, q) =
        (if s.val = q.val then (1 : ℚ) else 0) + (if s.val + 1 = q.val then (1 : ℚ) else 0) := by
      intro s
      unfold Krot
      change (if p.val = p.val + 1 ∧ q.val = s.val + 1 then (1 : ℚ)
        else if p.val = p.val + 1 ∧ q.val = s.val then -1
        else if p.val + 1 = p.val + 1 ∧ q.val = s.val then 1
        else if p.val + 1 = p.val + 1 ∧ q.val = s.val + 1 then 1
        else 0) = _
      by_cases h1 : s.val = q.val
      · rw [← h1]; simp
      · by_cases h2 : s.val + 1 = q.val
        · rw [← h2]; simp
        · have h1' : ¬ (q.val = s.val) := fun h => h1 h.symm
          have h2' : ¬ (q.val = s.val + 1) := fun h => h2 h.symm
          simp [h1, h2, h1', h2']
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · by_cases hq : q.val < n
      · rw [Finset.sum_eq_single ⟨q.val, hq⟩]
        · simp [hq]
        · intro s _ hs
          have hne : s.val ≠ q.val := fun h => hs (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · simp [hq]
        · intro s _
          have hne : s.val ≠ q.val := by omega
          simp [hne]
    · by_cases hq : 0 < q.val
      · have hql : q.val - 1 < n := by omega
        rw [Finset.sum_eq_single ⟨q.val - 1, hql⟩]
        · simp [hq, show q.val - 1 + 1 = q.val by omega]
        · intro s _ hs
          have hne : s.val + 1 ≠ q.val := by
            intro h
            apply hs
            exact Fin.ext (show s.val = q.val - 1 by omega)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · simp [hq]
        · intro s _
          have hne : s.val + 1 ≠ q.val := by omega
          simp [hne]
  rw [hs_r0, hs_r1]
  by_cases hq0 : q.val = 0
  · simp only [hq0, lt_self_iff_false, ↓reduceIte, zero_add, add_zero]
    split_ifs <;> ring
  · have hqp : 0 < q.val := by omega
    simp only [hq0, hqp, ↓reduceIte]
    split_ifs <;> ring

/-! ### 3. Invertibility of `Krot n` via iterated forward differences -/

/-- Iterated forward difference operator `(Δ^k f)(q)`. -/
def fwdDiff : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, q => f q
  | k + 1, f, q => fwdDiff k f (q + 1) - fwdDiff k f q

lemma fwdDiff_succ_right (k : ℕ) (f : ℕ → ℚ) (q : ℕ) :
    fwdDiff (k + 1) f q = fwdDiff k (fun j => f (j + 1) - f j) q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    conv_lhs => unfold fwdDiff
    rw [ih (q + 1), ih q]
    rfl

lemma fwdDiff_congr {k q : ℕ} {f g : ℕ → ℚ}
    (h : ∀ j, q ≤ j → j ≤ q + k → f j = g j) :
    fwdDiff k f q = fwdDiff k g q := by
  induction k generalizing q with
  | zero => exact h q le_rfl le_rfl
  | succ k ih =>
    simp only [fwdDiff]
    rw [ih (fun j hj1 hj2 => h j (by omega) (by omega)),
        ih (fun j hj1 hj2 => h j (by omega) (by omega))]

lemma fwdDiff_neg (k : ℕ) (f : ℕ → ℚ) (q : ℕ) :
    fwdDiff k (fun j => -f j) q = -fwdDiff k f q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih]
    ring

lemma fwdDiff_add (k : ℕ) (f g : ℕ → ℚ) (q : ℕ) :
    fwdDiff k (fun j => f j + g j) q = fwdDiff k f q + fwdDiff k g q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih]
    ring

lemma fwdDiff_shift (k : ℕ) (f : ℕ → ℚ) (q : ℕ) :
    fwdDiff k (fun j => f (j + 1)) q = fwdDiff k f (q + 1) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih]

lemma fwdDiff_zero_of_le {n k m : ℕ} {f : ℕ → ℚ} (hkm : k ≤ m)
    (hk : ∀ q, k + q ≤ n → fwdDiff k f q = 0) :
    ∀ q, m + q ≤ n → fwdDiff m f q = 0 := by
  induction hkm with
  | refl => exact hk
  | @step m _ ih =>
    intro q hq
    simp only [fwdDiff]
    rw [ih (q + 1) (by omega), ih q (by omega), sub_self]

lemma fwdDiff_of_alt {n : ℕ} {f : ℕ → ℚ}
    (halt : ∀ s < n, f s + f (s + 1) = 0) :
    ∀ k q, k + q ≤ n → fwdDiff k f q = (-2 : ℚ) ^ k * f q := by
  intro k
  induction k with
  | zero =>
    intro q _
    simp [fwdDiff]
  | succ k ih =>
    intro q hq
    simp only [fwdDiff]
    rw [ih (q + 1) (by omega), ih q (by omega)]
    have hstep : f (q + 1) = -f q := by
      have := halt q (by omega)
      linarith
    rw [hstep, pow_succ]
    ring

/-- The rotated Kasteleyn matrix `Krot n` has trivial kernel for every `n ≥ 1`. -/
theorem Krot_mulVec_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (Krot n).mulVec := by
  intro u₁ u₂ hEq
  let u : Fin n × Fin (n + 1) → ℚ := u₁ - u₂
  have hu : (Krot n).mulVec u = 0 := by
    change (Krot n).mulVec (u₁ - u₂) = 0
    rw [Matrix.mulVec_sub, hEq, sub_self]
  suffices hzero : u = 0 from sub_eq_zero.mp hzero
  -- Extract the three block equations on `padVec u`:
  have h0 : ∀ s < n, padVec u 0 (s + 1) - padVec u 0 s = 0 := by
    intro s hs
    have h := congrFun hu (⟨0, by omega⟩, ⟨s, hs⟩)
    rw [Krot_mulVec_apply] at h
    simpa using h
  have hmid : ∀ r, r + 1 < n → ∀ s < n,
      padVec u (r + 1) (s + 1) - padVec u (r + 1) s = -(padVec u r s + padVec u r (s + 1)) := by
    intro r hr s hs
    have h := congrFun hu (⟨r + 1, by omega⟩, ⟨s, hs⟩)
    rw [Krot_mulVec_apply] at h
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Pi.zero_apply] at h
    linarith
  have hlast : ∀ s < n, padVec u (n - 1) s + padVec u (n - 1) (s + 1) = 0 := by
    intro s hs
    have h := congrFun hu (⟨n, by omega⟩, ⟨s, hs⟩)
    rw [Krot_mulVec_apply] at h
    simp only [show 0 < n by omega, ↓reduceIte, Pi.zero_apply] at h
    rw [padVec_of_not_lt u (lt_irrefl n), padVec_of_not_lt u (lt_irrefl n), sub_self, zero_add] at h
    exact h
  -- Step A: Upward induction on `r < n`: `Δ^{r+1} (padVec u r) = 0`.
  have hdiff : ∀ r < n, ∀ q, (r + 1) + q ≤ n → fwdDiff (r + 1) (padVec u r) q = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ q hq
      simp only [fwdDiff]
      exact h0 q (by omega)
    | succ r ih =>
      intro hr q hq
      rw [fwdDiff_succ_right]
      have hcongr :
          fwdDiff (r + 1) (fun j => padVec u (r + 1) (j + 1) - padVec u (r + 1) j) q =
          fwdDiff (r + 1) (fun j => -(padVec u r j + padVec u r (j + 1))) q := by
        apply fwdDiff_congr
        intro j hj1 hj2
        exact hmid r hr j (by omega)
      rw [hcongr, fwdDiff_neg, fwdDiff_add, fwdDiff_shift,
          ih (by omega) q (by omega), ih (by omega) (q + 1) (by omega)]
      ring
  -- Step B: Hence `Δ^n (padVec u r) 0 = 0` for all `r < n`.
  have hdiff_n : ∀ r < n, fwdDiff n (padVec u r) 0 = 0 := by
    intro r hr
    exact fwdDiff_zero_of_le (by omega) (hdiff r hr) 0 (by omega)
  -- Step C: Downward induction on `d = n - 1 - r`: `padVec u r q = 0` for all `q ≤ n`.
  have hrow_zero : ∀ d, ∀ r < n, n - 1 - r = d → ∀ q ≤ n, padVec u r q = 0 := by
    intro d
    induction d with
    | zero =>
      intro r hr hd
      have hr_eq : r = n - 1 := by omega
      subst hr_eq
      have halt : ∀ s < n, padVec u (n - 1) s + padVec u (n - 1) (s + 1) = 0 := hlast
      have h0val : padVec u (n - 1) 0 = 0 := by
        have h1 := fwdDiff_of_alt halt n 0 (by omega)
        rw [hdiff_n (n - 1) hr] at h1
        have hpow : (-2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        exact (mul_eq_zero.mp h1.symm).resolve_left hpow
      intro q hq
      induction q with
      | zero => exact h0val
      | succ q ihq =>
        have := halt q (by omega)
        have := ihq (by omega)
        linarith
    | succ d ihd =>
      intro r hr hd
      have hr1 : r + 1 < n := by omega
      have hnext : ∀ q ≤ n, padVec u (r + 1) q = 0 := ihd (r + 1) hr1 (by omega)
      have halt : ∀ s < n, padVec u r s + padVec u r (s + 1) = 0 := by
        intro s hs
        have hm := hmid r hr1 s hs
        rw [hnext (s + 1) (by omega), hnext s (by omega)] at hm
        linarith
      have h0val : padVec u r 0 = 0 := by
        have h1 := fwdDiff_of_alt halt n 0 (by omega)
        rw [hdiff_n r hr] at h1
        have hpow : (-2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        exact (mul_eq_zero.mp h1.symm).resolve_left hpow
      intro q hq
      induction q with
      | zero => exact h0val
      | succ q ihq =>
        have := halt q (by omega)
        have := ihq (by omega)
        linarith
  funext ⟨p, q⟩
  have h := hrow_zero (n - 1 - p.val) p.val p.isLt rfl q.val (by omega)
  simpa [padVec, p.isLt, q.isLt] using h

/-! ### 4. Explicit Krawtchouk solution `vSol` to `Krot n *ᵥ v = 1` -/

/-- Krawtchouk generating polynomial `P_q(X) = (1 + X)^(n - q) * (1 - X)^q`. -/
noncomputable def krawPoly (n q : ℕ) : Polynomial ℚ :=
  (1 + X) ^ (n - q) * (1 - X) ^ q

/-- Krawtchouk coefficient `c_n(k, q) = [X^k] (1 + X)^(n - q) (1 - X)^q`. -/
noncomputable def krawCoeff (n k q : ℕ) : ℚ :=
  (krawPoly n q).coeff k

lemma krawPoly_recurrence (n q : ℕ) (hq : q < n) :
    (1 + X) * krawPoly n (q + 1) = (1 - X) * krawPoly n q := by
  unfold krawPoly
  have hsub : n - q = (n - (q + 1)) + 1 := by omega
  rw [hsub, pow_succ, pow_succ]
  ring

lemma krawCoeff_recurrence (n k q : ℕ) (hq : q < n) :
    krawCoeff n (k + 1) (q + 1) - krawCoeff n (k + 1) q +
    krawCoeff n k q + krawCoeff n k (q + 1) = 0 := by
  unfold krawCoeff
  have h := congrArg (fun P : Polynomial ℚ => P.coeff (k + 1)) (krawPoly_recurrence n q hq)
  simp only [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_mul] at h
  linarith

lemma krawCoeff_zero (n q : ℕ) : krawCoeff n 0 q = 1 := by
  unfold krawCoeff krawPoly
  rw [coeff_zero_eq_eval_zero]
  simp

lemma krawPoly_natDegree_le (n q : ℕ) (hq : q ≤ n) :
    (krawPoly n q).natDegree ≤ n := by
  unfold krawPoly
  have hdeg_add : (1 + X : Polynomial ℚ).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  have hdeg_sub : (1 - X : Polynomial ℚ).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (natDegree_add_le _ _).trans (by simp)
  have h1 : ((1 + X : Polynomial ℚ) ^ (n - q)).natDegree ≤ n - q := by
    calc ((1 + X : Polynomial ℚ) ^ (n - q)).natDegree
        ≤ (n - q) * (1 + X : Polynomial ℚ).natDegree := natDegree_pow_le
      _ ≤ (n - q) * 1 := Nat.mul_le_mul_left _ hdeg_add
      _ = n - q := mul_one _
  have h2 : ((1 - X : Polynomial ℚ) ^ q).natDegree ≤ q := by
    calc ((1 - X : Polynomial ℚ) ^ q).natDegree
        ≤ q * (1 - X : Polynomial ℚ).natDegree := natDegree_pow_le
      _ ≤ q * 1 := Nat.mul_le_mul_left _ hdeg_sub
      _ = q := mul_one _
  calc ((1 + X : Polynomial ℚ) ^ (n - q) * (1 - X) ^ q).natDegree
      ≤ ((1 + X : Polynomial ℚ) ^ (n - q)).natDegree + ((1 - X : Polynomial ℚ) ^ q).natDegree :=
        natDegree_mul_le
    _ ≤ (n - q) + q := add_le_add h1 h2
    _ = n := Nat.sub_add_cancel hq

lemma krawCoeff_top (n q : ℕ) (hq : q ≤ n) : krawCoeff n (n + 1) q = 0 := by
  unfold krawCoeff
  exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (krawPoly_natDegree_le n q hq))

lemma sum_krawCoeff_col0 (n : ℕ) :
    (∑ p : Fin n, krawCoeff n (p.val + 1) 0) = (2 : ℚ) ^ n - 1 := by
  have hpoly : krawPoly n 0 = (1 + X : Polynomial ℚ) ^ n := by
    simp [krawPoly]
  have heval : (krawPoly n 0).eval 1 = (2 : ℚ) ^ n := by
    rw [hpoly]
    simp [eval_pow, eval_add, eval_one, eval_X]
    norm_num
  have hdeg : (krawPoly n 0).natDegree < n + 1 :=
    Nat.lt_succ_of_le (krawPoly_natDegree_le n 0 (Nat.zero_le n))
  have hexpand : (krawPoly n 0).eval 1 =
      ∑ k ∈ Finset.range (n + 1), (krawPoly n 0).coeff k := by
    rw [eval_eq_sum_range' hdeg]
    simp
  rw [Finset.sum_range_succ'] at hexpand
  have h0 : (krawPoly n 0).coeff 0 = 1 := krawCoeff_zero n 0
  have hsum_fin : (∑ p : Fin n, krawCoeff n (p.val + 1) 0) =
      ∑ k ∈ Finset.range n, (krawPoly n 0).coeff (k + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => krawCoeff n (k + 1) 0) n]
    rfl
  rw [hsum_fin]
  linarith

/-- Explicit solution vector `vSol n (p, q) = (1 - c_n(p + 1, q)) / 2` to `Krot n *ᵥ v = 1`. -/
noncomputable def vSol (n : ℕ) : Fin n × Fin (n + 1) → ℚ :=
  fun pq => (1 - krawCoeff n (pq.1.val + 1) pq.2.val) / 2

theorem Krot_mulVec_vSol (n : ℕ) (hn : 1 ≤ n) :
    (Krot n).mulVec (vSol n) = fun _ => 1 := by
  funext ⟨r, s⟩
  rw [Krot_mulVec_apply]
  by_cases hr0 : r.val = 0
  · simp only [hr0, lt_self_iff_false, ↓reduceIte, add_zero, padVec,
      show 0 < n by omega, show s.val < n + 1 by omega, show s.val + 1 < n + 1 by omega,
      ↓reduceDIte, vSol]
    have hrec := krawCoeff_recurrence n 0 s.val s.isLt
    rw [krawCoeff_zero, krawCoeff_zero] at hrec
    linarith
  · have hrpos : 0 < r.val := by omega
    by_cases hrn : r.val < n
    · have hr1 : r.val - 1 < n := by omega
      simp only [hrpos, ↓reduceIte, padVec, hrn, hr1,
        show s.val < n + 1 by omega, show s.val + 1 < n + 1 by omega, ↓reduceDIte, vSol]
      have hrec := krawCoeff_recurrence n r.val s.val s.isLt
      have hsub : r.val - 1 + 1 = r.val := by omega
      rw [hsub]
      linarith
    · have hreq : r.val = n := by omega
      have hr1 : r.val - 1 < n := by omega
      simp only [hrpos, ↓reduceIte, padVec, hrn, hr1,
        show s.val < n + 1 by omega, show s.val + 1 < n + 1 by omega, ↓reduceDIte, vSol,
        sub_self, zero_add]
      have hrec := krawCoeff_recurrence n n s.val s.isLt
      rw [krawCoeff_top n s.val (by omega), krawCoeff_top n (s.val + 1) (by omega)] at hrec
      have hsub : r.val - 1 + 1 = n := by omega
      rw [hsub]
      linarith

/-- Exact sum of all entries of `vSol n`, proved via the column-sum identity for `Krot n`. -/
theorem sum_vSol (n : ℕ) (hn : 1 ≤ n) :
    (∑ pq : Fin n × Fin (n + 1), vSol n pq) =
      ((n : ℚ) - 1) * ((n : ℚ) + 3) / 2 - (2 : ℚ) ^ (n - 1) + 2 := by
  have hlhs : (∑ rs : Fin (n + 1) × Fin n, (Krot n).mulVec (vSol n) rs) =
      (n : ℚ) * ((n : ℚ) + 1) := by
    rw [Krot_mulVec_vSol n hn]
    simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
    ring
  have hrhs : (∑ rs : Fin (n + 1) × Fin n, (Krot n).mulVec (vSol n) rs) =
      2 * (∑ pq : Fin n × Fin (n + 1), vSol n pq) -
      2 * (∑ p : Fin n, vSol n (p, ⟨0, Nat.succ_pos n⟩)) := by
    simp_rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hfactor : ∀ pq : Fin n × Fin (n + 1),
        (∑ rs : Fin (n + 1) × Fin n, Krot n rs pq * vSol n pq) =
          (if pq.2.val = 0 then (0 : ℚ) else 2) * vSol n pq := by
      intro pq
      rw [← Finset.sum_mul, Krot_col_sum]
    simp_rw [hfactor]
    have hsplit : ∀ pq : Fin n × Fin (n + 1),
        (if pq.2.val = 0 then (0 : ℚ) else 2) * vSol n pq =
          2 * vSol n pq - if pq.2.val = 0 then 2 * vSol n pq else 0 := by
      intro pq
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : Fin n,
        (∑ q : Fin (n + 1), if q.val = 0 then 2 * vSol n (p, q) else 0) =
          2 * vSol n (p, ⟨0, Nat.succ_pos n⟩) := by
      intro p
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos n⟩]
      · simp
      · intro q _ hq
        have hne : q.val ≠ 0 := fun h => hq (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Finset.mul_sum]
  have hcol0 : (∑ p : Fin n, vSol n (p, ⟨0, Nat.succ_pos n⟩)) =
      ((n : ℚ) + 1) / 2 - (2 : ℚ) ^ (n - 1) := by
    have hv0 : ∀ p : Fin n, vSol n (p, ⟨0, Nat.succ_pos n⟩) =
        (1 : ℚ) / 2 - krawCoeff n (p.val + 1) 0 / 2 := by
      intro p
      dsimp [vSol]
      ring
    simp_rw [hv0, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_krawCoeff_col0]
    have hpow : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
      have hsub : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ]
      ring
    rw [hpow]
    ring
  linarith

/-! ### 5. Main Theorem: Propp's Problem 12 for any indexing of the Aztec diamond -/

/-- **Propp's Problem 12 (arXiv:math/9801060v3).**
For every `n ≥ 1` and ANY bijections `eW : Fin (n * (n + 1)) ≃ WhiteSquare n` and
`eB : Fin (n * (n + 1)) ≃ BlackSquare n` ordering the white and black squares of the
order-`n` Aztec diamond, let `K` be the corresponding Kasteleyn matrix (with `-1` on every
vertical domino whose white square is on top, and `+1` on all other dominoes). Then:
1. `K` is invertible (`IsUnit K.det`), and
2. the sum of all entries of `K⁻¹` equals `(n - 1)(n + 3) / 2 - 2^(n - 1) + 2`. -/
theorem propp_problem_12 (n : ℕ) (hn : 1 ≤ n)
    (eW : Fin (n * (n + 1)) ≃ WhiteSquare n)
    (eB : Fin (n * (n + 1)) ≃ BlackSquare n) :
    let K : Matrix (Fin (n * (n + 1))) (Fin (n * (n + 1))) ℚ :=
      fun i j => kasteleynWeight (eW i).val (eB j).val
    IsUnit K.det ∧
    (∑ i : Fin (n * (n + 1)), ∑ j : Fin (n * (n + 1)), K⁻¹ i j) =
      ((n : ℚ) - 1) * ((n : ℚ) + 3) / 2 - (2 : ℚ) ^ (n - 1) + 2 := by
  intro K
  let e1 : Fin (n * (n + 1)) ≃ Fin (n + 1) × Fin n := eW.trans (whiteEquiv n).symm
  let e2 : Fin (n * (n + 1)) ≃ Fin n × Fin (n + 1) := eB.trans (blackEquiv n).symm
  have hK_eq : ∀ i j, K i j = Krot n (e1 i) (e2 j) := by
    intro i j
    dsimp [K, e1, e2]
    have hw : (whiteEquiv n ((whiteEquiv n).symm (eW i))).val = (eW i).val := by simp
    have hb : (blackEquiv n ((blackEquiv n).symm (eB j))).val = (eB j).val := by simp
    rw [← hw, ← hb, kasteleynWeight_eq_Krot]
  have hmulVec_eq : ∀ (x : Fin (n * (n + 1)) → ℚ) (i : Fin (n * (n + 1))),
      K.mulVec x i = (Krot n).mulVec (x ∘ e2.symm) (e1 i) := by
    intro x i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Fintype.sum_equiv e2 _ _ (fun j => ?_)
    simp [hK_eq]
  -- 1. `K` is invertible because `K.mulVec` is injective on a finite-dimensional `ℚ`-vector space.
  have hK_inj : Function.Injective K.mulVec := by
    intro x y hxy
    have hrot : (Krot n).mulVec (x ∘ e2.symm) = (Krot n).mulVec (y ∘ e2.symm) := by
      funext rs
      have hi := congrFun hxy (e1.symm rs)
      rw [hmulVec_eq, hmulVec_eq] at hi
      simpa using hi
    have hcomp := Krot_mulVec_injective n hn hrot
    funext j
    have := congrFun hcomp (e2 j)
    simpa using this
  have hdet : IsUnit K.det := by
    have hlin_inj : Function.Injective (Matrix.toLin' K) := hK_inj
    have hsurj : Function.Surjective (Matrix.toLin' K) :=
      LinearMap.injective_iff_surjective.mp hlin_inj
    let e : (Fin (n * (n + 1)) → ℚ) ≃ₗ[ℚ] (Fin (n * (n + 1)) → ℚ) :=
      LinearEquiv.ofBijective (Matrix.toLin' K) ⟨hlin_inj, hsurj⟩
    let L : Matrix (Fin (n * (n + 1))) (Fin (n * (n + 1))) ℚ :=
      LinearMap.toMatrix' e.symm.toLinearMap
    have hLK : L * K = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
      have hL : Matrix.toLin' L = e.symm.toLinearMap := by
        simp [L]
      rw [hL]
      exact e.symm_apply_apply x
    exact isUnit_iff_ne_zero.mpr (by
      intro h0
      have h1 := congrArg Matrix.det hLK
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1)
  refine ⟨hdet, ?_⟩
  -- 2. Evaluate `∑ i, ∑ j, K⁻¹ i j = ∑ i, (K⁻¹ *ᵥ 1) i = ∑ i, vSol (e2 i)`.
  let v : Fin (n * (n + 1)) → ℚ := fun j => vSol n (e2 j)
  have hKv : K.mulVec v = fun _ => 1 := by
    funext i
    rw [hmulVec_eq]
    have hvcomp : v ∘ e2.symm = vSol n := by
      funext pq; simp [v]
    rw [hvcomp, Krot_mulVec_vSol n hn]
  have hKinv_one : K⁻¹.mulVec (fun _ => 1) = v := by
    calc K⁻¹.mulVec (fun _ => 1)
        = K⁻¹.mulVec (K.mulVec v) := by rw [hKv]
      _ = (K⁻¹ * K).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix _ _ ℚ).mulVec v := by rw [Matrix.nonsing_inv_mul K hdet]
      _ = v := Matrix.one_mulVec v
  calc (∑ i : Fin (n * (n + 1)), ∑ j : Fin (n * (n + 1)), K⁻¹ i j)
      = ∑ i : Fin (n * (n + 1)), K⁻¹.mulVec (fun _ => 1) i := by
        simp [Matrix.mulVec, dotProduct]
    _ = ∑ i : Fin (n * (n + 1)), v i := by rw [hKinv_one]
    _ = ∑ pq : Fin n × Fin (n + 1), vSol n pq :=
        Fintype.sum_equiv e2 _ _ (fun _ => rfl)
    _ = ((n : ℚ) - 1) * ((n : ℚ) + 3) / 2 - (2 : ℚ) ^ (n - 1) + 2 := sum_vSol n hn

/-- Companion theorem for the alternative sign convention (`kasteleynWeightAlt`), where vertical
dominoes with a black square on top have sign `-1` instead of white-on-top. Proved from
`propp_problem_12` by `180°` rotation of the Aztec diamond. -/
theorem propp_problem_12_alt (n : ℕ) (hn : 1 ≤ n)
    (eW : Fin (n * (n + 1)) ≃ WhiteSquare n)
    (eB : Fin (n * (n + 1)) ≃ BlackSquare n) :
    let K : Matrix (Fin (n * (n + 1))) (Fin (n * (n + 1))) ℚ :=
      fun i j => kasteleynWeightAlt (eW i).val (eB j).val
    IsUnit K.det ∧
    (∑ i : Fin (n * (n + 1)), ∑ j : Fin (n * (n + 1)), K⁻¹ i j) =
      ((n : ℚ) - 1) * ((n : ℚ) + 3) / 2 - (2 : ℚ) ^ (n - 1) + 2 := by
  let rot : ℤ × ℤ → ℤ × ℤ := fun p => (2 * (n : ℤ) - 1 - p.1, 2 * (n : ℤ) - 1 - p.2)
  have hrot_inv : ∀ p, rot (rot p) = p := by
    intro p; ext <;> (dsimp [rot]; omega)
  have hrot_az : ∀ p, inAztec n (rot p) ↔ inAztec n p := by
    intro p; unfold inAztec; dsimp [rot]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩
  have hrot_wt : ∀ w b, kasteleynWeightAlt w b = kasteleynWeight (rot w) (rot b) := by
    intro w b; unfold kasteleynWeightAlt kasteleynWeight; dsimp [rot]
    split_ifs <;> first | rfl | omega
  let rotW : WhiteSquare n ≃ WhiteSquare n :=
    { toFun := fun w => ⟨rot w.val, (hrot_az w.val).mpr w.2.1, by
        have := w.2.2; dsimp [rot]; omega⟩
      invFun := fun w => ⟨rot w.val, (hrot_az w.val).mpr w.2.1, by
        have := w.2.2; dsimp [rot]; omega⟩
      left_inv := fun w => Subtype.ext (hrot_inv w.val)
      right_inv := fun w => Subtype.ext (hrot_inv w.val) }
  let rotB : BlackSquare n ≃ BlackSquare n :=
    { toFun := fun b => ⟨rot b.val, (hrot_az b.val).mpr b.2.1, by
        have := b.2.2; dsimp [rot]; omega⟩
      invFun := fun b => ⟨rot b.val, (hrot_az b.val).mpr b.2.1, by
        have := b.2.2; dsimp [rot]; omega⟩
      left_inv := fun b => Subtype.ext (hrot_inv b.val)
      right_inv := fun b => Subtype.ext (hrot_inv b.val) }
  have hres := propp_problem_12 n hn (eW.trans rotW) (eB.trans rotB)
  have hKeq : (fun i j => kasteleynWeightAlt (eW i).val (eB j).val) =
      (fun i j => kasteleynWeight ((eW.trans rotW) i).val ((eB.trans rotB) j).val) := by
    funext i j
    exact hrot_wt (eW i).val (eB j).val
  dsimp only at hres ⊢
  rw [hKeq]
  exact hres

end ProppProblem12
