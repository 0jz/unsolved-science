import Mathlib

/-! A counterexample to Conjecture 6.1 of arXiv:1806.04980v2.
The theorem also refutes the version with the projective fixed-point degree. -/

open Polynomial
open scoped Polynomial

noncomputable section

namespace PeriodicPointCount

variable {K : Type*} [Field K]

/-- Unique normalized representatives [x:y:1], [x:1:0], and [1:0:0]. -/
inductive Point (K : Type*) where
  | affine (x y : K)
  | infinity (x : K)
  | vertex

def representative : Point K → K × K × K
  | .affine x y => (x, y, 1)
  | .infinity x => (x, 1, 0)
  | .vertex => (1, 0, 0)

def homogeneous (v : K × K × K) : K × K × K :=
  (v.1 ^ 2 + v.1 * v.2.2, v.2.1 ^ 2, v.2.2 ^ 2)

theorem homogeneous_scaling (c : K) (v : K × K × K) :
    homogeneous (c * v.1, c * v.2.1, c * v.2.2) =
      (c ^ 2 * (homogeneous v).1, c ^ 2 * (homogeneous v).2.1,
        c ^ 2 * (homogeneous v).2.2) := by
  simp only [homogeneous, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem normalized_representative (v : K × K × K) (hv : v ≠ (0, 0, 0)) :
    ∃ (p : Point K) (c : K), c ≠ 0 ∧
      v = (c * (representative p).1, c * (representative p).2.1,
        c * (representative p).2.2) := by
  obtain ⟨x, y, z⟩ := v
  by_cases hz : z = 0
  · by_cases hy : y = 0
    · have hx : x ≠ 0 := by rintro rfl; exact hv (by simp [hy, hz])
      exact ⟨.vertex, x, hx, by simp [representative, hy, hz]⟩
    · exact ⟨.infinity (x / y), y, hy, by
        simp [representative, hz, mul_div_cancel₀ x hy]⟩
  · exact ⟨.affine (x / z) (y / z), z, hz, by
      simp [representative, mul_div_cancel₀ x hz, mul_div_cancel₀ y hz]⟩

theorem no_base_point (v : K × K × K) (h : homogeneous v = (0, 0, 0)) :
    v = (0, 0, 0) := by
  obtain ⟨x, y, z⟩ := v
  have hz : z = 0 := eq_zero_of_pow_eq_zero (congrArg (fun w : K × K × K => w.2.2) h)
  have hy : y = 0 := eq_zero_of_pow_eq_zero (congrArg (fun w : K × K × K => w.2.1) h)
  have hx : x ^ 2 + x * z = 0 := congrArg Prod.fst h
  rw [hz, mul_zero, add_zero] at hx
  rw [eq_zero_of_pow_eq_zero hx, hy, hz]

def step : Point K → Point K
  | .affine x y => .affine (x + x ^ 2) (y ^ 2)
  | .infinity x => .infinity (x ^ 2)
  | .vertex => .vertex

theorem representative_step (p : Point K) :
    representative (step p) = homogeneous (representative p) := by
  cases p <;> simp [representative, step, homogeneous, add_comm]

/-- Iteration of the polynomial X + X² by postcomposition. -/
def iteratePolynomial (K : Type*) [Field K] : ℕ → K[X]
  | 0 => X
  | n + 1 => iteratePolynomial K n + (iteratePolynomial K n) ^ 2

private lemma iterate_degree (n : ℕ) :
    (iteratePolynomial K n).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [iteratePolynomial]
  | succ n ih =>
    rw [iteratePolynomial, natDegree_add_eq_right_of_natDegree_lt, natDegree_pow, ih,
      pow_succ, Nat.mul_comm]
    rw [natDegree_pow, ih]
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    omega

private lemma double_root (n : ℕ) : X ^ 2 ∣ iteratePolynomial K n - X := by
  induction n with
  | zero => simp [iteratePolynomial]
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    have hg : iteratePolynomial K n = X + X ^ 2 * r := by
      linear_combination hr
    refine ⟨r + (1 + X * r) ^ 2, ?_⟩
    rw [iteratePolynomial, hg]
    ring

private lemma parabolic_factor (n : ℕ) (hn : 0 < n) :
    ∃ r : K[X], r ≠ 0 ∧ iteratePolynomial K n - X = X ^ 2 * r ∧
      r.natDegree = 2 ^ n - 2 := by
  obtain ⟨r, hr⟩ := double_root (K := K) n
  have hp : 1 < (2 : ℕ) ^ n := Nat.one_lt_pow (ne_of_gt hn) (by decide)
  have hd : (iteratePolynomial K n - X).natDegree = 2 ^ n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, iterate_degree]
    rwa [natDegree_X, iterate_degree]
  have hne : r ≠ 0 := by
    intro hz
    simp [hr, hz] at hd
    omega
  have hsum : (2 : ℕ) + r.natDegree = 2 ^ n := by
    rw [← hd, hr, natDegree_mul (pow_ne_zero _ X_ne_zero) hne, natDegree_X_pow]
  exact ⟨r, hne, hr, by omega⟩

private lemma affine_iterate (n : ℕ) (x y : K) :
    (step^[n]) (.affine x y) =
      .affine ((iteratePolynomial K n).eval x) (y ^ (2 ^ n : ℕ)) := by
  induction n with
  | zero => simp [iteratePolynomial]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step, iteratePolynomial, eval_add, eval_pow,
      pow_succ (2 : ℕ), pow_mul]

private lemma infinity_iterate (n : ℕ) (x : K) :
    (step^[n]) (.infinity x) = .infinity (x ^ (2 ^ n : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step, pow_succ (2 : ℕ), pow_mul]

private lemma distinct_roots_le [DecidableEq K] (f : K[X]) :
    f.roots.toFinset.card ≤ f.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem fixed_card_bound (n : ℕ) (hn : 0 < n) :
    Finite {p : Point K // (step^[n]) p = p} ∧
      Nat.card {p : Point K // (step^[n]) p = p} ≤ (2 ^ n : ℕ) ^ 2 + 1 := by
  classical
  obtain ⟨r, hr, hfactor, hrdeg⟩ := parabolic_factor (K := K) n hn
  let d : ℕ := 2 ^ n
  have hd : 1 < d := Nat.one_lt_pow (ne_of_gt hn) (by decide)
  let f : K[X] := X ^ d - X
  have hfdeg : f.natDegree = d := by
    change (X ^ d - X : K[X]).natDegree = d
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X, natDegree_X_pow]
  have hf : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hfdeg
    omega
  let xs := insert 0 r.roots.toFinset
  let ys := f.roots.toFinset
  have hxs : xs.card ≤ d - 1 := by
    have hc := distinct_roots_le r
    have hi := Finset.card_insert_le (a := (0 : K)) (s := r.roots.toFinset)
    change r.natDegree = d - 2 at hrdeg
    change (insert (0 : K) r.roots.toFinset).card ≤ d - 1
    omega
  have hys : ys.card ≤ d := (distinct_roots_le f).trans_eq hfdeg
  have mx (x : K) (hx : (iteratePolynomial K n).eval x = x) : x ∈ xs := by
    have he := congrArg (eval x) hfactor
    simp only [eval_sub, eval_X, eval_mul, eval_pow, hx, sub_self] at he
    rcases mul_eq_zero.mp he.symm with hz | hz
    · rw [eq_zero_of_pow_eq_zero hz]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      exact Multiset.mem_toFinset.mpr ((mem_roots hr).mpr hz)
  have my (y : K) (hy : y ^ d = y) : y ∈ ys := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hf).mpr
    simp [IsRoot.def, f, hy]
  let affinePoints := (xs ×ˢ ys).image (fun xy => Point.affine xy.1 xy.2)
  let infinityPoints := ys.image Point.infinity
  let cover := insert Point.vertex (affinePoints ∪ infinityPoints)
  have mem_cover (p : Point K) (hp : (step^[n]) p = p) : p ∈ cover := by
    cases p with
    | affine x y =>
      rw [affine_iterate] at hp
      injection hp with hx hy
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨mx x hx, my y hy⟩, rfl⟩
    | infinity x =>
      rw [infinity_iterate] at hp
      injection hp with hx
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨x, my x hx, rfl⟩
    | vertex => exact Finset.mem_insert_self _ _
  let emb : {p : Point K // (step^[n]) p = p} → ↥cover :=
    fun p => ⟨p.1, mem_cover p.1 p.2⟩
  have he : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (fun p => (p.val : Point K)) h)
  have hfin : Finite {p : Point K // (step^[n]) p = p} := Finite.of_injective emb he
  refine ⟨hfin, (Nat.card_le_card_of_injective emb he).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  calc
    cover.card ≤ (affinePoints ∪ infinityPoints).card + 1 := Finset.card_insert_le _ _
    _ ≤ affinePoints.card + infinityPoints.card + 1 :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ xs.card * ys.card + ys.card + 1 := by
      have ha : affinePoints.card ≤ xs.card * ys.card :=
        Finset.card_image_le.trans_eq (Finset.card_product _ _)
      have hb : infinityPoints.card ≤ ys.card := Finset.card_image_le
      omega
    _ ≤ (d - 1) * d + d + 1 := by gcongr
    _ = d ^ 2 + 1 := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hd.le]
      ring

theorem exact_period_bound (n : ℕ) (hn : 0 < n) :
    Finite {p : Point K // Function.minimalPeriod step p = n} ∧
      Nat.card {p : Point K // Function.minimalPeriod step p = n} ≤ (2 ^ n : ℕ) ^ 2 + 1 := by
  obtain ⟨hfinite, hb⟩ := fixed_card_bound (K := K) n hn
  let emb : {p : Point K // Function.minimalPeriod step p = n} →
      {p : Point K // (step^[n]) p = p} :=
    fun p => ⟨p.1, by
      have h := Function.isPeriodicPt_minimalPeriod step p.1
      rw [p.2] at h
      exact h⟩
  have he : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (fun p => (p.val : Point K)) h)
  exact ⟨Finite.of_injective emb he, (Nat.card_le_card_of_injective emb he).trans hb⟩

/-- For prime p, the two right-hand sides are the two-term Möbius sums. -/
theorem arbitrarily_large_counterexamples (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
      Finite {x : Point K // Function.minimalPeriod step x = p} ∧
      (Nat.card {x : Point K // Function.minimalPeriod step x = p} <
        (2 ^ p + 1 : ℕ) ^ 2 - 9) ∧
      (Nat.card {x : Point K // Function.minimalPeriod step x = p} <
        (2 ^ p : ℕ) ^ 2 + 2 ^ p + 1 - 7) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max N 3)
  have h3 : 3 ≤ p := (le_max_right _ _).trans hp
  have h8 : 8 ≤ (2 : ℕ) ^ p := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h3
  obtain ⟨hfinite, hb⟩ := exact_period_bound (K := K) p hprime.pos
  refine ⟨p, (le_max_left _ _).trans hp, hprime, hfinite, ?_, by omega⟩
  rw [add_sq]
  omega

/-- The instance over the algebraic closure of the rational ground field. -/
theorem rational_counterexample (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
      Finite {x : Point (AlgebraicClosure ℚ) // Function.minimalPeriod step x = p} ∧
      (Nat.card {x : Point (AlgebraicClosure ℚ) // Function.minimalPeriod step x = p} <
        (2 ^ p + 1 : ℕ) ^ 2 - 9) ∧
      (Nat.card {x : Point (AlgebraicClosure ℚ) // Function.minimalPeriod step x = p} <
        (2 ^ p : ℕ) ^ 2 + 2 ^ p + 1 - 7) :=
  arbitrarily_large_counterexamples N

end PeriodicPointCount
