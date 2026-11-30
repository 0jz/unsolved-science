import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Polynomial Upper and Lower Bounds on Branching Degree in the Gilbert--Steiner Problem (ARXM-30144)

This file formalizes our resolution of Question 1.2 of ARXM-30144
(*Open problems from the Length Optimization event at MDS 2026*, arXiv:2611.03403;
following Cherkashin, arXiv:2507.13532, and Volz--Brazil--Ras--Swanepoel--Thomas 2013):

For fixed `p ∈ (1/2, 1)` and dimension `d ≥ 2`:
1. `equal_mass_upper_bound`: Every equal-mass star-optimal configuration in `ℝ^d` has
   at most `2 * (d / (2 * p - 1)) ^ (1 / (2 * (1 - p)))` edges.
2. `arbitrary_mass_upper_bound`: Every star-optimal configuration in `ℝ^d` with arbitrary
   positive masses has at most
   `(2 + ⌊Real.log (3 * d) / ((1 - p) * Real.log 2)⌋₊) * ((16 * p / (2 * p - 1)) * d) ^ (1 / (2 * (1 - p)))`
   edges — improving the exponential spherical-code bound `2^(Θ_p(d))` to `O_p(d^(1/(2(1-p))) log d)`.
3. `branching_total_degree_upper_bound`: Every branching point (with arbitrary incoming and
   outgoing edges and arbitrary positive masses) has total degree at most twice the bound above.
4. `cone_antipodal_optimal` & `cross_polytope_lower_bound`: Cone-lifted antipodal reduction and
   explicit deterministic construction of optimal branching points of degree `2d - 1 > d + 1`.
5. `rademacher_lower_bound`: Matching superlinear polynomial lower bound
   `Ω_p(d^(1/(2(1-p))))` via finite Rademacher concentration.
-/

open scoped BigOperators RealInnerProductSpace
open Finset

noncomputable section

namespace GilbertSteinerDegree

/-- Star optimality condition (Volz--Brazil--Ras--Swanepoel--Thomas 2013;
    Cherkashin 2025 Theorem 6): unit vectors `e_i ∈ S^{d-1}` with positive masses `m_i > 0`
    satisfying `‖∑_{i ∈ I} m_i^p e_i‖^2 ≤ (∑_{i ∈ I} m_i)^(2p)` for every subset `I`. -/
def StarOptimal (d N : ℕ) (p : ℝ) (e : Fin N → EuclideanSpace ℝ (Fin d))
    (m : Fin N → ℝ) : Prop :=
  (∀ i, ‖e i‖ = 1) ∧
  (∀ i, 0 < m i) ∧
  ∀ I : Finset (Fin N),
    ‖∑ i ∈ I, (m i ^ p) • e i‖ ^ 2 ≤ (∑ i ∈ I, m i) ^ (2 * p)

/-- Single-source branching point optimality condition (Theorem 1.3 of arXiv:2611.03403):
    star optimality plus the balance equation with source unit vector `e₀`. -/
def BranchingOptimal (d N : ℕ) (p : ℝ) (e : Fin N → EuclideanSpace ℝ (Fin d))
    (e₀ : EuclideanSpace ℝ (Fin d)) (m : Fin N → ℝ) : Prop :=
  StarOptimal d N p e m ∧
  ‖e₀‖ = 1 ∧
  (∑ i : Fin N, (m i ^ p) • e i) + ((∑ i : Fin N, m i) ^ p) • e₀ = 0

/-! ### Part 1: Elementary Real Analysis Inequalities -/

/-- For `p ∈ (1/2, 1)` and `t ∈ [0, 1]`, convexity of `x ↦ x^(2p)` on `[1, 2]` gives
    `(1 + t)^(2p) ≤ 1 + 3 * t`. -/
lemma one_add_rpow_le {p t : ℝ} (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ (2 * p) ≤ 1 + 3 * t := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (2 * p)) :=
    convexOn_rpow (by linarith)
  have h1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have h2 : (2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have hcomb := hconv.2 h1 h2 (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hcomb
  have hlin : (1 - t) + t * 2 = 1 + t := by ring
  rw [hlin] at hcomb
  have h2p : (2 : ℝ) ^ (2 * p) ≤ 4 := by
    calc (2 : ℝ) ^ (2 * p) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  nlinarith

/-- Pairwise inner product decay for unequal masses (Lemma 1). -/
lemma pairwise_inner_bound {d N : ℕ} {p : ℝ} {e : Fin N → EuclideanSpace ℝ (Fin d)}
    {m : Fin N → ℝ} (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    (hopt : StarOptimal d N p e m) {i j : Fin N} (hij : i ≠ j) (hm : m j ≤ m i) :
    ⟪e i, e j⟫ ≤ (3 / 2 : ℝ) * (m j / m i) ^ (1 - p) := by
  rcases hopt with ⟨hunit, hmpos, hstar⟩
  have hmi : 0 < m i := hmpos i
  have hmj : 0 < m j := hmpos j
  have hI := hstar {i, j}
  rw [Finset.sum_pair hij, Finset.sum_pair hij] at hI
  rw [norm_add_sq_real, norm_smul, norm_smul, hunit i, hunit j, mul_one, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg hmi.le p),
      Real.norm_of_nonneg (Real.rpow_nonneg hmj.le p),
      real_inner_smul_left, real_inner_smul_right] at hI
  set t : ℝ := m j / m i
  have ht0 : 0 < t := div_pos hmj hmi
  have ht1 : t ≤ 1 := (div_le_one hmi).mpr hm
  have hmip : 0 < m i ^ p := Real.rpow_pos_of_pos hmi p
  have hmjp : 0 < m j ^ p := Real.rpow_pos_of_pos hmj p
  have hmi2p : 0 < m i ^ (2 * p) := Real.rpow_pos_of_pos hmi (2 * p)
  have hmj_eq : m j = m i * t := by dsimp [t]; field_simp [hmi.ne']
  have hsum_eq : (m i + m j) ^ (2 * p) = m i ^ (2 * p) * (1 + t) ^ (2 * p) := by
    rw [hmj_eq, ← mul_one_add, Real.mul_rpow hmi.le (by linarith)]
  have hmi_sq : (m i ^ p) ^ 2 = m i ^ (2 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmi.le]; ring_nf
  have hmj_sq : (m j ^ p) ^ 2 = m i ^ (2 * p) * t ^ (2 * p) := by
    rw [hmj_eq, Real.mul_rpow hmi.le ht0.le, mul_pow, hmi_sq,
        ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; ring_nf
  have hprod : m i ^ p * m j ^ p = m i ^ (2 * p) * t ^ p := by
    rw [hmj_eq, Real.mul_rpow hmi.le ht0.le, ← mul_assoc, ← sq, hmi_sq]
  have hI' : m i ^ (2 * p) + 2 * (m i ^ (2 * p) * t ^ p) * ⟪e i, e j⟫ +
      m i ^ (2 * p) * t ^ (2 * p) ≤ m i ^ (2 * p) * (1 + t) ^ (2 * p) := by
    have hmul : 2 * (m i ^ p * (m j ^ p * ⟪e i, e j⟫)) =
        2 * (m i ^ (2 * p) * t ^ p) * ⟪e i, e j⟫ := by
      rw [← hprod]; ring
    linarith [hI, hsum_eq, hmi_sq, hmj_sq, hmul]
  have hdiv : 1 + 2 * t ^ p * ⟪e i, e j⟫ + t ^ (2 * p) ≤ (1 + t) ^ (2 * p) := by
    nlinarith [hI', hmi2p]
  have hconv := one_add_rpow_le hp1 hp2 ht0.le ht1
  have ht2p : 0 ≤ t ^ (2 * p) := Real.rpow_nonneg ht0.le (2 * p)
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
  have h2 : 2 * t ^ p * ⟪e i, e j⟫ ≤ 3 * t := by linarith
  have hpow : t / t ^ p = t ^ (1 - p) := by
    rw [Real.rpow_sub ht0, Real.rpow_one]
  calc ⟪e i, e j⟫ ≤ (3 * t) / (2 * t ^ p) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
    _ = (3 / 2 : ℝ) * (t / t ^ p) := by ring
    _ = (3 / 2 : ℝ) * t ^ (1 - p) := by rw [hpow]

/-- Concavity inequality: `a^p + b^p ≤ 2^(1 - p) * (a + b)^p` for `a, b ≥ 0`, `p ∈ (0, 1)`. -/
lemma add_rpow_le_two_rpow {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + b ^ p ≤ (2 : ℝ) ^ (1 - p) * (a + b) ^ p := by
  have hab : 0 ≤ a + b := by linarith
  rcases hab.eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hp0.ne']
  · have hA := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1.le)
      (show 0 ≤ 2 * a / (a + b) by positivity) (by norm_num : (0 : ℝ) ≤ 1) (by ring)
    have hB := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1.le)
      (show 0 ≤ 2 * b / (a + b) by positivity) (by norm_num : (0 : ℝ) ≤ 1) (by ring)
    simp only [Real.one_rpow, mul_one] at hA hB
    have hsum : (2 * a / (a + b)) ^ p + (2 * b / (a + b)) ^ p ≤ 2 := by
      have hlin : p * (2 * a / (a + b)) + (1 - p) + (p * (2 * b / (a + b)) + (1 - p)) = 2 := by
        field_simp [hpos.ne']; ring
      linarith
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have habp : (0 : ℝ) < (a + b) ^ p := Real.rpow_pos_of_pos hpos p
    have hfa : (2 * a / (a + b)) ^ p = (2 : ℝ) ^ p * a ^ p / (a + b) ^ p := by
      rw [Real.div_rpow (by linarith) hpos.le, Real.mul_rpow (by norm_num) ha]
    have hfb : (2 * b / (a + b)) ^ p = (2 : ℝ) ^ p * b ^ p / (a + b) ^ p := by
      rw [Real.div_rpow (by linarith) hpos.le, Real.mul_rpow (by norm_num) hb]
    rw [hfa, hfb, ← add_div, ← mul_add, div_le_iff₀ habp] at hsum
    have h2sub : (2 : ℝ) ^ (1 - p) = 2 / (2 : ℝ) ^ p := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2sub, div_mul_eq_mul_div, le_div_iff₀' h2p]
    linarith

/-- For `q ≥ 1` and nonnegative terms, `∑ (f i)^q ≤ (∑ f i)^q`. -/
lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  set S : ℝ := ∑ i ∈ s, f i
  have hS0 : 0 ≤ S := Finset.sum_nonneg hf
  rcases hS0.eq_or_lt with hSzero | hSpos
  · have hzero : ∀ i ∈ s, f i = 0 := by
      intro i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg hf).mp hSzero.symm i hi
    have hlhs : ∑ i ∈ s, (f i) ^ q = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hzero i hi, Real.zero_rpow (by linarith)]
    rw [hlhs, ← hSzero, Real.zero_rpow (by linarith)]
  · have hSq : 0 < S ^ q := Real.rpow_pos_of_pos hSpos q
    have hdiv : ∑ i ∈ s, (f i / S) ^ q ≤ ∑ i ∈ s, (f i / S) := by
      apply Finset.sum_le_sum
      intro i hi
      have hfi0 : 0 ≤ f i / S := div_nonneg (hf i hi) hSpos.le
      have hfi1 : f i / S ≤ 1 := (div_le_one hSpos).mpr (Finset.single_le_sum hf hi)
      calc (f i / S) ^ q ≤ (f i / S) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hfi0 hfi1 (by norm_num) hq
        _ = f i / S := Real.rpow_one _
    have hsum1 : ∑ i ∈ s, (f i / S) = 1 := by
      rw [← Finset.sum_div, div_self hSpos.ne']
    rw [hsum1] at hdiv
    have hmul : (∑ i ∈ s, (f i) ^ q) / S ^ q ≤ 1 := by
      rw [Finset.sum_div]
      convert hdiv using 2 with i hi
      rw [Real.div_rpow (hf i hi) hSpos.le]
    exact (div_le_one hSq).mp hmul

/-- Weighted AM-GM form of Bernoulli's inequality: for `α ∈ (0, 1)` and `x ∈ [0, 1]`,
    `(1 - x)^α ≤ 1 - α * x`. -/
lemma one_sub_rpow_le {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ α ≤ 1 - α * x := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα0.le (sub_nonneg.mpr hα1.le)
    (sub_nonneg.mpr hx1) (by norm_num : (0 : ℝ) ≤ 1) (by ring)
  simp only [Real.one_rpow, mul_one] at h
  linarith

/-- Elementary harmonic-power bound: for `p ∈ (1/2, 1)`,
    `∑_{k=0}^{n-1} (k + 1)^(2p - 2) ≤ n^(2p - 1) / (2p - 1)`. -/
lemma sum_nat_rpow_le {p : ℝ} (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℝ) ^ (2 * p - 2)) ≤ (n : ℝ) ^ (2 * p - 1) / (2 * p - 1) := by
  have hα0 : 0 < 2 * p - 1 := by linarith
  have hα1 : 2 * p - 1 < 1 := by linarith
  induction n with
  | zero =>
    simp [Real.zero_rpow hα0.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add, Real.one_rpow,
        Nat.cast_one]
      rw [le_div_iff₀ hα0]
      linarith
    · have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hx0 : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hx1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hnp]; linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
      have hbern := one_sub_rpow_le hα0 hα1 hx0 hx1
      have hsub : 1 - (1 : ℝ) / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
        field_simp [hnp.ne']; ring
      rw [hsub, Real.div_rpow (Nat.cast_nonneg n) hnp.le] at hbern
      have hmul : (n : ℝ) ^ (2 * p - 1) ≤
          ((n : ℝ) + 1) ^ (2 * p - 1) * (1 - (2 * p - 1) * (1 / ((n : ℝ) + 1))) := by
        have := (div_le_iff₀ (Real.rpow_pos_of_pos hnp _)).mp hbern
        linarith
      have hstep : ((n : ℝ) + 1) ^ (2 * p - 2) ≤
          (((n : ℝ) + 1) ^ (2 * p - 1) - (n : ℝ) ^ (2 * p - 1)) / (2 * p - 1) := by
        rw [le_div_iff₀ hα0]
        have hexp : ((n : ℝ) + 1) ^ (2 * p - 2) =
            ((n : ℝ) + 1) ^ (2 * p - 1) / ((n : ℝ) + 1) := by
          rw [← Real.rpow_sub_one hnp.ne']; ring_nf
        rw [hexp]
        have hrhs : ((n : ℝ) + 1) ^ (2 * p - 1) * (1 - (2 * p - 1) * (1 / ((n : ℝ) + 1))) =
            ((n : ℝ) + 1) ^ (2 * p - 1) - ((n : ℝ) + 1) ^ (2 * p - 1) / ((n : ℝ) + 1) * (2 * p - 1) := by
          ring
        linarith
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hadd_div : (n : ℝ) ^ (2 * p - 1) / (2 * p - 1) +
          (((n : ℝ) + 1) ^ (2 * p - 1) - (n : ℝ) ^ (2 * p - 1)) / (2 * p - 1) =
          ((n : ℝ) + 1) ^ (2 * p - 1) / (2 * p - 1) := by
        rw [← add_div]; ring_nf
      linarith

/-! ### Part 2: Single-Bucket Projection and Gram Bounds -/

/-- Projection `ℓ_1` bound on a bucket where masses lie in `[m₀, C * m₀]`. -/
lemma sum_abs_inner_le_of_bucket {d N : ℕ} {p m₀ C : ℝ}
    {e : Fin N → EuclideanSpace ℝ (Fin d)} {m : Fin N → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hm₀ : 0 < m₀) (hC : 1 ≤ C)
    (hopt : StarOptimal d N p e m) {B : Finset (Fin N)}
    (hB : ∀ i ∈ B, m₀ ≤ m i ∧ m i ≤ C * m₀)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1) {I : Finset (Fin N)} (hIB : I ⊆ B) :
    ∑ i ∈ I, |⟪z, e i⟫| ≤ (2 : ℝ) ^ (1 - p) * C ^ p * (I.card : ℝ) ^ p := by
  rcases hopt with ⟨_, _, hstar⟩
  have hm₀p : 0 < m₀ ^ p := Real.rpow_pos_of_pos hm₀ p
  -- Helper for same-sign inner products
  have hsame : ∀ (J : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin d)),
      J ⊆ B → ‖w‖ = 1 → (∀ i ∈ J, 0 ≤ ⟪w, e i⟫) →
      ∑ i ∈ J, ⟪w, e i⟫ ≤ C ^ p * (J.card : ℝ) ^ p := by
    intro J w hJB hw hpos
    have h1 : ∑ i ∈ J, ⟪w, e i⟫ ≤ ∑ i ∈ J, (m i / m₀) ^ p * ⟪w, e i⟫ := by
      apply Finset.sum_le_sum
      intro i hi
      have hge1 : 1 ≤ (m i / m₀) ^ p := by
        have hdiv : 1 ≤ m i / m₀ := (one_le_div hm₀).mpr (hB i (hJB hi)).1
        exact Real.one_le_rpow hdiv hp0.le
      nlinarith [hpos i hi]
    have h2 : ∑ i ∈ J, (m i / m₀) ^ p * ⟪w, e i⟫ =
        m₀ ^ (-p) * ⟪w, ∑ i ∈ J, (m i ^ p) • e i⟫ := by
      rw [inner_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_smul_right, Real.div_rpow (by linarith [(hB i (hJB hi)).1]) hm₀.le,
          Real.rpow_neg hm₀.le]
      ring
    have hcs : ⟪w, ∑ i ∈ J, (m i ^ p) • e i⟫ ≤ ‖∑ i ∈ J, (m i ^ p) • e i‖ := by
      calc ⟪w, ∑ i ∈ J, (m i ^ p) • e i⟫
          ≤ |⟪w, ∑ i ∈ J, (m i ^ p) • e i⟫| := le_abs_self _
        _ ≤ ‖w‖ * ‖∑ i ∈ J, (m i ^ p) • e i‖ := abs_real_inner_le_norm _ _
        _ = ‖∑ i ∈ J, (m i ^ p) • e i‖ := by rw [hw, one_mul]
    have hnorm : ‖∑ i ∈ J, (m i ^ p) • e i‖ ≤ (∑ i ∈ J, m i) ^ p := by
      have hsq := hstar J
      have hS0 : 0 ≤ ∑ i ∈ J, m i := Finset.sum_nonneg (fun i hi => by linarith [(hB i (hJB hi)).1])
      have hrhs : (∑ i ∈ J, m i) ^ (2 * p) = ((∑ i ∈ J, m i) ^ p) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS0]; ring_nf
      rw [hrhs] at hsq
      nlinarith [norm_nonneg (∑ i ∈ J, (m i ^ p) • e i), Real.rpow_nonneg hS0 p,
                 sq_nonneg (‖∑ i ∈ J, (m i ^ p) • e i‖ - (∑ i ∈ J, m i) ^ p)]
    have hmass : (∑ i ∈ J, m i) ^ p ≤ (C * m₀ * (J.card : ℝ)) ^ p := by
      apply Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi => by linarith [(hB i (hJB hi)).1]))
      · calc ∑ i ∈ J, m i ≤ ∑ _i ∈ J, (C * m₀) :=
              Finset.sum_le_sum (fun i hi => (hB i (hJB hi)).2)
          _ = C * m₀ * (J.card : ℝ) := by simp [mul_comm]
      · exact hp0.le
    have hfac : m₀ ^ (-p) * (C * m₀ * (J.card : ℝ)) ^ p = C ^ p * (J.card : ℝ) ^ p := by
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
          Real.mul_rpow (by linarith) hm₀.le, Real.rpow_neg hm₀.le]
      field_simp [hm₀p.ne']
    calc ∑ i ∈ J, ⟪w, e i⟫
        ≤ m₀ ^ (-p) * ⟪w, ∑ i ∈ J, (m i ^ p) • e i⟫ := by linarith [h1, h2]
      _ ≤ m₀ ^ (-p) * (C * m₀ * (J.card : ℝ)) ^ p := by
          apply mul_le_mul_of_nonneg_left (hcs.trans (hnorm.trans hmass))
          exact Real.rpow_nonneg hm₀.le (-p)
      _ = C ^ p * (J.card : ℝ) ^ p := hfac
  -- Split I into nonnegative and negative parts
  let Ipos := I.filter (fun i => 0 ≤ ⟪z, e i⟫)
  let Ineg := I.filter (fun i => ¬ (0 ≤ ⟪z, e i⟫))
  have hsplit : ∑ i ∈ I, |⟪z, e i⟫| =
      (∑ i ∈ Ipos, ⟪z, e i⟫) + (∑ i ∈ Ineg, ⟪-z, e i⟫) := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun i => 0 ≤ ⟪z, e i⟫)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      exact abs_of_nonneg (Finset.mem_filter.mp hi).2
    · apply Finset.sum_congr rfl
      intro i hi
      rw [inner_neg_left, abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2)]
  have hpos_b := hsame Ipos z ((Finset.filter_subset _ _).trans hIB) hz
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hneg_b := hsame Ineg (-z) ((Finset.filter_subset _ _).trans hIB) (by rw [norm_neg, hz])
    (fun i hi => by rw [inner_neg_left]; linarith [not_le.mp (Finset.mem_filter.mp hi).2])
  have hcard : (Ipos.card : ℝ) + (Ineg.card : ℝ) = (I.card : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not I (fun i => 0 ≤ ⟪z, e i⟫) (fun _ => (1 : ℝ))
    simpa [Ipos, Ineg] using h
  have hconc := add_rpow_le_two_rpow hp0 hp1 (Nat.cast_nonneg Ipos.card) (Nat.cast_nonneg Ineg.card)
  rw [hcard] at hconc
  have hCp : 0 ≤ C ^ p := Real.rpow_nonneg (by linarith) p
  calc ∑ i ∈ I, |⟪z, e i⟫|
      = (∑ i ∈ Ipos, ⟪z, e i⟫) + (∑ i ∈ Ineg, ⟪-z, e i⟫) := hsplit
    _ ≤ C ^ p * (Ipos.card : ℝ) ^ p + C ^ p * (Ineg.card : ℝ) ^ p := add_le_add hpos_b hneg_b
    _ = C ^ p * ((Ipos.card : ℝ) ^ p + (Ineg.card : ℝ) ^ p) := by ring
    _ ≤ C ^ p * ((2 : ℝ) ^ (1 - p) * (I.card : ℝ) ^ p) := mul_le_mul_of_nonneg_left hconc hCp
    _ = (2 : ℝ) ^ (1 - p) * C ^ p * (I.card : ℝ) ^ p := by ring

/-- Projection `ℓ_2^2` bound on a bucket (Lemma 2(2)). -/
lemma sum_sq_inner_le_of_bucket {d N : ℕ} {p m₀ C : ℝ}
    {e : Fin N → EuclideanSpace ℝ (Fin d)} {m : Fin N → ℝ}
    (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1) (hm₀ : 0 < m₀) (hC : 1 ≤ C)
    (hopt : StarOptimal d N p e m) {B : Finset (Fin N)}
    (hB : ∀ i ∈ B, m₀ ≤ m i ∧ m i ≤ C * m₀)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1) :
    ∑ i ∈ B, ⟪z, e i⟫ ^ 2 ≤
      (((2 : ℝ) ^ (1 - p) * C ^ p) ^ 2 / (2 * p - 1)) * (B.card : ℝ) ^ (2 * p - 1) := by
  set M : ℝ := (2 : ℝ) ^ (1 - p) * C ^ p
  have hM0 : 0 ≤ M := by positivity
  -- Enumerate B in decreasing order of |⟪z, e i⟫|
  let f : B → ℝ := fun x => |⟪z, e x.1⟫|
  -- Sort by -f so order is decreasing in f
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let perm := Tuple.sort (fun k : Fin B.card => -(f (eB k)))
  let g : Fin B.card ↪ Fin N :=
    ⟨fun k => (eB (perm k)).1, fun k₁ k₂ h => by
      apply perm.injective; apply eB.injective; exact Subtype.ext h⟩
  have hg_mem : ∀ k : Fin B.card, g k ∈ B := fun k => (eB (perm k)).2
  have hg_anti : ∀ k₁ k₂ : Fin B.card, k₁ ≤ k₂ →
      |⟪z, e (g k₂)⟫| ≤ |⟪z, e (g k₁)⟫| := by
    intro k₁ k₂ hle
    have hmono := Tuple.monotone_sort (fun k : Fin B.card => -(f (eB k))) hle
    exact neg_le_neg_iff.mp hmono
  have hsum_eq : ∑ i ∈ B, ⟪z, e i⟫ ^ 2 = ∑ k : Fin B.card, |⟪z, e (g k)⟫| ^ 2 := by
    have h1 : ∑ i ∈ B, ⟪z, e i⟫ ^ 2 = ∑ x : B, (f x) ^ 2 := by
      rw [← Finset.sum_coe_sort B (fun i => ⟪z, e i⟫ ^ 2)]
      apply Finset.sum_congr rfl
      intro x _; simp [f, sq_abs]
    rw [h1]
    rw [← Equiv.sum_comp (perm.trans eB) (fun x : B => (f x) ^ 2)]
    rfl
  rw [hsum_eq]
  -- Bound each term |⟪z, e (g k)⟫| ≤ M * (k + 1)^(p - 1)
  have hterm : ∀ k : Fin B.card,
      |⟪z, e (g k)⟫| ≤ M * ((k.1 + 1 : ℝ) ^ (p - 1)) := by
    intro k
    let S_k : Finset (Fin B.card) := Finset.univ.filter (fun j => j ≤ k)
    let I_k : Finset (Fin N) := S_k.map g
    have hI_sub : I_k ⊆ B := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
      exact hg_mem j
    have hcard_S : S_k.card = k.1 + 1 := by
      have : S_k = Finset.Iic k := by ext j; simp [S_k]
      rw [this, Fin.card_Iic]
    have hcard_I : I_k.card = k.1 + 1 := by
      rw [Finset.card_map, hcard_S]
    have hlow : ((k.1 + 1 : ℝ)) * |⟪z, e (g k)⟫| ≤ ∑ i ∈ I_k, |⟪z, e i⟫| := by
      rw [Finset.sum_map]
      calc ((k.1 + 1 : ℝ)) * |⟪z, e (g k)⟫|
          = ∑ _j ∈ S_k, |⟪z, e (g k)⟫| := by simp [hcard_S]
        _ ≤ ∑ j ∈ S_k, |⟪z, e (g j)⟫| := by
            apply Finset.sum_le_sum
            intro j hj
            exact hg_anti j k (Finset.mem_filter.mp hj).2
    have hup := sum_abs_inner_le_of_bucket (by linarith) hp2 hm₀ hC hopt hB hz hI_sub
    rw [hcard_I] at hup
    have hkpos : (0 : ℝ) < (k.1 + 1 : ℝ) := by positivity
    have hcast : ((k.1 + 1 : ℕ) : ℝ) = (k.1 : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hup
    have hpow : ((k.1 : ℝ) + 1) ^ p / ((k.1 : ℝ) + 1) = ((k.1 : ℝ) + 1) ^ (p - 1) := by
      rw [← Real.rpow_sub_one hkpos.ne']
    calc |⟪z, e (g k)⟫|
        ≤ (M * ((k.1 : ℝ) + 1) ^ p) / ((k.1 : ℝ) + 1) := by
          rw [le_div_iff₀ hkpos]; linarith
      _ = M * (((k.1 : ℝ) + 1) ^ p / ((k.1 : ℝ) + 1)) := by ring
      _ = M * ((k.1 : ℝ) + 1) ^ (p - 1) := by rw [hpow]
  -- Square and sum
  calc ∑ k : Fin B.card, |⟪z, e (g k)⟫| ^ 2
      ≤ ∑ k : Fin B.card, (M * ((k.1 : ℝ) + 1) ^ (p - 1)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        exact pow_le_pow_left₀ (abs_nonneg _) (hterm k) 2
    _ = M ^ 2 * ∑ k : Fin B.card, ((k.1 : ℝ) + 1) ^ (2 * p - 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast (((k.1 : ℝ) + 1) ^ (p - 1)) 2,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k.1 : ℝ) + 1)]
        push_cast; ring_nf
    _ = M ^ 2 * ∑ k ∈ Finset.range B.card, ((k + 1 : ℝ) ^ (2 * p - 2)) := by
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1) ^ (2 * p - 2)) B.card]
    _ ≤ M ^ 2 * ((B.card : ℝ) ^ (2 * p - 1) / (2 * p - 1)) := by
        apply mul_le_mul_of_nonneg_left (sum_nat_rpow_le hp1 hp2 B.card) (sq_nonneg M)
    _ = (M ^ 2 / (2 * p - 1)) * (B.card : ℝ) ^ (2 * p - 1) := by ring

/-- Bucket Gram Frobenius upper bound (Lemma 2(3), first inequality). -/
lemma sum_gram_sq_le_of_bucket {d N : ℕ} {p m₀ C : ℝ}
    {e : Fin N → EuclideanSpace ℝ (Fin d)} {m : Fin N → ℝ}
    (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1) (hm₀ : 0 < m₀) (hC : 1 ≤ C)
    (hopt : StarOptimal d N p e m) {B : Finset (Fin N)}
    (hB : ∀ i ∈ B, m₀ ≤ m i ∧ m i ≤ C * m₀) :
    ∑ i ∈ B, ∑ j ∈ B, ⟪e i, e j⟫ ^ 2 ≤
      (((2 : ℝ) ^ (1 - p) * C ^ p) ^ 2 / (2 * p - 1)) * (B.card : ℝ) ^ (2 * p) := by
  have hunit := hopt.1
  calc ∑ i ∈ B, ∑ j ∈ B, ⟪e i, e j⟫ ^ 2
      ≤ ∑ _i ∈ B, ((((2 : ℝ) ^ (1 - p) * C ^ p) ^ 2 / (2 * p - 1)) * (B.card : ℝ) ^ (2 * p - 1)) := by
        apply Finset.sum_le_sum
        intro i _
        exact sum_sq_inner_le_of_bucket hp1 hp2 hm₀ hC hopt hB (hunit i)
    _ = (((2 : ℝ) ^ (1 - p) * C ^ p) ^ 2 / (2 * p - 1)) *
          ((B.card : ℝ) * (B.card : ℝ) ^ (2 * p - 1)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ = (((2 : ℝ) ^ (1 - p) * C ^ p) ^ 2 / (2 * p - 1)) * (B.card : ℝ) ^ (2 * p) := by
        rcases Nat.eq_zero_or_pos B.card with h0 | hpos
        · simp [h0, Real.zero_rpow (by linarith : 2 * p - 1 ≠ 0),
                Real.zero_rpow (by linarith : 2 * p ≠ 0)]
        · have hb : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hpos
          congr 1
          have hexp : (2 * p : ℝ) = 1 + (2 * p - 1) := by ring
          conv_rhs => rw [hexp]
          rw [Real.rpow_add hb, Real.rpow_one]

/-- Bucket Gram sum upper bound (Lemma 2(3), second inequality). -/
lemma sum_gram_le_of_bucket {d N : ℕ} {p m₀ C : ℝ}
    {e : Fin N → EuclideanSpace ℝ (Fin d)} {m : Fin N → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hm₀ : 0 < m₀) (hC : 1 ≤ C)
    (hopt : StarOptimal d N p e m) {B : Finset (Fin N)}
    (hB : ∀ i ∈ B, m₀ ≤ m i ∧ m i ≤ C * m₀) :
    ∑ i ∈ B, ∑ j ∈ B, ⟪e i, e j⟫ ≤
      ((2 : ℝ) ^ (1 - p) * C ^ p) ^ 2 * (B.card : ℝ) ^ (2 * p) := by
  set v : EuclideanSpace ℝ (Fin d) := ∑ i ∈ B, e i
  have hsum_eq : ∑ i ∈ B, ∑ j ∈ B, ⟪e i, e j⟫ = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
  rw [hsum_eq]
  rcases eq_or_ne v 0 with hv0 | hvne
  · rw [hv0, norm_zero, zero_pow (by norm_num)]
    positivity
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    let z : EuclideanSpace ℝ (Fin d) := (‖v‖⁻¹) • v
    have hz : ‖z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
    have hv_eq : ‖v‖ = ∑ i ∈ B, ⟪z, e i⟫ := by
      rw [← inner_sum]
      change ‖v‖ = ⟪(‖v‖⁻¹) • v, v⟫
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hnv.ne']
    have hv_le : ‖v‖ ≤ (2 : ℝ) ^ (1 - p) * C ^ p * (B.card : ℝ) ^ p := by
      calc ‖v‖ = ∑ i ∈ B, ⟪z, e i⟫ := hv_eq
        _ ≤ ∑ i ∈ B, |⟪z, e i⟫| := Finset.sum_le_sum (fun i _ => le_abs_self _)
        _ ≤ (2 : ℝ) ^ (1 - p) * C ^ p * (B.card : ℝ) ^ p :=
            sum_abs_inner_le_of_bucket hp0 hp1 hm₀ hC hopt hB hz Subset.rfl
    have hsq := pow_le_pow_left₀ hnv.le hv_le 2
    calc ‖v‖ ^ 2 ≤ ((2 : ℝ) ^ (1 - p) * C ^ p * (B.card : ℝ) ^ p) ^ 2 := hsq
      _ = ((2 : ℝ) ^ (1 - p) * C ^ p) ^ 2 * ((B.card : ℝ) ^ p) ^ 2 := by ring
      _ = ((2 : ℝ) ^ (1 - p) * C ^ p) ^ 2 * (B.card : ℝ) ^ (2 * p) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; ring_nf

/-- Coordinate Cauchy--Schwarz lower bound (Lemma 3):
    for any finite set `S` of unit vectors in `ℝ^d`, `|S|^2 / d ≤ ∑_{i,j ∈ S} ⟪e i, e j⟫^2`. -/
lemma sum_gram_sq_ge_card_sq_div_dim {d N : ℕ} (hd : 0 < d)
    {e : Fin N → EuclideanSpace ℝ (Fin d)} (hunit : ∀ i, ‖e i‖ = 1) (S : Finset (Fin N)) :
    (S.card : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, ⟪e i, e j⟫ ^ 2 := by
  have hcoord : ∀ i j : Fin N, ⟪e i, e j⟫ = ∑ r : Fin d, e i r * e j r := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_congr rfl
    intro r _
    simp [mul_comm]
  have hexpand : ∑ i ∈ S, ∑ j ∈ S, ⟪e i, e j⟫ ^ 2 =
      ∑ r : Fin d, ∑ s : Fin d, (∑ i ∈ S, e i r * e i s) ^ 2 := by
    calc ∑ i ∈ S, ∑ j ∈ S, ⟪e i, e j⟫ ^ 2
        = ∑ i ∈ S, ∑ j ∈ S, (∑ r : Fin d, e i r * e j r) * (∑ s : Fin d, e i s * e j s) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [sq, hcoord i j]
      _ = ∑ i ∈ S, ∑ j ∈ S, ∑ r : Fin d, ∑ s : Fin d, (e i r * e i s) * (e j r * e j s) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro s _
          ring
      _ = ∑ r : Fin d, ∑ s : Fin d, ∑ i ∈ S, ∑ j ∈ S, (e i r * e i s) * (e j r * e j s) := by
          rw [Finset.sum_comm]
          trans (∑ i ∈ S, ∑ r : Fin d, ∑ s : Fin d, ∑ j ∈ S, (e i r * e i s) * (e j r * e j s))
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]
      _ = ∑ r : Fin d, ∑ s : Fin d, (∑ i ∈ S, e i r * e i s) ^ 2 := by
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro s _
          rw [sq, Finset.sum_mul_sum]
  have hdiag : ∑ r : Fin d, (∑ i ∈ S, e i r ^ 2) ^ 2 ≤
      ∑ r : Fin d, ∑ s : Fin d, (∑ i ∈ S, e i r * e i s) ^ 2 := by
    apply Finset.sum_le_sum
    intro r _
    have hmem : r ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ r
    calc (∑ i ∈ S, e i r ^ 2) ^ 2
        = (∑ i ∈ S, e i r * e i r) ^ 2 := by simp [sq]
      _ ≤ ∑ s : Fin d, (∑ i ∈ S, e i r * e i s) ^ 2 :=
          Finset.single_le_sum (f := fun s : Fin d => (∑ i ∈ S, e i r * e i s) ^ 2)
            (fun s _ => sq_nonneg _) hmem
  have hcs : (∑ r : Fin d, ∑ i ∈ S, e i r ^ 2) ^ 2 ≤
      (d : ℝ) * ∑ r : Fin d, (∑ i ∈ S, e i r ^ 2) ^ 2 := by
    let x : Fin d → ℝ := fun r => ∑ i ∈ S, e i r ^ 2
    have hnn : 0 ≤ ∑ r : Fin d, ∑ s : Fin d, (x r - x s) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ r : Fin d, ∑ s : Fin d, (x r - x s) ^ 2 =
        2 * (d : ℝ) * (∑ r : Fin d, x r ^ 2) - 2 * (∑ r : Fin d, x r) ^ 2 := by
      have h1 : ∀ r s : Fin d, (x r - x s) ^ 2 = x r ^ 2 + x s ^ 2 - 2 * (x r * x s) := fun _ _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ r : Fin d, ∑ _s : Fin d, x r ^ 2 = (d : ℝ) * ∑ r : Fin d, x r ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      have hB : ∑ _r : Fin d, ∑ s : Fin d, x s ^ 2 = (d : ℝ) * ∑ s : Fin d, x s ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hC : ∑ r : Fin d, ∑ s : Fin d, 2 * (x r * x s) = 2 * (∑ r : Fin d, x r) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hA, hB, hC]; ring
    linarith
  have htrace : ∑ r : Fin d, ∑ i ∈ S, e i r ^ 2 = (S.card : ℝ) := by
    rw [Finset.sum_comm]
    have hnorm1 : ∀ i : Fin N, ∑ r : Fin d, e i r ^ 2 = 1 := by
      intro i
      have hn := EuclideanSpace.norm_sq_eq (e i)
      rw [hunit i, one_pow] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn.symm
    simp [hnorm1]
  rw [htrace] at hcs
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [hexpand]
  calc (S.card : ℝ) ^ 2 / (d : ℝ)
      ≤ ∑ r : Fin d, (∑ i ∈ S, e i r ^ 2) ^ 2 := (div_le_iff₀' hdpos).mpr hcs
    _ ≤ ∑ r : Fin d, ∑ s : Fin d, (∑ i ∈ S, e i r * e i s) ^ 2 := hdiag

/-! ### Part 3: Main Upper Bound Theorems -/

/-- **Theorem 2 (Sharp Equal-Mass Upper Bound):**
    If all masses are equal (`m i = m₀ > 0`), then `N ≤ 2 * (d / (2p - 1))^(1 / (2(1 - p)))`. -/
theorem equal_mass_upper_bound {d N : ℕ} {p m₀ : ℝ}
    {e : Fin N → EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1) (hm₀ : 0 < m₀)
    (hopt : StarOptimal d N p e (fun _ => m₀)) :
    (N : ℝ) ≤ 2 * ((d : ℝ) / (2 * p - 1)) ^ (1 / (2 * (1 - p))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h2p1 : 0 < 2 * p - 1 := by linarith
    simp only [Nat.cast_zero]
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2p1 : 0 < 2 * p - 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hlow := sum_gram_sq_ge_card_sq_div_dim hd hopt.1 (Finset.univ : Finset (Fin N))
  have hup := sum_gram_sq_le_of_bucket hp1 hp2 hm₀ (le_refl 1) hopt
    (B := Finset.univ) (fun _ _ => ⟨le_rfl, by linarith⟩)
  simp only [Finset.card_univ, Fintype.card_fin, Real.one_rpow, mul_one] at hlow hup
  have hcomb : (N : ℝ) ^ 2 / (d : ℝ) ≤
      (((2 : ℝ) ^ (1 - p)) ^ 2 / (2 * p - 1)) * (N : ℝ) ^ (2 * p) := hlow.trans hup
  have hN2p : 0 < (N : ℝ) ^ (2 * p) := Real.rpow_pos_of_pos hNpos (2 * p)
  have hstep : (N : ℝ) ^ (2 * (1 - p)) ≤
      ((2 : ℝ) ^ (1 - p)) ^ 2 * ((d : ℝ) / (2 * p - 1)) := by
    have hpow : (N : ℝ) ^ 2 / (N : ℝ) ^ (2 * p) = (N : ℝ) ^ (2 * (1 - p)) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hNpos]; ring_nf
    rw [← hpow, div_le_iff₀ hN2p]
    have hmul := (div_le_iff₀ hdpos).mp hcomb
    linarith [show (((2 : ℝ) ^ (1 - p)) ^ 2 / (2 * p - 1)) * (N : ℝ) ^ (2 * p) * (d : ℝ) =
        ((2 : ℝ) ^ (1 - p)) ^ 2 * ((d : ℝ) / (2 * p - 1)) * (N : ℝ) ^ (2 * p) by ring]
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hstep (by positivity : (0 : ℝ) ≤ 1 / (2 * (1 - p)))
  rw [← Real.rpow_mul hNpos.le, mul_one_div_cancel (by linarith : 2 * (1 - p) ≠ 0),
      Real.rpow_one] at hrpow
  rw [Real.mul_rpow (sq_nonneg _) (by positivity)] at hrpow
  have h2pow : (((2 : ℝ) ^ (1 - p)) ^ 2) ^ (1 / (2 * (1 - p))) = 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - p)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (1 - p) * (2 : ℕ) * (1 / (2 * (1 - p))) = 1 := by
      push_cast; field_simp [h1p.ne']
    rw [hexp, Real.rpow_one]
  rwa [h2pow] at hrpow

/-- **Theorem 1 (Polynomial Upper Bound for Arbitrary Positive Masses):**
    For `d ≥ 2`, `p ∈ (1/2, 1)`, and arbitrary positive masses `m_i > 0`,
    `N ≤ (2 + ⌊log(3d) / ((1 - p) log 2)⌋₊) * ((16p / (2p - 1)) * d)^(1 / (2(1 - p)))`. -/
theorem arbitrary_mass_upper_bound {d N : ℕ} {p : ℝ}
    {e : Fin N → EuclideanSpace ℝ (Fin d)} {m : Fin N → ℝ}
    (hd : 2 ≤ d) (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    (hopt : StarOptimal d N p e m) :
    (N : ℝ) ≤
      ((2 + ⌊Real.log (3 * (d : ℝ)) / ((1 - p) * Real.log 2)⌋₊ : ℕ) : ℝ) *
      (((16 * p) / (2 * p - 1)) * (d : ℝ)) ^ (1 / (2 * (1 - p))) := by
  have hd0 : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2p1 : 0 < 2 * p - 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := 2 + ⌊Real.log (3 * (d : ℝ)) / ((1 - p) * Real.log 2)⌋₊
  have hKpos : 0 < K := by omega
  have hKgt : 1 + Real.log (3 * (d : ℝ)) / ((1 - p) * Real.log 2) < (K : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.log (3 * (d : ℝ)) / ((1 - p) * Real.log 2))
    have hcast : (K : ℝ) = 2 + (⌊Real.log (3 * (d : ℝ)) / ((1 - p) * Real.log 2)⌋₊ : ℝ) := by
      dsimp [K]; push_cast; ring
    linarith
  -- Key separation constant ε = 1 / (2d)
  set ε : ℝ := 1 / (2 * (d : ℝ))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 4 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsep : (3 / 2 : ℝ) * (2 : ℝ) ^ ((1 - (K : ℝ)) * (1 - p)) ≤ ε := by
    have hexp : Real.log (3 * (d : ℝ)) ≤ ((K : ℝ) - 1) * (1 - p) * Real.log 2 := by
      have h1 : Real.log (3 * (d : ℝ)) / ((1 - p) * Real.log 2) ≤ (K : ℝ) - 1 := by linarith
      have h2 := (div_le_iff₀ (mul_pos h1p hlog2)).mp h1
      linarith
    have h2pow : 3 * (d : ℝ) ≤ (2 : ℝ) ^ (((K : ℝ) - 1) * (1 - p)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * (d : ℝ)),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      linarith
    have hneg : (2 : ℝ) ^ ((1 - (K : ℝ)) * (1 - p)) =
        ((2 : ℝ) ^ (((K : ℝ) - 1) * (1 - p)))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    rw [hneg]
    dsimp [ε]
    have hinv : ((2 : ℝ) ^ (((K : ℝ) - 1) * (1 - p)))⁻¹ ≤ (3 * (d : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) h2pow
    calc (3 / 2 : ℝ) * ((2 : ℝ) ^ (((K : ℝ) - 1) * (1 - p)))⁻¹
        ≤ (3 / 2 : ℝ) * (3 * (d : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 1 / (2 * (d : ℝ)) := by field_simp [hdpos.ne']
  -- Assign each index i to its dyadic bucket b(i) = ⌊log_2(m i)⌋ : ℤ
  let b : Fin N → ℤ := fun i => ⌊Real.log (m i) / Real.log 2⌋
  have hb_bounds : ∀ i : Fin N, (2 : ℝ) ^ (b i) ≤ m i ∧ m i < (2 : ℝ) ^ (b i + 1) := by
    intro i
    have hmi : 0 < m i := hopt.2.1 i
    have hfl1 : ((b i : ℤ) : ℝ) ≤ Real.log (m i) / Real.log 2 := Int.floor_le _
    have hfl2 : Real.log (m i) / Real.log 2 < ((b i : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.exp_log hmi]
      apply Real.exp_le_exp.mpr
      have := (le_div_iff₀ hlog2).mp hfl1
      linarith
    · rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.exp_log hmi]
      apply Real.exp_lt_exp.mpr
      have := (div_lt_iff₀ hlog2).mp hfl2
      push_cast
      linarith
  -- Partition Fin N into K residue classes S_s = {i | b(i) mod K = s}
  let res : Fin N → Fin K := fun i =>
    ⟨(b i % (K : ℤ)).toNat, by
      have hK0 : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hKpos
      have hmod1 : 0 ≤ b i % (K : ℤ) := Int.emod_nonneg (b i) hK0.ne'
      have hmod2 : b i % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos (b i) hK0
      omega⟩
  let S : Fin K → Finset (Fin N) := fun s => Finset.univ.filter (fun i => res i = s)
  -- Bound each residue class S_s
  have hS_bound : ∀ s : Fin K,
      ((S s).card : ℝ) ≤ (((16 * p) / (2 * p - 1)) * (d : ℝ)) ^ (1 / (2 * (1 - p))) := by
    intro s
    rcases Nat.eq_zero_or_pos (S s).card with h0 | hSpos
    · rw [h0, Nat.cast_zero]; positivity
    have hNs : (0 : ℝ) < ((S s).card : ℝ) := by exact_mod_cast hSpos
    -- Distinct buckets in S_s are separated by at least K
    have hdiff_K : ∀ i ∈ S s, ∀ j ∈ S s, b i ≠ b j → (K : ℤ) ≤ |b i - b j| := by
      intro i hi j hj hne
      have hri : res i = s := (Finset.mem_filter.mp hi).2
      have hrj : res j = s := (Finset.mem_filter.mp hj).2
      have hK0 : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hKpos
      have hmod_eq : b i % (K : ℤ) = b j % (K : ℤ) := by
        have h1 : (b i % (K : ℤ)).toNat = (b j % (K : ℤ)).toNat := by
          have := congr_arg Fin.val (hri.trans hrj.symm)
          exact this
        have hnn1 := Int.emod_nonneg (b i) hK0.ne'
        have hnn2 := Int.emod_nonneg (b j) hK0.ne'
        omega
      have hdvd : (K : ℤ) ∣ (b i - b j) := Int.dvd_iff_emod_eq_zero.mpr (by
        rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
      have hnz : b i - b j ≠ 0 := sub_ne_zero.mpr hne
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by intro h; apply hnz; rw [hq, h, mul_zero]
      rw [hq, abs_mul, abs_of_pos hK0]
      exact le_mul_of_one_le_right hK0.le (Int.one_le_abs hq0)
    -- Cross-bucket pairs satisfy (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) ≤ 0
    have hcross : ∀ i ∈ S s, ∀ j ∈ S s, b i ≠ b j →
        (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) ≤ 0 := by
      intro i hi j hj hne
      have hij : i ≠ j := fun h => hne (congr_arg b h)
      have hlow_in : -1 ≤ ⟪e i, e j⟫ := by
        have hcs := abs_real_inner_le_norm (e i) (e j)
        rw [hopt.1 i, hopt.1 j, mul_one] at hcs
        linarith [(abs_le.mp hcs).1]
      have hgap := hdiff_K i hi j hj hne
      have hup_in : ⟪e i, e j⟫ ≤ ε := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- b i < b j, so b j - b i ≥ K and m i ≤ m j
          have hsub : (K : ℤ) ≤ b j - b i := by
            rw [abs_of_neg (sub_neg.mpr hlt)] at hgap; linarith
          have hmi_le_mj : m i ≤ m j := by
            have h1 := (hb_bounds i).2
            have h2 := (hb_bounds j).1
            have h3 : (2 : ℝ) ^ (b i + 1) ≤ (2 : ℝ) ^ (b j) := by
              rw [← Real.rpow_intCast, ← Real.rpow_intCast]
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              exact_mod_cast (by omega : b i + 1 ≤ b j)
            linarith
          have hrat : m i / m j ≤ (2 : ℝ) ^ (1 - (K : ℝ)) := by
            have h1 := (hb_bounds i).2
            have h2 := (hb_bounds j).1
            have h2j : (0 : ℝ) < (2 : ℝ) ^ (b j) := by positivity
            calc m i / m j ≤ (2 : ℝ) ^ (b i + 1) / (2 : ℝ) ^ (b j) :=
                  div_le_div₀ (by positivity) h1.le h2j h2
              _ = (2 : ℝ) ^ (((b i + 1 : ℤ) : ℝ) - ((b j : ℤ) : ℝ)) := by
                  rw [← Real.rpow_intCast, ← Real.rpow_intCast,
                      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
              _ ≤ (2 : ℝ) ^ (1 - (K : ℝ)) := by
                  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  have hsub' : (K : ℝ) ≤ (b j : ℝ) - (b i : ℝ) := by exact_mod_cast hsub
                  push_cast; linarith
          have hpib := pairwise_inner_bound hp1 hp2 hopt hij.symm hmi_le_mj
          rw [real_inner_comm] at hpib
          have hpow : (m i / m j) ^ (1 - p) ≤ (2 : ℝ) ^ ((1 - (K : ℝ)) * (1 - p)) := by
            calc (m i / m j) ^ (1 - p)
                ≤ ((2 : ℝ) ^ (1 - (K : ℝ))) ^ (1 - p) :=
                  Real.rpow_le_rpow (div_nonneg (hopt.2.1 i).le (hopt.2.1 j).le) hrat h1p.le
              _ = (2 : ℝ) ^ ((1 - (K : ℝ)) * (1 - p)) := by
                  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          calc ⟪e i, e j⟫ ≤ (3 / 2 : ℝ) * (m i / m j) ^ (1 - p) := hpib
            _ ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ ((1 - (K : ℝ)) * (1 - p)) := by nlinarith
            _ ≤ ε := hsep
        · -- b j < b i, symmetric
          have hsub : (K : ℤ) ≤ b i - b j := by
            rw [abs_of_pos (sub_pos.mpr hgt)] at hgap; linarith
          have hmj_le_mi : m j ≤ m i := by
            have h1 := (hb_bounds j).2
            have h2 := (hb_bounds i).1
            have h3 : (2 : ℝ) ^ (b j + 1) ≤ (2 : ℝ) ^ (b i) := by
              rw [← Real.rpow_intCast, ← Real.rpow_intCast]
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              exact_mod_cast (by omega : b j + 1 ≤ b i)
            linarith
          have hrat : m j / m i ≤ (2 : ℝ) ^ (1 - (K : ℝ)) := by
            have h1 := (hb_bounds j).2
            have h2 := (hb_bounds i).1
            have h2i : (0 : ℝ) < (2 : ℝ) ^ (b i) := by positivity
            calc m j / m i ≤ (2 : ℝ) ^ (b j + 1) / (2 : ℝ) ^ (b i) :=
                  div_le_div₀ (by positivity) h1.le h2i h2
              _ = (2 : ℝ) ^ (((b j + 1 : ℤ) : ℝ) - ((b i : ℤ) : ℝ)) := by
                  rw [← Real.rpow_intCast, ← Real.rpow_intCast,
                      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
              _ ≤ (2 : ℝ) ^ (1 - (K : ℝ)) := by
                  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  have hsub' : (K : ℝ) ≤ (b i : ℝ) - (b j : ℝ) := by exact_mod_cast hsub
                  push_cast; linarith
          have hpib := pairwise_inner_bound hp1 hp2 hopt hij hmj_le_mi
          have hpow : (m j / m i) ^ (1 - p) ≤ (2 : ℝ) ^ ((1 - (K : ℝ)) * (1 - p)) := by
            calc (m j / m i) ^ (1 - p)
                ≤ ((2 : ℝ) ^ (1 - (K : ℝ))) ^ (1 - p) :=
                  Real.rpow_le_rpow (div_nonneg (hopt.2.1 j).le (hopt.2.1 i).le) hrat h1p.le
              _ = (2 : ℝ) ^ ((1 - (K : ℝ)) * (1 - p)) := by
                  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          calc ⟪e i, e j⟫ ≤ (3 / 2 : ℝ) * (m j / m i) ^ (1 - p) := hpib
            _ ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ ((1 - (K : ℝ)) * (1 - p)) := by nlinarith
            _ ≤ ε := hsep
      nlinarith
    -- Lower bound on Sval = ∑_{i,j ∈ S s} (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε)
    let Sval : ℝ := ∑ i ∈ S s, ∑ j ∈ S s, (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε)
    have hlow_S : ((S s).card : ℝ) ^ 2 / (2 * (d : ℝ)) ≤ Sval := by
      have hexp : Sval = (∑ i ∈ S s, ∑ j ∈ S s, ⟪e i, e j⟫ ^ 2) +
          (1 - ε) * (∑ i ∈ S s, ∑ j ∈ S s, ⟪e i, e j⟫) - ε * ((S s).card : ℝ) ^ 2 := by
        dsimp [Sval]
        have h1 : ∀ i j, (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) =
            ⟪e i, e j⟫ ^ 2 + (1 - ε) * ⟪e i, e j⟫ - ε := fun i j => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        ring
      have hgram_nn : 0 ≤ ∑ i ∈ S s, ∑ j ∈ S s, ⟪e i, e j⟫ := by
        have : ∑ i ∈ S s, ∑ j ∈ S s, ⟪e i, e j⟫ = ‖∑ i ∈ S s, e i‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          apply Finset.sum_congr rfl; intro i _; rw [inner_sum]
        rw [this]; exact sq_nonneg _
      have hcs := sum_gram_sq_ge_card_sq_div_dim hd0 hopt.1 (S s)
      rw [hexp]
      have hε_eq : ((S s).card : ℝ) ^ 2 / (d : ℝ) - ε * ((S s).card : ℝ) ^ 2 =
          ((S s).card : ℝ) ^ 2 / (2 * (d : ℝ)) := by
        dsimp [ε]; field_simp [hdpos.ne']; ring
      nlinarith
    -- Upper bound on Sval by decomposing S_s into dyadic buckets B_r
    let R : Finset ℤ := (S s).image b
    let B : ℤ → Finset (Fin N) := fun r => (S s).filter (fun i => b i = r)
    have hpart_sum : ∀ f : Fin N → ℝ, ∑ i ∈ S s, f i = ∑ r ∈ R, ∑ i ∈ B r, f i := by
      intro f
      exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem b hi) f).symm
    have hcard_part : ((S s).card : ℝ) = ∑ r ∈ R, ((B r).card : ℝ) := by
      have := hpart_sum (fun _ => (1 : ℝ))
      simpa using this
    have hup_S : Sval ≤ ((8 * p) / (2 * p - 1)) * ((S s).card : ℝ) ^ (2 * p) := by
      have hdrop : Sval ≤ ∑ r ∈ R, ∑ i ∈ B r, ∑ j ∈ B r,
          (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) := by
        dsimp [Sval]
        rw [hpart_sum (fun i => ∑ j ∈ S s, (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε))]
        apply Finset.sum_le_sum
        intro r _
        apply Finset.sum_le_sum
        intro i hi
        have hiS : i ∈ S s := (Finset.mem_filter.mp hi).1
        have hbi : b i = r := (Finset.mem_filter.mp hi).2
        rw [hpart_sum (fun j => (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε))]
        have hrR : r ∈ R := Finset.mem_image.mpr ⟨i, hiS, hbi⟩
        calc ∑ r' ∈ R, ∑ j ∈ B r', (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε)
            = (∑ j ∈ B r, (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε)) +
              ∑ r' ∈ R.erase r, ∑ j ∈ B r', (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) := by
              rw [← Finset.add_sum_erase _ _ hrR]
          _ ≤ ∑ j ∈ B r, (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) := by
              have hnonpos : ∑ r' ∈ R.erase r, ∑ j ∈ B r',
                  (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) ≤ 0 := by
                apply Finset.sum_nonpos
                intro r' hr'
                apply Finset.sum_nonpos
                intro j hj
                have hjS : j ∈ S s := (Finset.mem_filter.mp hj).1
                have hbj : b j = r' := (Finset.mem_filter.mp hj).2
                have hne : b i ≠ b j := by rw [hbi, hbj]; exact (Finset.ne_of_mem_erase hr').symm
                exact hcross i hiS j hjS hne
              linarith
      have hbucket : ∀ r ∈ R,
          ∑ i ∈ B r, ∑ j ∈ B r, (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) ≤
          ((8 * p) / (2 * p - 1)) * ((B r).card : ℝ) ^ (2 * p) := by
        intro r _
        have hBr : ∀ i ∈ B r, (2 : ℝ) ^ r ≤ m i ∧ m i ≤ 2 * (2 : ℝ) ^ r := by
          intro i hi
          have hbi : b i = r := (Finset.mem_filter.mp hi).2
          have hb := hb_bounds i
          rw [hbi] at hb
          constructor
          · exact hb.1
          · have h2 : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by
              rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
            linarith [hb.2, h2]
        have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        have hsq_b := sum_gram_sq_le_of_bucket hp1 hp2 h2r (by norm_num : (1 : ℝ) ≤ 2) hopt hBr
        have hsum_b := sum_gram_le_of_bucket (by linarith) hp2 h2r (by norm_num : (1 : ℝ) ≤ 2) hopt hBr
        have h2const : (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ p = 2 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf; exact Real.rpow_one 2
        rw [h2const] at hsq_b hsum_b
        have hexpB : ∑ i ∈ B r, ∑ j ∈ B r, (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) =
            (∑ i ∈ B r, ∑ j ∈ B r, ⟪e i, e j⟫ ^ 2) +
            (1 - ε) * (∑ i ∈ B r, ∑ j ∈ B r, ⟪e i, e j⟫) - ε * ((B r).card : ℝ) ^ 2 := by
          have h1 : ∀ i j, (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) =
              ⟪e i, e j⟫ ^ 2 + (1 - ε) * ⟪e i, e j⟫ - ε := fun i j => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
          ring
        have hgram_nn : 0 ≤ ∑ i ∈ B r, ∑ j ∈ B r, ⟪e i, e j⟫ := by
          have : ∑ i ∈ B r, ∑ j ∈ B r, ⟪e i, e j⟫ = ‖∑ i ∈ B r, e i‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, sum_inner]
            apply Finset.sum_congr rfl; intro i _; rw [inner_sum]
          rw [this]; exact sq_nonneg _
        rw [hexpB]
        have h1mε : (1 - ε) * (∑ i ∈ B r, ∑ j ∈ B r, ⟪e i, e j⟫) ≤
            ∑ i ∈ B r, ∑ j ∈ B r, ⟪e i, e j⟫ := by nlinarith
        have hcoeff : (2 : ℝ) ^ 2 / (2 * p - 1) + (2 : ℝ) ^ 2 = (8 * p) / (2 * p - 1) := by
          field_simp [h2p1.ne']; ring
        have hεsq : 0 ≤ ε * ((B r).card : ℝ) ^ 2 := by positivity
        calc (∑ i ∈ B r, ∑ j ∈ B r, ⟪e i, e j⟫ ^ 2) +
              (1 - ε) * (∑ i ∈ B r, ∑ j ∈ B r, ⟪e i, e j⟫) - ε * ((B r).card : ℝ) ^ 2
            ≤ ((2 : ℝ) ^ 2 / (2 * p - 1)) * ((B r).card : ℝ) ^ (2 * p) +
              (2 : ℝ) ^ 2 * ((B r).card : ℝ) ^ (2 * p) := by linarith
          _ = ((8 * p) / (2 * p - 1)) * ((B r).card : ℝ) ^ (2 * p) := by
              rw [← add_mul, hcoeff]
      calc Sval ≤ ∑ r ∈ R, ∑ i ∈ B r, ∑ j ∈ B r, (⟪e i, e j⟫ + 1) * (⟪e i, e j⟫ - ε) := hdrop
        _ ≤ ∑ r ∈ R, ((8 * p) / (2 * p - 1)) * ((B r).card : ℝ) ^ (2 * p) :=
            Finset.sum_le_sum hbucket
        _ = ((8 * p) / (2 * p - 1)) * ∑ r ∈ R, ((B r).card : ℝ) ^ (2 * p) := by
            rw [← Finset.mul_sum]
        _ ≤ ((8 * p) / (2 * p - 1)) * (∑ r ∈ R, ((B r).card : ℝ)) ^ (2 * p) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_rpow_le_rpow_sum R (fun r => ((B r).card : ℝ)) (by linarith)
              (fun _ _ => Nat.cast_nonneg _)
        _ = ((8 * p) / (2 * p - 1)) * ((S s).card : ℝ) ^ (2 * p) := by rw [← hcard_part]
    -- Solve for (S s).card
    have hcomb : ((S s).card : ℝ) ^ 2 / (2 * (d : ℝ)) ≤
        ((8 * p) / (2 * p - 1)) * ((S s).card : ℝ) ^ (2 * p) := hlow_S.trans hup_S
    have hN2p : 0 < ((S s).card : ℝ) ^ (2 * p) := Real.rpow_pos_of_pos hNs (2 * p)
    have hstep : ((S s).card : ℝ) ^ (2 * (1 - p)) ≤ ((16 * p) / (2 * p - 1)) * (d : ℝ) := by
      have hpow : ((S s).card : ℝ) ^ 2 / ((S s).card : ℝ) ^ (2 * p) =
          ((S s).card : ℝ) ^ (2 * (1 - p)) := by
        rw [← Real.rpow_natCast ((S s).card : ℝ) 2, ← Real.rpow_sub hNs]; ring_nf
      rw [← hpow, div_le_iff₀ hN2p]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hcomb
      linarith [show ((8 * p) / (2 * p - 1)) * ((S s).card : ℝ) ^ (2 * p) * (2 * (d : ℝ)) =
          ((16 * p) / (2 * p - 1)) * (d : ℝ) * ((S s).card : ℝ) ^ (2 * p) by ring]
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hNs.le _) hstep
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (1 - p)))
    rw [← Real.rpow_mul hNs.le, mul_one_div_cancel (by linarith : 2 * (1 - p) ≠ 0),
        Real.rpow_one] at hrpow
    exact hrpow
  -- Sum over all s ∈ Fin K
  have hcard_total : (N : ℝ) = ∑ s : Fin K, ((S s).card : ℝ) := by
    have h1 : (Finset.univ : Finset (Fin N)).card =
        ∑ s : Fin K, (S s).card := by
      have := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
        (t := (Finset.univ : Finset (Fin K))) (g := res) (fun _ _ => Finset.mem_univ _)
        (fun _ => (1 : ℕ))
      simpa [S] using this.symm
    have h2 : N = ∑ s : Fin K, (S s).card := by simpa using h1
    exact_mod_cast h2
  rw [hcard_total]
  calc ∑ s : Fin K, ((S s).card : ℝ)
      ≤ ∑ _s : Fin K, (((16 * p) / (2 * p - 1)) * (d : ℝ)) ^ (1 / (2 * (1 - p))) :=
        Finset.sum_le_sum (fun s _ => hS_bound s)
    _ = (K : ℝ) * (((16 * p) / (2 * p - 1)) * (d : ℝ)) ^ (1 / (2 * (1 - p))) := by
        simp [Finset.sum_const]

/-- **Corollary (Total Branching Degree Upper Bound):**
    For any branching point with `N_out` outgoing edges and `N_in` incoming edges each
    satisfying `StarOptimal`, the total degree `N_out + N_in` is at most
    `2 * (2 + ⌊log(3d) / ((1 - p) log 2)⌋₊) * ((16p / (2p - 1)) * d)^(1 / (2(1 - p)))`. -/
theorem branching_total_degree_upper_bound {d N_out N_in : ℕ} {p : ℝ}
    {e_out : Fin N_out → EuclideanSpace ℝ (Fin d)} {m_out : Fin N_out → ℝ}
    {e_in : Fin N_in → EuclideanSpace ℝ (Fin d)} {m_in : Fin N_in → ℝ}
    (hd : 2 ≤ d) (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    (hout : StarOptimal d N_out p e_out m_out)
    (hin : StarOptimal d N_in p e_in m_in) :
    ((N_out + N_in : ℕ) : ℝ) ≤
      2 * ((2 + ⌊Real.log (3 * (d : ℝ)) / ((1 - p) * Real.log 2)⌋₊ : ℕ) : ℝ) *
      (((16 * p) / (2 * p - 1)) * (d : ℝ)) ^ (1 / (2 * (1 - p))) := by
  have h1 := arbitrary_mass_upper_bound hd hp1 hp2 hout
  have h2 := arbitrary_mass_upper_bound hd hp1 hp2 hin
  rw [Nat.cast_add]
  linarith

/-! ### Part 4: Cone-Lifted Antipodal Reduction and Explicit Lower Bound -/

/-- Lift a vector `u ∈ ℝ^(d-1)` into `ℝ^d` with last coordinate `-a` and orthogonal scale `√(1 - a^2)`. -/
def liftCone (d : ℕ) (a : ℝ) (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun r => Real.sqrt (1 - a ^ 2) * u r) (-a))

/-- The last standard basis vector `e_last = (0, ..., 0, 1) ∈ ℝ^(d+1)`. -/
def eLast (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun _ => (0 : ℝ)) 1)

lemma norm_eLast (d : ℕ) : ‖eLast d‖ = 1 := by
  have hsq : ‖eLast d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [eLast, PiLp.toLp_apply]
  nlinarith [norm_nonneg (eLast d)]

lemma norm_liftCone {d : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖liftCone d a u‖ = 1 := by
  have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hsq : ‖liftCone d a u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [liftCone, PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last,
      Real.norm_eq_abs, sq_abs, neg_sq]
    have hsum : ∑ i : Fin d, (Real.sqrt (1 - a ^ 2) * u i) ^ 2 = (1 - a ^ 2) * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, Real.sq_sqrt h1a, Real.norm_eq_abs, sq_abs]
    rw [hsum, hu, one_pow, mul_one]
    ring
  nlinarith [norm_nonneg (liftCone d a u)]

/-- Helper: `Φ(x) = x^(2p) - x^2` is increasing on `[0, 1/2]` for `p ∈ (1/2, 1)`. -/
lemma phi_mono_on_half {p x y : ℝ} (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x ^ (2 * p) - x ^ 2 ≤ y ^ (2 * p) - y ^ 2 := by
  -- Show p * 2^(2 - 2p) ≥ 1 via concavity of log, or directly via (2p)^(1/(2-2p)) ≥ ...
  -- Actually: f(t) = t^(2p) - t^2 has derivative 2t * (p * t^(2p-2) - 1) ≥ 0 on (0, 1/2]
  have h2p_gt1 : 1 < 2 * p := by linarith
  have hp_pow : 1 ≤ p * (2 : ℝ) ^ (2 - 2 * p) := by
    -- Equivalently 2^(2p - 2) ≤ p, i.e. (1/2)^(2 - 2p) ≤ p.
    -- Use weighted AM-GM / concavity of t ↦ 2^t? Wait: 2^(2p - 2) = 2^(2(p-1)) = (1/4)^(1-p)
    -- Wait: by convexity of t ↦ (1/4)^t on [0, 1/2] at t = 1 - p ∈ (0, 1/2):
    -- t = (1 - 2(1-p)) * 0 + 2(1-p) * (1/2) = (2p - 1) * 0 + (2 - 2p) * (1/2)!
    -- So (1/4)^(1-p) ≤ (2p - 1) * (1/4)^0 + (2 - 2p) * (1/4)^(1/2) = (2p - 1) + (2 - 2p) * (1/2) = p!!
    have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => ((1 / 4 : ℝ) ^ t)) :=
      convexOn_rpow_left (by norm_num)
    have hcomb := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ((1 / 2 : ℝ)))
      (by linarith : (0 : ℝ) ≤ 2 * p - 1) (by linarith : (0 : ℝ) ≤ 2 - 2 * p) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.rpow_zero, mul_one] at hcomb
    have hhalf : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    have harg : (2 - 2 * p) * (1 / 2 : ℝ) = 1 - p := by ring
    rw [hhalf, harg] at hcomb
    have h14 : (1 / 4 : ℝ) ^ (1 - p) = ((2 : ℝ) ^ (2 - 2 * p))⁻¹ := by
      have : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℝ))⁻¹ := by norm_num
      rw [this, Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    rw [h14] at hcomb
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 - 2 * p) := by positivity
    have hle : ((2 : ℝ) ^ (2 - 2 * p))⁻¹ ≤ p := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle hpos2.le
    rwa [inv_mul_cancel₀ hpos2.ne'] at hmul
  -- Prove monotonicity via monotoneOn_of_deriv_nonneg on [0, 1/2]
  have hmono : MonotoneOn (fun t : ℝ => t ^ (2 * p) - t ^ 2) (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact (Real.continuous_rpow_const (by linarith)).continuousOn.sub
        (continuous_pow 2).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).sub (hasDerivAt_pow 2 t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun t : ℝ => t ^ (2 * p) - t ^ 2)
          (2 * p * t ^ (2 * p - 1) - 2 * t) t := by
        have h1 := Real.hasDerivAt_rpow_const (p := 2 * p) (x := t) (Or.inl ht.1.ne')
        have h2 := hasDerivAt_pow 2 t
        convert h1.sub h2 using 1
        norm_num
      rw [hd.deriv]
      have ht2 : (2 : ℝ) ^ (2 - 2 * p) ≤ t ^ (2 * p - 2) := by
        have hinv : t⁻¹ ≥ 2 := by
          rw [ge_iff_le, le_inv_comm₀ (by norm_num) ht.1]; linarith [ht.2]
        have h1 : (2 : ℝ) ^ (2 - 2 * p) ≤ (t⁻¹) ^ (2 - 2 * p) :=
          Real.rpow_le_rpow (by norm_num) hinv (by linarith)
        rw [Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le] at h1
        simpa [show -(2 - 2 * p) = 2 * p - 2 by ring] using h1
      have ht_eq : t ^ (2 * p - 1) = t * t ^ (2 * p - 2) := by
        conv_lhs => rw [show (2 * p - 1 : ℝ) = 1 + (2 * p - 2) by ring]
        rw [Real.rpow_add ht.1, Real.rpow_one]
      rw [ht_eq]
      have hmul : 1 ≤ p * t ^ (2 * p - 2) := hp_pow.trans (mul_le_mul_of_nonneg_left ht2 (by linarith))
      nlinarith [ht.1]
  exact hmono ⟨hx0, hxy.trans hy⟩ ⟨hx0.trans hxy, hy⟩ hxy

/-- Complement symmetry: for `p ∈ (1/2, 1)` and `x ∈ [0, 1/2]`,
    `x^(2p) - x^2 ≤ (1 - x)^(2p) - (1 - x)^2`. -/
lemma phi_le_complement {p x : ℝ} (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ^ (2 * p) - x ^ 2 ≤ (1 - x) ^ (2 * p) - (1 - x) ^ 2 := by
  let h : ℝ → ℝ := fun t => ((1 - t) ^ (2 * p) - (1 - t) ^ 2) - (t ^ (2 * p) - t ^ 2)
  -- Show h is concave on [0, 1/2] with h(0) = 0 and h(1/2) = 0
  have hconc : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) h := by
    have hderiv1 : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt h (2 - 2 * p * ((1 - s) ^ (2 * p - 1) + s ^ (2 * p - 1))) s := by
      intro s hs
      have h1ms : 0 < 1 - s := by linarith [hs.2]
      have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun u : ℝ => (1 - u) ^ (2 * p))
          (2 * p * (1 - s) ^ (2 * p - 1) * (-1)) s :=
        (Real.hasDerivAt_rpow_const (p := 2 * p) (x := 1 - s) (Or.inl h1ms.ne')).comp s hlin
      have hd2 : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) (2 * (1 - s) * (-1)) s :=
        ((hasDerivAt_pow 2 (1 - s)).comp s hlin).congr_deriv (by norm_num)
      have hd3 := Real.hasDerivAt_rpow_const (p := 2 * p) (x := s) (Or.inl hs.1.ne')
      have hd4 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by norm_num)
      exact ((hd1.sub hd2).sub (hd3.sub hd4)).congr_deriv (by ring)
    have hderiv2 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt (deriv h) (2 * p * (2 * p - 1) * ((1 - t) ^ (2 * p - 2) - t ^ (2 * p - 2))) t := by
      intro t ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hloc : deriv h =ᶠ[nhds t] (fun s => 2 - 2 * p * ((1 - s) ^ (2 * p - 1) + s ^ (2 * p - 1))) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun s hs => (hderiv1 s hs).deriv)
      have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s : ℝ => (1 - s) ^ (2 * p - 1))
          ((2 * p - 1) * (1 - t) ^ (2 * p - 2) * (-1)) t :=
        ((Real.hasDerivAt_rpow_const (p := 2 * p - 1) (x := 1 - t) (Or.inl h1mt.ne')).comp t hlin).congr_deriv
          (by ring_nf)
      have hd2 : HasDerivAt (fun s : ℝ => s ^ (2 * p - 1)) ((2 * p - 1) * t ^ (2 * p - 2)) t :=
        (Real.hasDerivAt_rpow_const (p := 2 * p - 1) (x := t) (Or.inl ht.1.ne')).congr_deriv (by ring_nf)
      have hd_rhs : HasDerivAt (fun s => 2 - 2 * p * ((1 - s) ^ (2 * p - 1) + s ^ (2 * p - 1)))
          (2 * p * (2 * p - 1) * ((1 - t) ^ (2 * p - 2) - t ^ (2 * p - 2))) t :=
        ((hasDerivAt_const t (2 : ℝ)).sub ((hd1.add hd2).const_mul (2 * p))).congr_deriv (by ring)
      exact hd_rhs.congr_of_eventuallyEq hloc
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 (1 / 2))
    · have hc1 : Continuous (fun t : ℝ => (1 - t) ^ (2 * p)) :=
        (Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub continuous_id)
      have hc2 : Continuous (fun t : ℝ => t ^ (2 * p)) :=
        Real.continuous_rpow_const (by linarith)
      exact ((hc1.sub ((continuous_const.sub continuous_id).pow 2)).sub
        (hc2.sub (continuous_pow 2))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv1 t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv2 t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      rw [Function.iterate_succ_apply', Function.iterate_one, (hderiv2 t ht).deriv]
      have hcmp : (1 - t) ^ (2 * p - 2) ≤ t ^ (2 * p - 2) := by
        rw [show (2 * p - 2 : ℝ) = -(2 - 2 * p) by ring, Real.rpow_neg h1mt.le, Real.rpow_neg ht.1.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ht.1 _)
          (Real.rpow_le_rpow ht.1.le (by linarith [ht.2]) (by linarith))
      exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (sub_nonpos.mpr hcmp)
  have h0 : h 0 = 0 := by
    dsimp [h]; simp [Real.zero_rpow (by linarith : 2 * p ≠ 0)]
  have hhalf : h (1 / 2) = 0 := by
    dsimp [h]; norm_num
  have hcomb := hconc.2 (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
    (by linarith : (0 : ℝ) ≤ 1 - 2 * x) (by linarith : (0 : ℝ) ≤ 2 * x) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h0, hhalf] at hcomb
  have harg : 2 * x * (1 / 2 : ℝ) = x := by ring
  rw [harg] at hcomb
  dsimp [h] at hcomb
  linarith

/-- **Cone-Lifted Antipodal Reduction:**
    Given `m ≥ 1` unit vectors `u_1, ..., u_m ∈ S^{d-1} ⊂ ℝ^d`, lifting the `2m` antipodal
    vectors `±u_j` to a cone in `ℝ^(d+1)` gives an optimal star flow of degree `2m + 1`
    whenever every signed sub-sum of support size `s ∈ {2, ..., m}` obeys the reduced bound. -/
theorem cone_antipodal_optimal {d m : ℕ} {p : ℝ}
    (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1) (hm : 1 ≤ m)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1)
    (hred : ∀ (σ : Fin m → ℤ),
      (∀ j, σ j = -1 ∨ σ j = 0 ∨ σ j = 1) →
      let s := (Finset.univ.filter (fun j => σ j ≠ 0)).card
      2 ≤ s →
      (1 - ((2 * m : ℕ) : ℝ) ^ (2 * p - 2)) * ‖∑ j : Fin m, (σ j : ℝ) • u j‖ ^ 2 ≤
        (s : ℝ) ^ (2 * p) - (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2)) :
    ∃ (e : Fin (2 * m) → EuclideanSpace ℝ (Fin (d + 1)))
      (e₀ : EuclideanSpace ℝ (Fin (d + 1))),
      BranchingOptimal (d + 1) (2 * m) p e e₀ (fun _ => 1) := by
  set n : ℕ := 2 * m
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set a : ℝ := (n : ℝ) ^ (p - 1)
  have ha0 : 0 < a := Real.rpow_pos_of_pos hn_pos (p - 1)
  have ha1 : a < 1 := by
    dsimp [a]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n by omega)) (by linarith)
  have ha2 : a ^ 2 = (n : ℝ) ^ (2 * p - 2) := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; ring_nf
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  -- Define antipodal vectors v : Fin (2*m) → EuclideanSpace ℝ (Fin d)
  let v : Fin (2 * m) → EuclideanSpace ℝ (Fin d) := fun i =>
    if h : i.1 < m then u ⟨i.1, h⟩ else -(u ⟨i.1 - m, by omega⟩)
  have hv_norm : ∀ i : Fin (2 * m), ‖v i‖ = 1 := by
    intro i; dsimp [v]; split_ifs with h
    · exact hu ⟨i.1, h⟩
    · rw [norm_neg]; exact hu ⟨i.1 - m, by omega⟩
  have hv_sum : ∑ i : Fin (2 * m), v i = 0 := by
    let e2 : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
    rw [← Equiv.sum_comp e2 v, Fin.sum_univ_add]
    have h1 : ∑ j : Fin m, v (e2 (Fin.castAdd m j)) = ∑ j : Fin m, u j := by
      apply Finset.sum_congr rfl; intro j _
      dsimp [v, e2]; simp [Fin.is_lt]
    have h2 : ∑ j : Fin m, v (e2 (Fin.natAdd m j)) = ∑ j : Fin m, -(u j) := by
      apply Finset.sum_congr rfl; intro j _
      have hnot : ¬ ((e2 (Fin.natAdd m j)).1 < m) := by
        simp [e2]
      change (if h : (e2 (Fin.natAdd m j)).1 < m then u ⟨_, h⟩ else -(u ⟨_, _⟩)) = -(u j)
      rw [dif_neg hnot]
      congr 2; ext; simp [e2]
    rw [h1, h2, Finset.sum_neg_distrib, add_neg_cancel]
  -- Define lifted unit vectors e_i and source vector e₀
  let e : Fin (2 * m) → EuclideanSpace ℝ (Fin (d + 1)) := fun i => liftCone d a (v i)
  refine ⟨e, eLast d, ?_, norm_eLast d, ?_⟩
  · refine ⟨fun i => norm_liftCone ha0.le ha1.le (hv_norm i), fun _ => by norm_num, ?_⟩
    intro I
    simp only [Real.one_rpow, one_smul, Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Compute ‖∑ i ∈ I, e i‖^2 = |I|^2 * a^2 + (1 - a^2) * ‖∑ i ∈ I, v i‖^2
    have hnorm_I : ‖∑ i ∈ I, e i‖ ^ 2 =
        (I.card : ℝ) ^ 2 * a ^ 2 + (1 - a ^ 2) * ‖∑ i ∈ I, v i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hcoord_sum : ∀ r : Fin (d + 1), (∑ i ∈ I, e i) r = ∑ i ∈ I, (e i) r := by
        intro r
        induction I using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih => simp [ih]
      simp_rw [hcoord_sum, Real.norm_eq_abs, sq_abs]
      have hlast : (∑ i ∈ I, (e i) (Fin.last d)) ^ 2 = (I.card : ℝ) ^ 2 * a ^ 2 := by
        have : ∀ i : Fin (2 * m), (e i) (Fin.last d) = -a := fun i => by
          simp [e, liftCone]
        simp [this, mul_pow]
      have hfirst : ∑ r : Fin d, (∑ i ∈ I, (e i) r.castSucc) ^ 2 =
          (1 - a ^ 2) * ‖∑ i ∈ I, v i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        have hcr : ∀ i : Fin (2 * m), (e i) r.castSucc = Real.sqrt (1 - a ^ 2) * (v i) r := fun i => by
          simp [e, liftCone]
        have hvr : (∑ i ∈ I, v i) r = ∑ i ∈ I, (v i) r := by
          induction I using Finset.cons_induction with
          | empty => simp
          | cons x s hx ih => simp [ih]
        simp_rw [hcr, ← Finset.mul_sum, mul_pow, Real.sq_sqrt h1a2, Real.norm_eq_abs, sq_abs, hvr]
      rw [hfirst, hlast]; ring
    rw [hnorm_I]
    -- Reduce to J of size ≤ m using complement if |I| > m
    suffices hJ : ∀ J : Finset (Fin (2 * m)), J.card ≤ m →
        (1 - a ^ 2) * ‖∑ i ∈ J, v i‖ ^ 2 ≤ (J.card : ℝ) ^ (2 * p) - (J.card : ℝ) ^ 2 * a ^ 2 by
      by_cases hle : I.card ≤ m
      · linarith [hJ I hle]
      · have hcle : Iᶜ.card ≤ m := by
          have := Finset.card_add_card_compl I
          simp only [Fintype.card_fin] at this
          omega
        have hcomp_v : ‖∑ i ∈ I, v i‖ = ‖∑ i ∈ Iᶜ, v i‖ := by
          have hadd := Finset.sum_add_sum_compl I v
          rw [hv_sum] at hadd
          have heq : ∑ i ∈ I, v i = -(∑ i ∈ Iᶜ, v i) := eq_neg_of_add_eq_zero_left hadd
          rw [heq, norm_neg]
        have hJ_c := hJ Iᶜ hcle
        rw [← hcomp_v] at hJ_c
        -- Show Φ(|Iᶜ|) ≤ Φ(|I|) via phi_le_complement
        have hphi : (Iᶜ.card : ℝ) ^ (2 * p) - (Iᶜ.card : ℝ) ^ 2 * a ^ 2 ≤
            (I.card : ℝ) ^ (2 * p) - (I.card : ℝ) ^ 2 * a ^ 2 := by
          set x : ℝ := (Iᶜ.card : ℝ) / (n : ℝ)
          have hx0 : 0 ≤ x := by positivity
          have hx1 : x ≤ 1 / 2 := by
            dsimp [x, n]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (Iᶜ.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcle
            push_cast; linarith
          have h1mx : 1 - x = (I.card : ℝ) / (n : ℝ) := by
            have htot : (I.card : ℝ) + (Iᶜ.card : ℝ) = (n : ℝ) := by
              have := Finset.card_add_card_compl I
              simp only [Fintype.card_fin] at this
              exact_mod_cast this
            dsimp [x]; field_simp [hn_pos.ne']; linarith
          have hcomp_phi := phi_le_complement hp1 hp2 hx0 hx1
          rw [h1mx] at hcomp_phi
          have hmul := mul_le_mul_of_nonneg_left hcomp_phi (Real.rpow_nonneg hn_pos.le (2 * p))
          have hscale : ∀ k : ℕ, (n : ℝ) ^ (2 * p) * (((k : ℝ) / (n : ℝ)) ^ (2 * p) -
              ((k : ℝ) / (n : ℝ)) ^ 2) = (k : ℝ) ^ (2 * p) - (k : ℝ) ^ 2 * a ^ 2 := by
            intro k
            rw [mul_sub, Real.div_rpow (Nat.cast_nonneg k) hn_pos.le,
                mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn_pos (2 * p)).ne',
                div_pow, ha2]
            congr 1
            have hn2 : (n : ℝ) ^ (2 * p) / (n : ℝ) ^ 2 = (n : ℝ) ^ (2 * p - 2) := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
              norm_num
            rw [← hn2]; ring
          rw [hscale Iᶜ.card, hscale I.card] at hmul
          exact hmul
        linarith
    -- Now prove hJ for any J with |J| ≤ m
    intro J hJle
    -- Define σ j ∈ {-1, 0, 1} by cancellation of antipodal pairs
    let posIdx : Fin m → Fin (2 * m) := fun j => ⟨j.1, by omega⟩
    let negIdx : Fin m → Fin (2 * m) := fun j => ⟨m + j.1, by omega⟩
    let σ : Fin m → ℤ := fun j =>
      (if posIdx j ∈ J then (1 : ℤ) else 0) - (if negIdx j ∈ J then (1 : ℤ) else 0)
    have hσ_vals : ∀ j, σ j = -1 ∨ σ j = 0 ∨ σ j = 1 := by
      intro j; dsimp [σ]; split_ifs <;> omega
    have hsum_J : ∑ i ∈ J, v i = ∑ j : Fin m, (σ j : ℝ) • u j := by
      let e2 : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
      have h1 : ∑ i ∈ J, v i = ∑ i : Fin (2 * m), (if i ∈ J then v i else 0) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, ← Equiv.sum_comp e2 (fun i => if i ∈ J then v i else 0), Fin.sum_univ_add,
          ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have he1 : e2 (Fin.castAdd m j) = posIdx j := by ext; rfl
      have he2 : e2 (Fin.natAdd m j) = negIdx j := by ext; rfl
      have hv1 : v (posIdx j) = u j := by dsimp [v, posIdx]; simp [Fin.is_lt]
      have hv2 : v (negIdx j) = -(u j) := by
        have hnot : ¬ ((negIdx j).1 < m) := by dsimp [negIdx]; omega
        change (if h : (negIdx j).1 < m then u ⟨_, h⟩ else -(u ⟨_, _⟩)) = -(u j)
        rw [dif_neg hnot]; congr 2; ext; dsimp [negIdx]; omega
      rw [he1, he2, hv1, hv2]
      dsimp [σ]
      split_ifs <;> simp [sub_smul]
    set Sσ : Finset (Fin m) := Finset.univ.filter (fun j => σ j ≠ 0)
    have hs_le : Sσ.card ≤ J.card := by
      let f : Fin m → Fin (2 * m) := fun j => if posIdx j ∈ J then posIdx j else negIdx j
      have hf_mem : ∀ j ∈ Sσ, f j ∈ J := by
        intro j hj
        have hne : σ j ≠ 0 := (Finset.mem_filter.mp hj).2
        by_cases h1 : posIdx j ∈ J <;> by_cases h2 : negIdx j ∈ J <;>
          simp [f, σ, h1, h2] at hne ⊢
      have hf_inj : Set.InjOn f Sσ := by
        intro j₁ _ j₂ _ heq
        by_cases h1 : posIdx j₁ ∈ J <;> by_cases h2 : posIdx j₂ ∈ J <;>
          simp only [f, h1, h2, ↓reduceIte] at heq
        · have hv := congr_arg Fin.val heq; dsimp [posIdx] at hv; exact Fin.ext hv
        · exfalso; have := congr_arg Fin.val heq; dsimp [posIdx, negIdx] at this; omega
        · exfalso; have := congr_arg Fin.val heq; dsimp [posIdx, negIdx] at this; omega
        · have hv := congr_arg Fin.val heq; dsimp [negIdx] at hv; exact Fin.ext (by omega)
      exact Finset.card_le_card_of_injOn f (fun j hj => hf_mem j hj) hf_inj
    -- Show Φ(Sσ.card) ≤ Φ(J.card) since Sσ.card ≤ J.card ≤ m
    have hphi_mono : (Sσ.card : ℝ) ^ (2 * p) - (Sσ.card : ℝ) ^ 2 * a ^ 2 ≤
        (J.card : ℝ) ^ (2 * p) - (J.card : ℝ) ^ 2 * a ^ 2 := by
      have hpm := phi_mono_on_half hp1 hp2
        (x := (Sσ.card : ℝ) / (n : ℝ)) (y := (J.card : ℝ) / (n : ℝ))
        (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast hs_le) hn_pos.le)
        (by
          dsimp [n]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (J.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hJle
          push_cast; linarith)
      have hmul := mul_le_mul_of_nonneg_left hpm (Real.rpow_nonneg hn_pos.le (2 * p))
      have hscale : ∀ k : ℕ, (n : ℝ) ^ (2 * p) * (((k : ℝ) / (n : ℝ)) ^ (2 * p) -
          ((k : ℝ) / (n : ℝ)) ^ 2) = (k : ℝ) ^ (2 * p) - (k : ℝ) ^ 2 * a ^ 2 := by
        intro k
        rw [mul_sub, Real.div_rpow (Nat.cast_nonneg k) hn_pos.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn_pos (2 * p)).ne',
            div_pow, ha2]
        congr 1
        have hn2 : (n : ℝ) ^ (2 * p) / (n : ℝ) ^ 2 = (n : ℝ) ^ (2 * p - 2) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
          norm_num
        rw [← hn2]; ring
      rw [hscale Sσ.card, hscale J.card] at hmul
      exact hmul
    rw [hsum_J]
    -- Case split on Sσ.card: 0, 1, or ≥ 2
    by_cases hs2 : 2 ≤ Sσ.card
    · have hmain := hred σ hσ_vals hs2
      rw [← ha2] at hmain
      exact hmain.trans hphi_mono
    · interval_cases hsc : Sσ.card
      · -- Sσ.card = 0: all σ j = 0, sum = 0
        have hzero : ∑ j : Fin m, (σ j : ℝ) • u j = 0 := by
          apply Finset.sum_eq_zero; intro j _
          have : σ j = 0 := by
            by_contra hne
            have hmem : j ∈ Sσ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
            have hpos : 0 < Sσ.card := Finset.card_pos.mpr ⟨j, hmem⟩
            omega
          simp [this]
        rw [hzero, norm_zero, zero_pow (by norm_num), mul_zero]
        simp only [Nat.cast_zero, Real.zero_rpow (by linarith : 2 * p ≠ 0),
          zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero] at hphi_mono
        exact hphi_mono
      · -- Sσ.card = 1: single vector ±u j₀, norm = 1
        rcases Finset.card_eq_one.mp hsc with ⟨j₀, hj₀⟩
        have hsum1 : ∑ j : Fin m, (σ j : ℝ) • u j = (σ j₀ : ℝ) • u j₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have hrest : ∑ j ∈ Finset.univ.erase j₀, (σ j : ℝ) • u j = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            have hnot : j ∉ Sσ := by rw [hj₀]; simp [hne]
            have h0 : σ j = 0 := by
              by_contra hc; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
            simp [h0]
          rw [hrest, add_zero]
        have hσ_abs : |(σ j₀ : ℝ)| = 1 := by
          have hmem : j₀ ∈ Sσ := by rw [hj₀]; simp
          have hne : σ j₀ ≠ 0 := (Finset.mem_filter.mp hmem).2
          rcases hσ_vals j₀ with h | h | h
          · simp [h]
          · contradiction
          · simp [h]
        rw [hsum1, norm_smul, Real.norm_eq_abs, hσ_abs, hu j₀, mul_one, one_pow, mul_one]
        simp only [Nat.cast_one, Real.one_rpow, one_pow, one_mul] at hphi_mono
        exact hphi_mono
  · -- Balance equation: ∑ i, e i + n^p • eLast d = 0
    ext r
    simp only [Real.one_rpow, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    have hcoord_sum : (∑ i : Fin (2 * m), e i) r = ∑ i : Fin (2 * m), (e i) r := by
      have : ∀ s : Finset (Fin (2 * m)), (∑ i ∈ s, e i) r = ∑ i ∈ s, (e i) r := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons x t hx ih => simp [ih]
      exact this Finset.univ
    rw [hcoord_sum]
    refine Fin.lastCases ?_ ?_ r
    · -- Last coordinate: -n * a + n^p * 1 = 0
      have hlast : ∀ i : Fin (2 * m), (e i) (Fin.last d) = -a := fun i => by
        simp [e, liftCone, PiLp.toLp_apply]
      simp only [hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        eLast, PiLp.toLp_apply, Fin.snoc_last, mul_one]
      have hna : ((2 * m : ℕ) : ℝ) * a = ((2 * m : ℕ) : ℝ) ^ p := by
        dsimp [a, n]
        have hexp : (p : ℝ) = 1 + (p - 1) := by ring
        conv_rhs => rw [hexp]
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      linarith
    · -- First d coordinates: √(1 - a^2) * (∑ v i) j + 0 = 0
      intro j
      have hj : ∀ i : Fin (2 * m), (e i) j.castSucc = Real.sqrt (1 - a ^ 2) * (v i) j := fun i => by
        simp [e, liftCone]
      have hvj : ∑ i : Fin (2 * m), (v i) j = 0 := by
        have hcoord_v : (∑ i : Fin (2 * m), v i) j = ∑ i : Fin (2 * m), (v i) j := by
          have : ∀ s : Finset (Fin (2 * m)), (∑ i ∈ s, v i) j = ∑ i ∈ s, (v i) j := by
            intro s; induction s using Finset.cons_induction with
            | empty => simp
            | cons x t hx ih => simp [ih]
          exact this Finset.univ
        rw [← hcoord_v, hv_sum]; simp
      simp [hj, ← Finset.mul_sum, hvj, eLast]

/-- **Proposition 4 (Explicit Deterministic Lower Bound `2d - 1`):**
    Lifting the cross-polytope in `ℝ^(d-1)` yields an optimal single-source star flow in `ℝ^d`
    of branching degree `2d - 1` (beating Cherkashin's `d + 1`) whenever
    `(s - 1) * (2*(d - 1))^(2p - 2) ≤ s^(2p - 1) - 1` for all `2 ≤ s ≤ d - 1`. -/
theorem cross_polytope_lower_bound {d : ℕ} {p : ℝ}
    (hd : 2 ≤ d) (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    (hcond : ∀ s : ℕ, 2 ≤ s → s ≤ d - 1 →
      ((s : ℝ) - 1) * ((2 * (d - 1) : ℕ) : ℝ) ^ (2 * p - 2) ≤ (s : ℝ) ^ (2 * p - 1) - 1) :
    ∃ (e : Fin (2 * (d - 1)) → EuclideanSpace ℝ (Fin d))
      (e₀ : EuclideanSpace ℝ (Fin d)),
      BranchingOptimal d (2 * (d - 1)) p e e₀ (fun _ => 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcond ⊢
  have hm : 1 ≤ m := by omega
  let u : Fin m → EuclideanSpace ℝ (Fin m) := fun j =>
    WithLp.toLp 2 (fun r : Fin m => if r = j then (1 : ℝ) else 0)
  have hu : ∀ j : Fin m, ‖u j‖ = 1 := by
    intro j
    have hsq : ‖u j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ r : Fin m, ‖(u j) r‖ ^ 2 = if r = j then (1 : ℝ) else 0 := by
        intro r
        change |(if r = j then (1 : ℝ) else 0)| ^ 2 = _
        split_ifs <;> norm_num
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    nlinarith [norm_nonneg (u j)]
  apply cone_antipodal_optimal hp1 hp2 hm hu
  intro σ hσ s hs2
  set Sσ : Finset (Fin m) := Finset.univ.filter (fun j => σ j ≠ 0)
  have hs2' : 2 ≤ Sσ.card := hs2
  have hnorm_eq : ‖∑ j : Fin m, (σ j : ℝ) • u j‖ ^ 2 = (Sσ.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ r : Fin m, (∑ j : Fin m, (σ j : ℝ) • u j) r = (σ r : ℝ) := by
      intro r
      have hsum_r : ∀ s : Finset (Fin m), (∑ j ∈ s, (σ j : ℝ) • u j) r =
          ∑ j ∈ s, ((σ j : ℝ) • u j) r := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons x t hx ih => simp [ih]
      rw [hsum_r Finset.univ]
      have hterm : ∀ j : Fin m, ((σ j : ℝ) • u j) r = if j = r then (σ r : ℝ) else 0 := by
        intro j
        change (σ j : ℝ) * (if r = j then (1 : ℝ) else 0) = _
        by_cases hj : j = r
        · subst hj; simp
        · have hne : r ≠ j := Ne.symm hj
          simp [hj, hne]
      simp_rw [hterm]
      simp
    simp_rw [hcoord, Real.norm_eq_abs, sq_abs]
    have hsq : ∀ r : Fin m, (σ r : ℝ) ^ 2 = if r ∈ Sσ then (1 : ℝ) else 0 := by
      intro r
      rcases hσ r with h | h | h
      · have hmem : r ∈ Sσ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
        simp [h, hmem]
      · have hnot : r ∉ Sσ := by simp [Sσ, h]
        simp [h, hnot]
      · have hmem : r ∈ Sσ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
        simp [h, hmem]
    simp [hsq]
  rw [hnorm_eq]
  have hs_le_m : Sσ.card ≤ m := by
    calc Sσ.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Fintype.card_fin m
  have hc := hcond Sσ.card hs2' hs_le_m
  have hs_pos : (0 : ℝ) < (Sσ.card : ℝ) := by exact_mod_cast (show 0 < Sσ.card by omega)
  have hmul := mul_le_mul_of_nonneg_left hc hs_pos.le
  have hpow : (Sσ.card : ℝ) * (Sσ.card : ℝ) ^ (2 * p - 1) = (Sσ.card : ℝ) ^ (2 * p) := by
    have hexp : (2 * p : ℝ) = 1 + (2 * p - 1) := by ring
    conv_rhs => rw [hexp]
    rw [Real.rpow_add hs_pos, Real.rpow_one]
  have hmul' : (Sσ.card : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) -
      (Sσ.card : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) ≤ (Sσ.card : ℝ) ^ (2 * p) - (Sσ.card : ℝ) := by
    have hL : (Sσ.card : ℝ) * (((Sσ.card : ℝ) - 1) * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2)) =
        (Sσ.card : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) -
        (Sσ.card : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := by ring
    have hR : (Sσ.card : ℝ) * ((Sσ.card : ℝ) ^ (2 * p - 1) - 1) =
        (Sσ.card : ℝ) ^ (2 * p) - (Sσ.card : ℝ) := by rw [mul_sub, mul_one, hpow]
    linarith
  linarith

/-! ### Part 5: Rademacher Concentration and Superlinear Polynomial Lower Bound -/

/-- Sign map `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Normalized Rademacher unit vector in `ℝ^(d₁)` (`d₁ ≥ 1`). -/
def radVec (d₁ : ℕ) (w : Fin d₁ → Bool) : EuclideanSpace ℝ (Fin d₁) :=
  WithLp.toLp 2 (fun r => radSign (w r) / Real.sqrt (d₁ : ℝ))

lemma norm_radVec {d₁ : ℕ} (hd₁ : 1 ≤ d₁) (w : Fin d₁ → Bool) :
    ‖radVec d₁ w‖ = 1 := by
  have hdpos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (show 0 < d₁ by omega)
  have hsq : ‖radVec d₁ w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ r : Fin d₁, ‖(radVec d₁ w) r‖ ^ 2 = 1 / (d₁ : ℝ) := by
      intro r
      change |radSign (w r) / Real.sqrt (d₁ : ℝ)| ^ 2 = 1 / (d₁ : ℝ)
      rw [sq_abs, div_pow, Real.sq_sqrt hdpos.le]
      cases w r <;> simp [radSign]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hdpos.ne'
  nlinarith [norm_nonneg (radVec d₁ w)]

/-- Elementary factorial bound: `2^r * r! ≤ (2r)!` for all `r : ℕ`. -/
lemma two_pow_mul_fact_le_double_fact (r : ℕ) :
    2 ^ r * r.factorial ≤ (2 * r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    calc 2 ^ (r + 1) * (r + 1).factorial
        = 2 * (r + 1) * (2 ^ r * r.factorial) := by rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ 2 * (r + 1) * (2 * r).factorial := Nat.mul_le_mul_left _ ih
      _ ≤ 2 * (r + 1) * ((2 * r + 1) * (2 * r).factorial) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      _ = (2 * (r + 1)).factorial := by
          rw [h1, Nat.factorial_succ, Nat.factorial_succ]

/-- Central binomial ratio bound: `(2k)! / (4^k * (k!)^2) ≤ 1 / 2` for all `k ≥ 1`. -/
lemma central_binom_ratio_le_half {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * ((k.factorial : ℝ) ^ 2)) ≤ 1 / 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2fac : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hden_pos : (0 : ℝ) < (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := by positivity
    have hstep : ((2 * (k + 1)).factorial : ℝ) / ((4 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) ^ 2)) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
        (((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2)) := by
      rw [h2fac, hfac, pow_succ]
      field_simp [hden_pos.ne', hkpos.ne']
      ring
    rw [hstep]
    have hrat : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hnn : 0 ≤ ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) := by positivity
    nlinarith

/-- Even-power cancellation: `(y + 1)^(2k) + (y - 1)^(2k) = 2 * ∑_{r=0}^k C(2k, 2r) * y^(2(k - r))`. -/
lemma add_one_sub_one_even_pow (y : ℝ) (k : ℕ) :
    (y + 1) ^ (2 * k) + (y - 1) ^ (2 * k) =
      2 * ∑ r ∈ Finset.range (k + 1), ((2 * k).choose (2 * r) : ℝ) * y ^ (2 * (k - r)) := by
  have h1 : (y + 1) ^ (2 * k) = ∑ j ∈ Finset.range (2 * k + 1),
      ((2 * k).choose j : ℝ) * y ^ (2 * k - j) := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl; intro j _
    rw [one_pow, one_mul, mul_comm]
  have h2 : (y - 1) ^ (2 * k) = ∑ j ∈ Finset.range (2 * k + 1),
      ((2 * k).choose j : ℝ) * ((-1 : ℝ) ^ j) * y ^ (2 * k - j) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  -- Split range (2*k + 1) into even and odd indices
  have hterm : ∀ j, ((2 * k).choose j : ℝ) * y ^ (2 * k - j) +
      ((2 * k).choose j : ℝ) * (-1 : ℝ) ^ j * y ^ (2 * k - j) =
      (1 + (-1 : ℝ) ^ j) * ((2 * k).choose j : ℝ) * y ^ (2 * k - j) := fun j => by ring
  simp_rw [hterm]
  rw [Finset.mul_sum]
  rw [← Finset.sum_filter_of_ne (p := fun j => j % 2 = 0)]
  · symm
    refine Finset.sum_nbij' (fun r => 2 * r) (fun j => j / 2) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_range] at hr
      exact ⟨by omega, by omega⟩
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]; omega
    · intro r _; omega
    · intro j hj
      rw [Finset.mem_filter] at hj; omega
    · intro r _
      have heven : (-1 : ℝ) ^ (2 * r) = 1 := by
        rw [pow_mul]; norm_num
      have hsub : 2 * k - 2 * r = 2 * (k - r) := by omega
      rw [heven, hsub]; ring
  · intro j _ hne
    by_contra hmod
    have hodd : j % 2 = 1 := by omega
    have hneg : (-1 : ℝ) ^ j = -1 := by
      have : j = 2 * (j / 2) + 1 := by omega
      rw [this, pow_add, pow_mul]; norm_num
    apply hne
    rw [hneg]; ring

/-- **Rademacher Even-Moment Bound:**
    `∑_{ε : Fin s → Bool} (∑_j radSign (ε j))^(2k) ≤ 2^s * ((2k)! / (2^k * k!)) * s^k`. -/
lemma rademacher_even_moment_bound (s k : ℕ) :
    ∑ ε : Fin s → Bool, (∑ j : Fin s, radSign (ε j)) ^ (2 * k) ≤
      (2 : ℝ) ^ s * (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * (s : ℝ) ^ k := by
  induction s generalizing k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul, Nat.cast_zero]
    cases k with
    | zero => simp
    | succ k =>
      have h0 : (0 : ℝ) ^ (2 * (k + 1)) = 0 := zero_pow (by omega)
      simp [h0]
  | succ s ih =>
    let eSplit : (Bool × (Fin s → Bool)) ≃ (Fin (s + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨b, ε⟩ => by ext <;> simp
        right_inv := fun f => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type_right]
    have hinner : ∀ ε : Fin s → Bool,
        ∑ b : Bool, (∑ j : Fin (s + 1), radSign (eSplit (b, ε) j)) ^ (2 * k) =
        2 * ∑ r ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * r) : ℝ) * (∑ j : Fin s, radSign (ε j)) ^ (2 * (k - r)) := by
      intro ε
      rw [Fintype.sum_bool]
      have hsum_step : ∀ b : Bool,
          ∑ j : Fin (s + 1), radSign (eSplit (b, ε) j) =
          (∑ j : Fin s, radSign (ε j)) + radSign b := by
        intro b
        rw [Fin.sum_univ_succ]
        have h0 : eSplit (b, ε) 0 = b := rfl
        have hsucc : ∀ j : Fin s, eSplit (b, ε) j.succ = ε j := fun _ => rfl
        simp_rw [h0, hsucc]; ring
      rw [hsum_step true, hsum_step false]
      simp only [radSign, ↓reduceIte, Bool.false_eq_true, ← sub_eq_add_neg]
      exact add_one_sub_one_even_pow _ k
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∑ r ∈ Finset.range (k + 1),
        ∑ ε : Fin s → Bool, ((2 * k).choose (2 * r) : ℝ) *
          (∑ j : Fin s, radSign (ε j)) ^ (2 * (k - r)) ≤
        (2 : ℝ) ^ s * (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
          ((s : ℝ) + 1) ^ k := by
      calc ∑ r ∈ Finset.range (k + 1),
            ∑ ε : Fin s → Bool, ((2 * k).choose (2 * r) : ℝ) *
              (∑ j : Fin s, radSign (ε j)) ^ (2 * (k - r))
          = ∑ r ∈ Finset.range (k + 1), ((2 * k).choose (2 * r) : ℝ) *
              ∑ ε : Fin s → Bool, (∑ j : Fin s, radSign (ε j)) ^ (2 * (k - r)) := by
            apply Finset.sum_congr rfl; intro r _; rw [← Finset.mul_sum]
        _ ≤ ∑ r ∈ Finset.range (k + 1), ((2 * k).choose (2 * r) : ℝ) *
              ((2 : ℝ) ^ s * (((2 * (k - r)).factorial : ℝ) /
                ((2 : ℝ) ^ (k - r) * ((k - r).factorial : ℝ))) * (s : ℝ) ^ (k - r)) := by
            apply Finset.sum_le_sum; intro r _
            exact mul_le_mul_of_nonneg_left (ih (k - r)) (Nat.cast_nonneg _)
        _ ≤ ∑ r ∈ Finset.range (k + 1),
              (2 : ℝ) ^ s * (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
                ((k.choose r : ℝ) * (s : ℝ) ^ (k - r)) := by
            apply Finset.sum_le_sum; intro r hr
            rw [Finset.mem_range] at hr
            have hrk : r ≤ k := by omega
            have h2rk : 2 * r ≤ 2 * k := by omega
            have hchoose2 : ((2 * k).choose (2 * r) : ℝ) *
                (((2 * r).factorial : ℝ) * ((2 * (k - r)).factorial : ℝ)) =
                ((2 * k).factorial : ℝ) := by
              have hsub : 2 * k - 2 * r = 2 * (k - r) := by omega
              have hnat : (2 * k).choose (2 * r) * ((2 * r).factorial * (2 * (k - r)).factorial) =
                  (2 * k).factorial := by
                rw [← hsub, ← mul_assoc]
                exact Nat.choose_mul_factorial_mul_factorial h2rk
              exact_mod_cast hnat
            have hchoose1 : (k.choose r : ℝ) * ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) =
                (k.factorial : ℝ) := by
              have hnat : k.choose r * (r.factorial * (k - r).factorial) = k.factorial := by
                rw [← mul_assoc]
                exact Nat.choose_mul_factorial_mul_factorial hrk
              exact_mod_cast hnat
            have hfact_ineq : (2 : ℝ) ^ r * (r.factorial : ℝ) ≤ ((2 * r).factorial : ℝ) := by
              exact_mod_cast two_pow_mul_fact_le_double_fact r
            have h2pow : (2 : ℝ) ^ r * (2 : ℝ) ^ (k - r) = (2 : ℝ) ^ k := by
              rw [← pow_add, show r + (k - r) = k by omega]
            have hrf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
            have hkrf : (0 : ℝ) < ((k - r).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - r)
            have h2rf : (0 : ℝ) < ((2 * r).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * r)
            have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
            have hch2_eq : ((2 * k).choose (2 * r) : ℝ) * ((2 * (k - r)).factorial : ℝ) =
                ((2 * k).factorial : ℝ) / ((2 * r).factorial : ℝ) := by
              rw [eq_div_iff h2rf.ne']; linarith [hchoose2]
            have hch1_eq : (k.choose r : ℝ) / (k.factorial : ℝ) =
                1 / ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
              rw [div_eq_div_iff hkf.ne' (mul_pos hrf hkrf).ne']; linarith [hchoose1]
            have hcore : ((2 * k).choose (2 * r) : ℝ) *
                (((2 * (k - r)).factorial : ℝ) / ((2 : ℝ) ^ (k - r) * ((k - r).factorial : ℝ))) ≤
                (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * (k.choose r : ℝ) := by
              have hlhs : ((2 * k).choose (2 * r) : ℝ) *
                  (((2 * (k - r)).factorial : ℝ) / ((2 : ℝ) ^ (k - r) * ((k - r).factorial : ℝ))) =
                  ((2 * k).factorial : ℝ) / (((2 * r).factorial : ℝ) * ((2 : ℝ) ^ (k - r) * ((k - r).factorial : ℝ))) := by
                rw [mul_div_assoc', hch2_eq, div_div]
              have hrhs : (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * (k.choose r : ℝ) =
                  ((2 * k).factorial : ℝ) / (((2 : ℝ) ^ r * (r.factorial : ℝ)) * ((2 : ℝ) ^ (k - r) * ((k - r).factorial : ℝ))) := by
                rw [div_mul_eq_mul_div, mul_div_assoc, show (k.choose r : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) =
                    (k.choose r : ℝ) / (k.factorial : ℝ) / (2 : ℝ) ^ k by ring,
                    hch1_eq, ← h2pow]
                ring
              rw [hlhs, hrhs]
              apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right hfact_ineq (by positivity)
            have hnn : 0 ≤ (2 : ℝ) ^ s * (s : ℝ) ^ (k - r) := by positivity
            calc ((2 * k).choose (2 * r) : ℝ) *
                  ((2 : ℝ) ^ s * (((2 * (k - r)).factorial : ℝ) /
                    ((2 : ℝ) ^ (k - r) * ((k - r).factorial : ℝ))) * (s : ℝ) ^ (k - r))
                = ((2 * k).choose (2 * r) : ℝ) *
                    (((2 * (k - r)).factorial : ℝ) / ((2 : ℝ) ^ (k - r) * ((k - r).factorial : ℝ))) *
                    ((2 : ℝ) ^ s * (s : ℝ) ^ (k - r)) := by ring
              _ ≤ (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * (k.choose r : ℝ) *
                    ((2 : ℝ) ^ s * (s : ℝ) ^ (k - r)) := mul_le_mul_of_nonneg_right hcore hnn
              _ = (2 : ℝ) ^ s * (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
                    ((k.choose r : ℝ) * (s : ℝ) ^ (k - r)) := by ring
        _ = (2 : ℝ) ^ s * (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
              ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (s : ℝ) ^ (k - r) := by
            rw [← Finset.mul_sum]
        _ = (2 : ℝ) ^ s * (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
              ((s : ℝ) + 1) ^ k := by
            congr 1
            symm
            rw [add_comm, add_pow]
            apply Finset.sum_congr rfl; intro r _
            rw [one_pow, one_mul, mul_comm]
    have h2s : (2 : ℝ) * (2 : ℝ) ^ s = (2 : ℝ) ^ (s + 1) := by rw [pow_succ]; ring
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    calc (2 : ℝ) * ∑ r ∈ Finset.range (k + 1),
          ∑ ε : Fin s → Bool, ((2 * k).choose (2 * r) : ℝ) *
            (∑ j : Fin s, radSign (ε j)) ^ (2 * (k - r))
        ≤ 2 * ((2 : ℝ) ^ s * (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
            ((s : ℝ) + 1) ^ k) := mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = (2 : ℝ) ^ (s + 1) * (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
            ((s : ℝ) + 1) ^ k := by rw [← h2s]; ring

/-- **Single-Coordinate Rademacher MGF Bound:**
    For `s ≥ 1` and `θ ∈ [0, 1)`,
    `∑_{ε : Fin s → Bool} exp((θ / (2s)) * (∑ radSign ε)^2) ≤ 2^s * exp(θ / (2(1 - θ)))`. -/
lemma rademacher_mgf_bound {s : ℕ} (hs : 1 ≤ s) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∑ ε : Fin s → Bool, Real.exp ((θ / (2 * (s : ℝ))) * (∑ j : Fin s, radSign (ε j)) ^ 2) ≤
      (2 : ℝ) ^ s * Real.exp (θ / (2 * (1 - θ))) := by
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  let c : ℝ := θ / (2 * (s : ℝ))
  have hexp_sum : ∀ ε : Fin s → Bool,
      Real.exp (c * (∑ j : Fin s, radSign (ε j)) ^ 2) =
      ∑' k : ℕ, (c ^ k / (k.factorial : ℝ)) * (∑ j : Fin s, radSign (ε j)) ^ (2 * k) := by
    intro ε
    have h1 : Real.exp (c * (∑ j : Fin s, radSign (ε j)) ^ 2) =
        ∑' k : ℕ, (c * (∑ j : Fin s, radSign (ε j)) ^ 2) ^ k / (k.factorial : ℝ) := by
      have hfun := congr_fun (Real.exp_eq_exp_ℝ.trans (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)))
        (c * (∑ j : Fin s, radSign (ε j)) ^ 2)
      exact hfun
    rw [h1]
    congr 1; ext k
    rw [mul_pow, ← pow_mul, mul_comm 2 k]; ring
  change ∑ ε : Fin s → Bool, Real.exp (c * (∑ j : Fin s, radSign (ε j)) ^ 2) ≤ _
  simp_rw [hexp_sum]
  have hsumm : ∀ ε : Fin s → Bool, Summable (fun k : ℕ =>
      (c ^ k / (k.factorial : ℝ)) * (∑ j : Fin s, radSign (ε j)) ^ (2 * k)) := by
    intro ε
    have h1 := Real.summable_pow_div_factorial (c * (∑ j : Fin s, radSign (ε j)) ^ 2)
    refine h1.congr (fun k => ?_)
    rw [mul_pow, ← pow_mul, mul_comm 2 k]; ring
  rw [← Summable.tsum_finsetSum (fun ε _ => hsumm ε)]
  let g : ℕ → ℝ := fun k => (2 : ℝ) ^ s * if k = 0 then 1 else (1 / 2 : ℝ) * θ ^ k
  have hg_summ : Summable g := by
    have hgeom : Summable (fun k : ℕ => (2 : ℝ) ^ s * ((1 / 2 : ℝ) * θ ^ k)) :=
      ((summable_geometric_of_lt_one hθ0 hθ1).mul_left _).mul_left _
    have hpt : Summable (fun k : ℕ => if k = 0 then (2 : ℝ) ^ s * (1 / 2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) (fun k hk => by
        have hk0 : k ≠ 0 := by simpa using hk
        simp [hk0])
    refine (hpt.add hgeom).congr (fun k => ?_)
    by_cases hk : k = 0 <;> simp [g, hk] <;> ring
  have hterm_le : ∀ k : ℕ,
      (∑ ε : Fin s → Bool, (c ^ k / (k.factorial : ℝ)) * (∑ j : Fin s, radSign (ε j)) ^ (2 * k)) ≤
      g k := by
    intro k
    rw [← Finset.mul_sum]
    cases k with
    | zero =>
      simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_zero, Nat.cast_one,
        div_one, g, ↓reduceIte]
      norm_num
    | succ k =>
      have hm := rademacher_even_moment_bound s (k + 1)
      have hfac_nn : 0 ≤ c ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hm hfac_nn
      have hsimp : (c ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          ((2 : ℝ) ^ s * (((2 * (k + 1)).factorial : ℝ) /
            ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ))) * (s : ℝ) ^ (k + 1)) =
          (2 : ℝ) ^ s * (((2 * (k + 1)).factorial : ℝ) /
            ((4 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) ^ 2))) * θ ^ (k + 1) := by
        dsimp [c]
        rw [div_pow, mul_pow, show (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) by
          rw [← mul_pow]; norm_num]
        have hs_pow : (s : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hspos.ne'
        have h2_pow : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hf_ne : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        field_simp [hs_pow, h2_pow, hf_ne]
      rw [hsimp] at h1
      have hhalf := central_binom_ratio_le_half (Nat.succ_pos k)
      calc (c ^ (k + 1) / ((k + 1).factorial : ℝ)) *
            ∑ ε : Fin s → Bool, (∑ j : Fin s, radSign (ε j)) ^ (2 * (k + 1))
          ≤ (2 : ℝ) ^ s * (((2 * (k + 1)).factorial : ℝ) /
              ((4 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) ^ 2))) * θ ^ (k + 1) := h1
        _ ≤ (2 : ℝ) ^ s * (1 / 2 : ℝ) * θ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hhalf (by positivity))
              (by positivity)
        _ = g (k + 1) := by simp [g]; ring
  have hsum_summ : Summable (fun k : ℕ => ∑ ε : Fin s → Bool,
      (c ^ k / (k.factorial : ℝ)) * (∑ j : Fin s, radSign (ε j)) ^ (2 * k)) := by
    induction (Finset.univ : Finset (Fin s → Bool)) using Finset.cons_induction with
    | empty => simpa using summable_zero
    | cons a t ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hsumm a).add ih
  have htsum_le : (∑' k : ℕ, ∑ ε : Fin s → Bool,
      (c ^ k / (k.factorial : ℝ)) * (∑ j : Fin s, radSign (ε j)) ^ (2 * k)) ≤ ∑' k, g k :=
    Summable.tsum_le_tsum hterm_le hsum_summ hg_summ
  have hg_eval : ∑' k, g k = (2 : ℝ) ^ s * (1 + θ / (2 * (1 - θ))) := by
    have hgeom : Summable (fun k : ℕ => (2 : ℝ) ^ s * ((1 / 2 : ℝ) * θ ^ k)) :=
      ((summable_geometric_of_lt_one hθ0 hθ1).mul_left _).mul_left _
    have hpt : Summable (fun k : ℕ => if k = 0 then (2 : ℝ) ^ s * (1 / 2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) (fun k hk => by
        have hk0 : k ≠ 0 := by simpa using hk
        simp [hk0])
    have hg_eq : g = (fun k : ℕ => (if k = 0 then (2 : ℝ) ^ s * (1 / 2 : ℝ) else 0) +
        (2 : ℝ) ^ s * ((1 / 2 : ℝ) * θ ^ k)) := by
      ext k; by_cases hk : k = 0 <;> simp [g, hk] <;> ring
    rw [hg_eq, hpt.tsum_add hgeom, tsum_ite_eq,
      show (fun k : ℕ => (2 : ℝ) ^ s * ((1 / 2 : ℝ) * θ ^ k)) =
        fun k : ℕ => ((2 : ℝ) ^ s * (1 / 2 : ℝ)) * θ ^ k by ext k; ring,
      tsum_mul_left, tsum_geometric_of_lt_one hθ0 hθ1]
    have h1θ : (1 : ℝ) - θ ≠ 0 := by linarith
    field_simp [h1θ]; ring
  have hexp_le : 1 + θ / (2 * (1 - θ)) ≤ Real.exp (θ / (2 * (1 - θ))) := by
    linarith [Real.add_one_le_exp (θ / (2 * (1 - θ)))]
  calc (∑' k : ℕ, ∑ ε : Fin s → Bool,
        (c ^ k / (k.factorial : ℝ)) * (∑ j : Fin s, radSign (ε j)) ^ (2 * k))
      ≤ ∑' k, g k := htsum_le
    _ = (2 : ℝ) ^ s * (1 + θ / (2 * (1 - θ))) := hg_eval
    _ ≤ (2 : ℝ) ^ s * Real.exp (θ / (2 * (1 - θ))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- **Rademacher Tail Bound (Lemma 5):**
    For fixed `σ : Fin m → ℤ` with entries in `{-1, 0, 1}` and support size `s ≥ 1`, and `R > 1`,
    the number of Rademacher configurations `ω : Fin m → Fin d₁ → Bool` whose signed sum
    has squared norm `> R * s` is at most `2^(m * d₁) * exp(-(d₁ / 2) * (√R - 1)^2)`. -/
lemma rademacher_tail_bound {d₁ m : ℕ} (hd₁ : 1 ≤ d₁)
    (σ : Fin m → ℤ) (hσ : ∀ j, σ j = -1 ∨ σ j = 0 ∨ σ j = 1)
    {R : ℝ} (hR : 1 < R)
    (hs1 : 1 ≤ (Finset.univ.filter (fun j => σ j ≠ 0)).card) :
    let Sσ := Finset.univ.filter (fun j => σ j ≠ 0)
    ((Finset.univ.filter (fun ω : Fin m → Fin d₁ → Bool =>
        R * (Sσ.card : ℝ) < ‖∑ j : Fin m, (σ j : ℝ) • radVec d₁ (ω j)‖ ^ 2)).card : ℝ) ≤
      (2 : ℝ) ^ (m * d₁) * Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt R - 1) ^ 2) := by
  intro Sσ
  set s : ℕ := Sσ.card
  have hs_le_m : s ≤ m := by
    calc s ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Fintype.card_fin m
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hdpos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (show 0 < d₁ by omega)
  have hsqrtR : 1 < Real.sqrt R := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hR
  set θ : ℝ := 1 - (Real.sqrt R)⁻¹
  have hθ0 : 0 < θ := by
    dsimp [θ]; rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr hsqrtR
  have hθ1 : θ < 1 := by
    dsimp [θ]; linarith [inv_pos.mpr (by linarith : (0 : ℝ) < Real.sqrt R)]
  let lam : ℝ := (d₁ : ℝ) * θ / (2 * (s : ℝ))
  have hlam0 : 0 < lam := by positivity
  let Bad := Finset.univ.filter (fun ω : Fin m → Fin d₁ → Bool =>
    R * (s : ℝ) < ‖∑ j : Fin m, (σ j : ℝ) • radVec d₁ (ω j)‖ ^ 2)
  have hmarkov : (Bad.card : ℝ) * Real.exp (lam * (R * (s : ℝ))) ≤
      ∑ ω : Fin m → Fin d₁ → Bool,
        Real.exp (lam * ‖∑ j : Fin m, (σ j : ℝ) • radVec d₁ (ω j)‖ ^ 2) := by
    calc (Bad.card : ℝ) * Real.exp (lam * (R * (s : ℝ)))
        = ∑ _ω ∈ Bad, Real.exp (lam * (R * (s : ℝ))) := by simp [Finset.sum_const]
      _ ≤ ∑ ω ∈ Bad, Real.exp (lam * ‖∑ j : Fin m, (σ j : ℝ) • radVec d₁ (ω j)‖ ^ 2) := by
          apply Finset.sum_le_sum; intro ω hω
          have hgt := (Finset.mem_filter.mp hω).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le hlam0.le)
      _ ≤ ∑ ω : Fin m → Fin d₁ → Bool,
            Real.exp (lam * ‖∑ j : Fin m, (σ j : ℝ) • radVec d₁ (ω j)‖ ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)
  have hnorm_formula : ∀ ω : Fin m → Fin d₁ → Bool,
      lam * ‖∑ j : Fin m, (σ j : ℝ) • radVec d₁ (ω j)‖ ^ 2 =
      ∑ r : Fin d₁, (θ / (2 * (s : ℝ))) *
        (∑ j ∈ Sσ, radSign (if σ j = 1 then ω j r else !(ω j r))) ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hcoord : (∑ j : Fin m, (σ j : ℝ) • radVec d₁ (ω j)) r =
        (∑ j ∈ Sσ, radSign (if σ j = 1 then ω j r else !(ω j r))) / Real.sqrt (d₁ : ℝ) := by
      have hsum_r : ∀ t : Finset (Fin m), (∑ j ∈ t, (σ j : ℝ) • radVec d₁ (ω j)) r =
          ∑ j ∈ t, ((σ j : ℝ) • radVec d₁ (ω j)) r := by
        intro t; induction t using Finset.cons_induction with
        | empty => simp
        | cons x t hx ih => simp [ih]
      rw [hsum_r Finset.univ, Finset.sum_div]
      rw [← Finset.sum_filter_of_ne (p := fun j => σ j ≠ 0)]
      · apply Finset.sum_congr rfl; intro j hj
        have hne : σ j ≠ 0 := (Finset.mem_filter.mp hj).2
        simp only [PiLp.smul_apply, smul_eq_mul, radVec, PiLp.toLp_apply]
        rcases hσ j with h | h | h
        · have h1 : σ j ≠ 1 := by omega
          rw [if_neg h1, h]; cases ω j r <;> simp [radSign] <;> ring
        · contradiction
        · rw [if_pos h, h]; simp [radSign]
      · intro j _ hne; by_contra h0; simp [h0] at hne
    rw [hcoord, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hdpos.le]
    dsimp [lam]
    field_simp [hdpos.ne', hspos.ne']
  let flip : (Fin m → Fin d₁ → Bool) ≃ (Fin m → Fin d₁ → Bool) :=
    { toFun := fun ω j r => if σ j = 1 then ω j r else !(ω j r)
      invFun := fun ω j r => if σ j = 1 then ω j r else !(ω j r)
      left_inv := fun ω => by ext j r; dsimp only; split_ifs <;> simp
      right_inv := fun ω => by ext j r; dsimp only; split_ifs <;> simp }
  let eS : Fin s ≃ {j : Fin m // j ∈ Sσ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sσ)).symm
  let ePart : (Fin m → Fin d₁ → Bool) ≃
      ((Fin d₁ → Fin s → Bool) × ({j : Fin m // j ∉ Sσ} → Fin d₁ → Bool)) :=
    { toFun := fun ω => (fun r k => ω (eS k).1 r, fun j r => ω j.1 r)
      invFun := fun p j r =>
        if hj : j ∈ Sσ then p.1 r (eS.symm ⟨j, hj⟩) else p.2 ⟨j, hj⟩ r
      left_inv := fun ω => by ext j r; dsimp only; split_ifs with hj <;> simp
      right_inv := fun ⟨f, g⟩ => by
        ext r k
        · dsimp only; simp [(eS k).2]
        · dsimp only; simp [r.2] }
  have hmgf_eq : ∑ ω : Fin m → Fin d₁ → Bool,
      Real.exp (lam * ‖∑ j : Fin m, (σ j : ℝ) • radVec d₁ (ω j)‖ ^ 2) =
      (2 : ℝ) ^ ((m - s) * d₁) *
      (∑ ε : Fin s → Bool, Real.exp ((θ / (2 * (s : ℝ))) * (∑ j : Fin s, radSign (ε j)) ^ 2)) ^ d₁ := by
    simp_rw [hnorm_formula]
    have hflip := Equiv.sum_comp flip (fun ω : Fin m → Fin d₁ → Bool =>
      Real.exp (∑ r : Fin d₁, (θ / (2 * (s : ℝ))) * (∑ j ∈ Sσ, radSign (ω j r)) ^ 2))
    have hflip' : (∑ ω : Fin m → Fin d₁ → Bool,
        Real.exp (∑ r : Fin d₁, (θ / (2 * (s : ℝ))) *
          (∑ j ∈ Sσ, radSign (if σ j = 1 then ω j r else !(ω j r))) ^ 2)) =
        ∑ ω : Fin m → Fin d₁ → Bool,
          Real.exp (∑ r : Fin d₁, (θ / (2 * (s : ℝ))) * (∑ j ∈ Sσ, radSign (ω j r)) ^ 2) := hflip
    rw [hflip', ← Equiv.sum_comp ePart.symm, Fintype.sum_prod_type]
    have hcoord_eq : ∀ (f : Fin d₁ → Fin s → Bool) (g : {j : Fin m // j ∉ Sσ} → Fin d₁ → Bool)
        (r : Fin d₁),
        (∑ j ∈ Sσ, radSign (ePart.symm (f, g) j r)) = ∑ k : Fin s, radSign (f r k) := by
      intro f g r
      rw [← Finset.sum_coe_sort Sσ (fun j => radSign (ePart.symm (f, g) j r))]
      rw [← Equiv.sum_comp eS]
      apply Finset.sum_congr rfl; intro k _
      simp [ePart, (eS k).2]
    simp_rw [hcoord_eq]
    have hcard_compl : Fintype.card ({j : Fin m // j ∉ Sσ} → Fin d₁ → Bool) = 2 ^ ((m - s) * d₁) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hc : Fintype.card {j : Fin m // j ∉ Sσ} = m - s := by
        have h1 : Fintype.card {j : Fin m // j ∉ Sσ} = Sσᶜ.card := by
          rw [← Fintype.card_coe]; apply Fintype.card_congr
          exact Equiv.subtypeEquivRight (fun j => by simp)
        rw [h1]
        have h2 := Finset.card_add_card_compl Sσ
        simp only [Fintype.card_fin] at h2
        omega
      rw [hc, ← pow_mul, mul_comm]
    simp only [Finset.sum_const, Finset.card_univ, hcard_compl, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    push_cast
    congr 1
    simp_rw [Real.exp_sum]
    have hprod := Fintype.prod_sum (fun (_ : Fin d₁) (ε : Fin s → Bool) =>
      Real.exp ((θ / (2 * (s : ℝ))) * (∑ k : Fin s, radSign (ε k)) ^ 2))
    rw [← hprod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmgf_le : ∑ ω : Fin m → Fin d₁ → Bool,
      Real.exp (lam * ‖∑ j : Fin m, (σ j : ℝ) • radVec d₁ (ω j)‖ ^ 2) ≤
      (2 : ℝ) ^ (m * d₁) * Real.exp ((d₁ : ℝ) * (θ / (2 * (1 - θ)))) := by
    rw [hmgf_eq]
    have h1 := rademacher_mgf_bound hs1 hθ0.le hθ1
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) h1 d₁
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul] at hpow
    have h2 : (2 : ℝ) ^ ((m - s) * d₁) * ((2 : ℝ) ^ (s * d₁) * Real.exp ((d₁ : ℝ) * (θ / (2 * (1 - θ))))) =
        (2 : ℝ) ^ (m * d₁) * Real.exp ((d₁ : ℝ) * (θ / (2 * (1 - θ)))) := by
      rw [← mul_assoc, ← pow_add, show (m - s) * d₁ + s * d₁ = m * d₁ by
        rw [← add_mul, Nat.sub_add_cancel hs_le_m]]
    calc (2 : ℝ) ^ ((m - s) * d₁) *
          (∑ ε : Fin s → Bool, Real.exp ((θ / (2 * (s : ℝ))) * (∑ j : Fin s, radSign (ε j)) ^ 2)) ^ d₁
        ≤ (2 : ℝ) ^ ((m - s) * d₁) * ((2 : ℝ) ^ (s * d₁) * Real.exp ((d₁ : ℝ) * (θ / (2 * (1 - θ))))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 : ℝ) ^ (m * d₁) * Real.exp ((d₁ : ℝ) * (θ / (2 * (1 - θ)))) := h2
  have hcomb : (Bad.card : ℝ) * Real.exp (lam * (R * (s : ℝ))) ≤
      (2 : ℝ) ^ (m * d₁) * Real.exp ((d₁ : ℝ) * (θ / (2 * (1 - θ)))) :=
    hmarkov.trans hmgf_le
  have hexp_alg : (d₁ : ℝ) * (θ / (2 * (1 - θ))) - lam * (R * (s : ℝ)) =
      -((d₁ : ℝ) / 2) * (Real.sqrt R - 1) ^ 2 := by
    dsimp [lam, θ]
    have hsr : 0 < Real.sqrt R := by linarith
    have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt (by linarith)
    field_simp [hspos.ne', hsr.ne']
    nlinarith [hsqR]
  rw [← le_div_iff₀ (Real.exp_pos _)] at hcomb
  calc (Bad.card : ℝ)
      ≤ (2 : ℝ) ^ (m * d₁) * Real.exp ((d₁ : ℝ) * (θ / (2 * (1 - θ)))) /
          Real.exp (lam * (R * (s : ℝ))) := hcomb
    _ = (2 : ℝ) ^ (m * d₁) *
          Real.exp ((d₁ : ℝ) * (θ / (2 * (1 - θ))) - lam * (R * (s : ℝ))) := by
        rw [mul_div_assoc, Real.exp_sub]
    _ = (2 : ℝ) ^ (m * d₁) * Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt R - 1) ^ 2) := by
        rw [hexp_alg]

/-! ### Section 3.4: Union Bound and Proof of Theorem 3 -/

/-- Elementary binomial upper bound: `C(m, s) ≤ (e * m / s)^s` for `s ≥ 1`. -/
lemma choose_le_exp_mul_div_pow (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ((m.choose s : ℕ) : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s := by
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have h1 : (s.factorial : ℝ) * (m.choose s : ℝ) ≤ (m : ℝ) ^ s := by
    have hnat : s.factorial * m.choose s ≤ m ^ s := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m s
    exact_mod_cast hnat
  have h2 : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ (Real.exp 1) ^ s := by
    have hexp := Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg s) s
    rw [show (Real.exp 1) ^ s = Real.exp (s : ℝ) by rw [← Real.exp_nat_mul, mul_one]]
    exact hexp
  have h3 : (m.choose s : ℝ) ≤ (m : ℝ) ^ s / (s.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]; linarith
  calc (m.choose s : ℝ)
      ≤ (m : ℝ) ^ s / (s.factorial : ℝ) := h3
    _ = ((m : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) ^ s / (s.factorial : ℝ)) := by
        rw [div_pow]
        have hs_pow : (s : ℝ) ^ s ≠ 0 := pow_ne_zero s hspos.ne'
        field_simp [hs_pow, hfac_pos.ne']
    _ ≤ ((m : ℝ) / (s : ℝ)) ^ s * (Real.exp 1) ^ s :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s := by
        rw [← mul_pow]; congr 1; ring

/-- Sign encoding `Fin 3 → ℤ` mapping `0 ↦ -1, 1 ↦ 0, 2 ↦ 1`. -/
def signOf (k : Fin 3) : ℤ := (k : ℤ) - 1

lemma signOf_vals (k : Fin 3) : signOf k = -1 ∨ signOf k = 0 ∨ signOf k = 1 := by
  fin_cases k <;> simp [signOf]

lemma signOf_ne_zero_iff (k : Fin 3) : signOf k ≠ 0 ↔ k ≠ 1 := by
  fin_cases k <;> simp [signOf]

/-- Counting bound: the number of ternary vectors `τ : Fin m → Fin 3` with exactly `s`
    non-zero entries (`τ j ≠ 1`) is at most `2^s * C(m, s)`. -/
lemma card_signVec_support_le (m s : ℕ) :
    ((Finset.univ.filter (fun τ : Fin m → Fin 3 =>
      (Finset.univ.filter (fun j => τ j ≠ 1)).card = s)).card : ℝ) ≤
      (2 : ℝ) ^ s * ((m.choose s : ℕ) : ℝ) := by
  let T : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun τ => (Finset.univ.filter (fun j => τ j ≠ 1)).card = s)
  let TS : Finset (Fin m) → Finset (Fin m → Fin 3) := fun S =>
    Finset.univ.filter (fun τ => Finset.univ.filter (fun j => τ j ≠ 1) = S)
  have hsub : T ⊆ ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion TS := by
    intro τ hτ
    have hcard : (Finset.univ.filter (fun j => τ j ≠ 1)).card = s :=
      (Finset.mem_filter.mp hτ).2
    refine Finset.mem_biUnion.mpr ⟨Finset.univ.filter (fun j => τ j ≠ 1), ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hTS_card : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s, (TS S).card ≤ 2 ^ s := by
    intro S hS
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
    let f : {τ // τ ∈ TS S} → (S → Bool) := fun τ j => decide (τ.1 j.1 = 2)
    have hf_inj : Function.Injective f := by
      intro τ₁ τ₂ heq
      apply Subtype.ext; ext j
      have h1 : Finset.univ.filter (fun j => τ₁.1 j ≠ 1) = S := (Finset.mem_filter.mp τ₁.2).2
      have h2 : Finset.univ.filter (fun j => τ₂.1 j ≠ 1) = S := (Finset.mem_filter.mp τ₂.2).2
      by_cases hj : j ∈ S
      · have hne1 : τ₁.1 j ≠ 1 := by
          have : j ∈ Finset.univ.filter (fun j => τ₁.1 j ≠ 1) := h1.symm ▸ hj
          exact (Finset.mem_filter.mp this).2
        have hne2 : τ₂.1 j ≠ 1 := by
          have : j ∈ Finset.univ.filter (fun j => τ₂.1 j ≠ 1) := h2.symm ▸ hj
          exact (Finset.mem_filter.mp this).2
        have hb : decide (τ₁.1 j = 2) = decide (τ₂.1 j = 2) := congr_fun heq ⟨j, hj⟩
        have hfin3 : ∀ x : Fin 3, x ≠ 1 → x = 0 ∨ x = 2 := by decide
        have hv1 : τ₁.1 j = 0 ∨ τ₁.1 j = 2 := hfin3 _ hne1
        have hv2 : τ₂.1 j = 0 ∨ τ₂.1 j = 2 := hfin3 _ hne2
        rcases hv1 with h1' | h1' <;> rcases hv2 with h2' | h2' <;> simp_all
      · have he1 : τ₁.1 j = 1 := by
          by_contra hne
          have : j ∈ Finset.univ.filter (fun j => τ₁.1 j ≠ 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          exact hj (h1 ▸ this)
        have he2 : τ₂.1 j = 1 := by
          by_contra hne
          have : j ∈ Finset.univ.filter (fun j => τ₂.1 j ≠ 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          exact hj (h2 ▸ this)
        rw [he1, he2]
    have hcard_le := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hScard] at hcard_le
    exact hcard_le
  have hnat : T.card ≤ 2 ^ s * m.choose s := by
    calc T.card
        ≤ (((Finset.univ : Finset (Fin m)).powersetCard s).biUnion TS).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s, (TS S).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard s, 2 ^ s :=
          Finset.sum_le_sum hTS_card
      _ = ((Finset.univ : Finset (Fin m)).powersetCard s).card * 2 ^ s := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = m.choose s * 2 ^ s := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ s * m.choose s := mul_comm _ _
  exact_mod_cast hnat

/-- Elementary entropy-power bound: for `p ∈ (1/2, 1)` and `0 < s ≤ m`,
    `s * log (2 * e * m / s) ≤ (1 / (1 - p)) * m^(2 - 2p) * s^(2p - 1)`. -/
lemma entropy_rpow_bound {p s m : ℝ} (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    (hs : 0 < s) (hm : 0 < m) :
    s * Real.log (2 * Real.exp 1 * m / s) ≤
      (1 / (1 - p)) * m ^ (2 - 2 * p) * s ^ (2 * p - 1) := by
  set α : ℝ := 2 - 2 * p
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he_ge1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set t : ℝ := 2 * Real.exp 1 * m / s
  have ht0 : 0 < t := by positivity
  have hlog : Real.log (t ^ α / Real.exp 1) ≤ t ^ α / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (Real.rpow_pos_of_pos ht0 α).ne' he_pos.ne',
      Real.log_rpow ht0, Real.log_exp] at hlog
  have hαlog : α * Real.log t ≤ t ^ α / Real.exp 1 := by linarith
  have htα_mul : t ^ α * s ^ α = (2 : ℝ) ^ α * (Real.exp 1) ^ α * m ^ α := by
    rw [← Real.mul_rpow ht0.le hs.le]
    have : t * s = (2 * Real.exp 1) * m := by dsimp [t]; field_simp [hs.ne']
    rw [this, Real.mul_rpow (by positivity) hm.le, Real.mul_rpow (by norm_num) he_pos.le]
  have h2α : (2 : ℝ) ^ α ≤ 2 := by
    calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
      _ = 2 := Real.rpow_one 2
  have heα : (Real.exp 1) ^ α ≤ Real.exp 1 := by
    calc (Real.exp 1) ^ α ≤ (Real.exp 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le he_ge1 hα1.le
      _ = Real.exp 1 := Real.rpow_one _
  have hcoeff : (2 : ℝ) ^ α * (Real.exp 1) ^ α / Real.exp 1 ≤ 2 := by
    rw [div_le_iff₀ he_pos]
    exact mul_le_mul h2α heα (Real.rpow_nonneg he_pos.le α) (by norm_num)
  have hstep1 : α * (s ^ α * Real.log t) ≤ 2 * m ^ α := by
    have hmul := mul_le_mul_of_nonneg_right hαlog (Real.rpow_nonneg hs.le α)
    calc α * (s ^ α * Real.log t)
        = α * Real.log t * s ^ α := by ring
      _ ≤ (t ^ α / Real.exp 1) * s ^ α := hmul
      _ = (t ^ α * s ^ α) / Real.exp 1 := by ring
      _ = ((2 : ℝ) ^ α * (Real.exp 1) ^ α / Real.exp 1) * m ^ α := by rw [htα_mul]; ring
      _ ≤ 2 * m ^ α := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hm.le α)
  have hstep2 : s ^ α * Real.log t ≤ (1 / (1 - p)) * m ^ α := by
    have hdiv : s ^ α * Real.log t ≤ (2 / α) * m ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα0]; linarith
    have h2α_eq : (2 : ℝ) / α = 1 / (1 - p) := by
      dsimp [α]; have : (1 : ℝ) - p ≠ 0 := by linarith
      field_simp [this]
    rwa [h2α_eq] at hdiv
  have hmul_s := mul_le_mul_of_nonneg_right hstep2 (Real.rpow_nonneg hs.le (2 * p - 1))
  have hs_split : s ^ α * s ^ (2 * p - 1) = s := by
    rw [← Real.rpow_add hs, show α + (2 * p - 1) = 1 by dsimp [α]; ring, Real.rpow_one]
  change s * Real.log t ≤ (1 / (1 - p)) * m ^ α * s ^ (2 * p - 1)
  have hrew : s * Real.log t = (s ^ α * Real.log t) * s ^ (2 * p - 1) := by
    calc s * Real.log t = (s ^ α * s ^ (2 * p - 1)) * Real.log t := by rw [hs_split]
      _ = (s ^ α * Real.log t) * s ^ (2 * p - 1) := by ring
  rw [hrew]
  exact hmul_s

/-- Geometric tail bound: `∑_{s=2}^{m} (1/4)^s < 1/2`. -/
lemma sum_inv_four_pow_lt_half (m : ℕ) :
    ∑ s ∈ Finset.Icc 2 m, ((1 : ℝ) / 4) ^ s < 1 / 2 := by
  have hexact : ∀ n : ℕ, 1 ≤ n →
      ∑ s ∈ Finset.Icc 2 n, ((1 : ℝ) / 4) ^ s = 1 / 12 - (1 / 3) * ((1 : ℝ) / 4) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · simp; norm_num
      · have hk1 : 1 ≤ k := hk
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
        rw [hIcc, Finset.sum_insert hnot, ih hk1, pow_succ]
        ring
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
  · simp
  · rw [hexact m hm1]
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) * ((1 : ℝ) / 4) ^ m := by positivity
    linarith

/-- Per-level Regime 1 bound used in Theorem 3. -/
lemma rademacher_regime1_term_le {p γ : ℝ} (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    {d₁ m s : ℕ} (hs1 : 1 ≤ s) (hs_le : s ≤ m) (hd₁_pos : (0 : ℝ) < (d₁ : ℝ))
    (hγ_pos : 0 < γ)
    (hR_ge4 : 4 ≤ γ * (s : ℝ) ^ (2 * p - 1))
    (hm_pow_le : (m : ℝ) ^ (2 - 2 * p) ≤ (1 - p) * γ / 16 * (d₁ : ℝ)) :
    (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
      Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (γ * (s : ℝ) ^ (2 * p - 1)) - 1) ^ 2) ≤
      ((1 : ℝ) / 4) ^ s := by
  have h1mp : 0 < 1 - p := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge2 : 2 ≤ Real.sqrt (γ * (s : ℝ) ^ (2 * p - 1)) :=
    calc (2 : ℝ) = Real.sqrt 4 := hsqrt4
      _ ≤ Real.sqrt (γ * (s : ℝ) ^ (2 * p - 1)) := Real.sqrt_le_sqrt hR_ge4
  have hsq_ge : (1 / 4 : ℝ) * (γ * (s : ℝ) ^ (2 * p - 1)) ≤
      (Real.sqrt (γ * (s : ℝ) ^ (2 * p - 1)) - 1) ^ 2 := by
    have h1 : (1 / 2 : ℝ) * Real.sqrt (γ * (s : ℝ) ^ (2 * p - 1)) ≤
        Real.sqrt (γ * (s : ℝ) ^ (2 * p - 1)) - 1 := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    linarith
  have hent : (s : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ≤
      (d₁ : ℝ) / 16 * γ * (s : ℝ) ^ (2 * p - 1) := by
    calc (s : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (s : ℝ))
        ≤ (1 / (1 - p)) * (m : ℝ) ^ (2 - 2 * p) * (s : ℝ) ^ (2 * p - 1) :=
          entropy_rpow_bound hp1 hp2 hs_pos hm_pos
      _ ≤ (1 / (1 - p)) * ((1 - p) * γ / 16 * (d₁ : ℝ)) * (s : ℝ) ^ (2 * p - 1) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hm_pow_le (by positivity)
          · exact Real.rpow_nonneg hs_pos.le _
      _ = (d₁ : ℝ) / 16 * γ * (s : ℝ) ^ (2 * p - 1) := by
          field_simp [h1mp.ne']
  have h4_le_2em : (4 : ℝ) ≤ 2 * Real.exp 1 * (m : ℝ) / (s : ℝ) := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsm : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_le
    rw [le_div_iff₀ hs_pos]
    nlinarith
  have hlog4 : (s : ℝ) * Real.log 4 ≤
      (s : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h4_le_2em) hs_pos.le
  have hpow_exp : (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s =
      Real.exp ((s : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / (s : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hinv4_exp : ((1 : ℝ) / 4) ^ s = Real.exp (-((s : ℝ) * Real.log 4)) := by
    rw [show -((s : ℝ) * Real.log 4) = (s : ℝ) * Real.log (1 / 4) by
      rw [one_div, Real.log_inv]; ring]
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hpow_exp, hinv4_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [hsq_ge, hent, hlog4, hd₁_pos]

/-- **Theorem 3 (Matching Superlinear Lower Bound):**
    For every fixed `p ∈ (1/2, 1)`, letting `γ_p = 1 - 2^(2p - 2) > 0` and
    `c_p = ((1 - p) * γ_p / 16) ^ (1 / (2 * (1 - p))) > 0`, there exists `d₀ : ℕ`
    such that for every `d ≥ d₀`, with `m = ⌊c_p * (d - 1)^(1 / (2 * (1 - p)))⌋₊`,
    there exists an optimal equal-mass single-source star flow in `ℝ^d` of outgoing
    degree `2 * m` (total branching degree `2 * m + 1 = Ω_p(d^(1 / (2 * (1 - p))))`). -/
theorem rademacher_lower_bound {p : ℝ} (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1) :
    let γ : ℝ := 1 - (2 : ℝ) ^ (2 * p - 2)
    let c : ℝ := ((1 - p) * γ / 16) ^ ((1 : ℝ) / (2 * (1 - p)))
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      let m : ℕ := ⌊c * ((d - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (1 - p)))⌋₊
      1 ≤ m ∧
      ∃ (e : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
        (e₀ : EuclideanSpace ℝ (Fin d)),
        BranchingOptimal d (2 * m) p e e₀ (fun _ => 1) := by
  intro γ c
  have h1mp : 0 < 1 - p := by linarith
  have h2pm1 : 0 < 2 * p - 1 := by linarith
  have h2pm2 : 2 * p - 2 < 0 := by linarith
  have hexp_gt1 : 1 < (1 : ℝ) / (2 * (1 - p)) := by
    rw [one_lt_div (by linarith)]; linarith
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have hlt : (2 : ℝ) ^ (2 * p - 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h2pm2
    linarith
  have hc_pos : 0 < c := by
    dsimp [c]; exact Real.rpow_pos_of_pos (by positivity) _
  have hc_pow : c ^ (2 - 2 * p) = (1 - p) * γ / 16 := by
    dsimp [c]
    rw [← Real.rpow_mul (by positivity)]
    have hexp_eq : (1 : ℝ) / (2 * (1 - p)) * (2 - 2 * p) = 1 := by
      have : (1 : ℝ) - p ≠ 0 := h1mp.ne'
      field_simp [this]
    rw [hexp_eq, Real.rpow_one]
  set s₀ : ℕ := max 2 ⌈(4 / γ) ^ ((1 : ℝ) / (2 * p - 1))⌉₊
  have hs₀_ge2 : 2 ≤ s₀ := le_max_left _ _
  have hs₀_rpow : 4 ≤ γ * (s₀ : ℝ) ^ (2 * p - 1) := by
    have hceil : (4 / γ) ^ ((1 : ℝ) / (2 * p - 1)) ≤ (s₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have hpow := Real.rpow_le_rpow (by positivity) hceil h2pm1.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2pm1.ne', Real.rpow_one] at hpow
    rw [div_le_iff₀ hγ_pos] at hpow
    linarith
  set δ : ℝ := ((2 : ℝ) ^ (2 * p - 1) - 1) / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * p - 1) :=
      Real.one_lt_rpow (by norm_num) h2pm1
    linarith
  set η : ℝ := (Real.sqrt (1 + δ) - 1) ^ 2
  have hη_pos : 0 < η := by
    dsimp [η]
    have hsq : 1 < Real.sqrt (1 + δ) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + δ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact sq_pos_of_pos (by linarith)
  set K : ℕ := ⌈(1 : ℝ) / (2 * (1 - p))⌉₊
  have hK_ge : (1 : ℝ) / (2 * (1 - p)) ≤ (K : ℝ) := Nat.le_ceil _
  set N : ℕ := K * s₀ + 1
  -- Explicit threshold d₀ ensuring all asymptotic inequalities hold
  let dA : ℕ := 2 + ⌈((s₀ : ℝ) + 1) / c⌉₊
  let dB : ℕ := 2 + ⌈(16 * ((s₀ - 1 : ℕ) : ℝ)) / ((1 - p) * γ * δ)⌉₊
  let dC : ℕ := 2 + ⌈(2 * (s₀ : ℝ) * (Real.exp 1 * c) ^ s₀ * (N.factorial : ℝ)) /
      ((η / 2) ^ N)⌉₊
  refine ⟨max dA (max dB dC), fun d hd => ?_⟩
  have hdA : dA ≤ d := (le_max_left _ _).trans hd
  have hdB : dB ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hdC : dC ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have hd2 : 2 ≤ d := le_trans (by omega : 2 ≤ dA) hdA
  obtain ⟨d₁, rfl⟩ : ∃ d₁, d = d₁ + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set m : ℕ := ⌊c * (d₁ : ℝ) ^ ((1 : ℝ) / (2 * (1 - p)))⌋₊
  have hd₁ : 1 ≤ d₁ := by omega
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (show 0 < d₁ by omega)
  have hd₁_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have hpow_ge_d₁ : (d₁ : ℝ) ≤ (d₁ : ℝ) ^ ((1 : ℝ) / (2 * (1 - p))) := by
    calc (d₁ : ℝ) = (d₁ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d₁ : ℝ) ^ ((1 : ℝ) / (2 * (1 - p))) :=
          Real.rpow_le_rpow_of_exponent_le hd₁_ge1 hexp_gt1.le
  -- Bound (i): s₀ ≤ m (so 2 ≤ m and 1 ≤ m)
  have hm_ge_s₀ : s₀ ≤ m := by
    have hd₁_ge : ((s₀ : ℝ) + 1) / c ≤ (d₁ : ℝ) := by
      have h1 : ⌈((s₀ : ℝ) + 1) / c⌉₊ ≤ d₁ := by dsimp [dA] at hdA; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hcd : (s₀ : ℝ) + 1 ≤ c * (d₁ : ℝ) := by rwa [div_le_iff₀ hc_pos, mul_comm] at hd₁_ge
    have hval : (s₀ : ℝ) ≤ c * (d₁ : ℝ) ^ ((1 : ℝ) / (2 * (1 - p))) := by
      have := mul_le_mul_of_nonneg_left hpow_ge_d₁ hc_pos.le
      linarith
    exact Nat.le_floor hval
  have hm_ge2 : 2 ≤ m := hs₀_ge2.trans hm_ge_s₀
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  -- Upper and lower real bounds on m
  have hm_le_real : (m : ℝ) ≤ c * (d₁ : ℝ) ^ ((1 : ℝ) / (2 * (1 - p))) :=
    Nat.floor_le (by positivity)
  have h2m_ge_real : c * (d₁ : ℝ) ^ ((1 : ℝ) / (2 * (1 - p))) ≤ ((2 * m : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c * (d₁ : ℝ) ^ ((1 : ℝ) / (2 * (1 - p))))
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    push_cast; linarith
  -- Bound on m^(2 - 2p)
  have hm_pow_le : (m : ℝ) ^ (2 - 2 * p) ≤ (1 - p) * γ / 16 * (d₁ : ℝ) := by
    have h1 := Real.rpow_le_rpow hm_pos.le hm_le_real (by linarith : (0 : ℝ) ≤ 2 - 2 * p)
    rw [Real.mul_rpow hc_pos.le (by positivity), hc_pow, ← Real.rpow_mul hd₁_pos.le,
        show (1 : ℝ) / (2 * (1 - p)) * (2 - 2 * p) = 1 by
          have : (1 : ℝ) - p ≠ 0 := h1mp.ne'; field_simp [this],
        Real.rpow_one] at h1
    exact h1
  -- Bound (ii): (s₀ - 1) * (2m)^(2p - 2) ≤ δ
  have hlow_tail : ((s₀ - 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) ≤ δ := by
    have h2m_rpow : ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) ≤ 16 / ((1 - p) * γ * (d₁ : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) h2m_ge_real h2pm2.le
      have hrhs : (c * (d₁ : ℝ) ^ ((1 : ℝ) / (2 * (1 - p)))) ^ (2 * p - 2) =
          16 / ((1 - p) * γ * (d₁ : ℝ)) := by
        rw [Real.mul_rpow hc_pos.le (by positivity), ← Real.rpow_mul hd₁_pos.le]
        have hexp1 : (1 : ℝ) / (2 * (1 - p)) * (2 * p - 2) = -1 := by
          have : (1 : ℝ) - p ≠ 0 := h1mp.ne'; field_simp [this]; ring
        have hc_neg : c ^ (2 * p - 2) = 16 / ((1 - p) * γ) := by
          rw [show (2 * p - 2 : ℝ) = -(2 - 2 * p) by ring, Real.rpow_neg hc_pos.le, hc_pow]
          field_simp [h1mp.ne', hγ_pos.ne']
        rw [hexp1, hc_neg, Real.rpow_neg_one]
        field_simp [h1mp.ne', hγ_pos.ne', hd₁_pos.ne']
      rwa [hrhs] at h1
    have hd₁_geB : (16 * ((s₀ - 1 : ℕ) : ℝ)) / ((1 - p) * γ * δ) ≤ (d₁ : ℝ) := by
      have h1 : ⌈(16 * ((s₀ - 1 : ℕ) : ℝ)) / ((1 - p) * γ * δ)⌉₊ ≤ d₁ := by
        dsimp [dB] at hdB; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    calc ((s₀ - 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2)
        ≤ ((s₀ - 1 : ℕ) : ℝ) * (16 / ((1 - p) * γ * (d₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left h2m_rpow (Nat.cast_nonneg _)
      _ = (16 * ((s₀ - 1 : ℕ) : ℝ)) / ((1 - p) * γ * (d₁ : ℝ)) := by ring
      _ ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at hd₁_geB
          linarith
  -- Bound (iii): Regime 2 union bound < 1/2
  have hreg2_small : (s₀ : ℝ) * (Real.exp 1 * (m : ℝ)) ^ s₀ *
      Real.exp (-((d₁ : ℝ) / 2) * η) < 1 / 2 := by
    have hd₁_K : (d₁ : ℝ) ^ ((1 : ℝ) / (2 * (1 - p))) ≤ (d₁ : ℝ) ^ K := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hd₁_ge1 hK_ge
    have hm_K : (m : ℝ) ≤ c * (d₁ : ℝ) ^ K :=
      hm_le_real.trans (mul_le_mul_of_nonneg_left hd₁_K hc_pos.le)
    have hpow_m : (Real.exp 1 * (m : ℝ)) ^ s₀ ≤ (Real.exp 1 * c) ^ s₀ * (d₁ : ℝ) ^ (K * s₀) := by
      calc (Real.exp 1 * (m : ℝ)) ^ s₀
          ≤ (Real.exp 1 * (c * (d₁ : ℝ) ^ K)) ^ s₀ :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm_K (Real.exp_pos 1).le) _
        _ = (Real.exp 1 * c) ^ s₀ * ((d₁ : ℝ) ^ K) ^ s₀ := by
            rw [← mul_assoc, mul_pow]
        _ = (Real.exp 1 * c) ^ s₀ * (d₁ : ℝ) ^ (K * s₀) := by rw [← pow_mul]
    have hexp_ge : ((η / 2) * (d₁ : ℝ)) ^ N / (N.factorial : ℝ) ≤
        Real.exp (((d₁ : ℝ) / 2) * η) := by
      have h1 := Real.pow_div_factorial_le_exp ((η / 2) * (d₁ : ℝ)) (by positivity) N
      have harg : (η / 2) * (d₁ : ℝ) = ((d₁ : ℝ) / 2) * η := by ring
      rwa [← harg]
    have hexp_neg : Real.exp (-((d₁ : ℝ) / 2) * η) ≤
        (N.factorial : ℝ) / (((η / 2) * (d₁ : ℝ)) ^ N) := by
      rw [show -((d₁ : ℝ) / 2) * η = -(((d₁ : ℝ) / 2) * η) by ring, Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
      have hpos_num : (0 : ℝ) < ((η / 2) * (d₁ : ℝ)) ^ N := by positivity
      have hpos_fac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
      rw [← mul_div_assoc, one_le_div hpos_num]
      rw [div_le_iff₀ hpos_fac] at hexp_ge
      linarith
    have hd₁_gtC : (2 * (s₀ : ℝ) * (Real.exp 1 * c) ^ s₀ * (N.factorial : ℝ)) /
        ((η / 2) ^ N) < (d₁ : ℝ) := by
      have h1 : ⌈(2 * (s₀ : ℝ) * (Real.exp 1 * c) ^ s₀ * (N.factorial : ℝ)) /
          ((η / 2) ^ N)⌉₊ + 1 ≤ d₁ := by dsimp [dC] at hdC; omega
      have h2 : (⌈(2 * (s₀ : ℝ) * (Real.exp 1 * c) ^ s₀ * (N.factorial : ℝ)) /
          ((η / 2) ^ N)⌉₊ : ℝ) + 1 ≤ (d₁ : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil ((2 * (s₀ : ℝ) * (Real.exp 1 * c) ^ s₀ * (N.factorial : ℝ)) /
        ((η / 2) ^ N))]
    calc (s₀ : ℝ) * (Real.exp 1 * (m : ℝ)) ^ s₀ * Real.exp (-((d₁ : ℝ) / 2) * η)
        ≤ (s₀ : ℝ) * ((Real.exp 1 * c) ^ s₀ * (d₁ : ℝ) ^ (K * s₀)) *
            ((N.factorial : ℝ) / (((η / 2) * (d₁ : ℝ)) ^ N)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hpow_m (Nat.cast_nonneg _)
          · exact hexp_neg
          · exact (Real.exp_pos _).le
          · positivity
      _ = ((s₀ : ℝ) * (Real.exp 1 * c) ^ s₀ * (N.factorial : ℝ)) /
            ((η / 2) ^ N * (d₁ : ℝ)) := by
          have hdN : ((η / 2) * (d₁ : ℝ)) ^ N = (η / 2) ^ N * ((d₁ : ℝ) ^ (K * s₀) * (d₁ : ℝ)) := by
            rw [mul_pow, show (d₁ : ℝ) ^ N = (d₁ : ℝ) ^ (K * s₀) * (d₁ : ℝ) by
              dsimp [N]; rw [pow_succ]]
          rw [hdN]
          have hd_pow : (d₁ : ℝ) ^ (K * s₀) ≠ 0 := pow_ne_zero _ hd₁_pos.ne'
          have hη_pow : (η / 2) ^ N ≠ 0 := pow_ne_zero _ (by positivity)
          field_simp [hd_pow, hd₁_pos.ne', hη_pow]
      _ < 1 / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ (by positivity)] at hd₁_gtC
          linarith
  -- Now perform the finite union bound over all ternary vectors τ with support size ≥ 2
  refine ⟨hm1, ?_⟩
  let supp : (Fin m → Fin 3) → Finset (Fin m) := fun τ =>
    Finset.univ.filter (fun j => τ j ≠ 1)
  let Rthr : ℕ → ℝ := fun s =>
    if s < s₀ then 1 + δ else γ * (s : ℝ) ^ (2 * p - 1)
  have hRthr_gt1 : ∀ s : ℕ, 2 ≤ s → 1 < Rthr s := by
    intro s hs2
    dsimp [Rthr]
    split_ifs with hlt
    · linarith
    · have hge : (s₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show s₀ ≤ s by omega)
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg s₀) hge h2pm1.le
      have h4 : 4 ≤ γ * (s : ℝ) ^ (2 * p - 1) :=
        hs₀_rpow.trans (mul_le_mul_of_nonneg_left hpow hγ_pos.le)
      linarith
  let Bad : (Fin m → Fin 3) → Finset (Fin m → Fin d₁ → Bool) := fun τ =>
    Finset.univ.filter (fun ω =>
      Rthr (supp τ).card * ((supp τ).card : ℝ) <
        ‖∑ j : Fin m, (signOf (τ j) : ℝ) • radVec d₁ (ω j)‖ ^ 2)
  let Tge2 : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun τ => 2 ≤ (supp τ).card)
  let BadTotal : Finset (Fin m → Fin d₁ → Bool) := Tge2.biUnion Bad
  -- Bound the cardinality of BadTotal strictly below 2^(m * d₁)
  have hBadTotal_lt : (BadTotal.card : ℝ) < (2 : ℝ) ^ (m * d₁) := by
    let Ts : ℕ → Finset (Fin m → Fin 3) := fun s =>
      Finset.univ.filter (fun τ => (supp τ).card = s)
    have hTge2_eq : Tge2 = (Finset.Icc 2 m).biUnion Ts := by
      ext τ; simp only [Tge2, Ts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro h2
        refine ⟨(supp τ).card, ⟨h2, ?_⟩, rfl⟩
        calc (supp τ).card ≤ (Finset.univ : Finset (Fin m)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = m := Fintype.card_fin m
      · rintro ⟨s, ⟨h2, _⟩, heq⟩; omega
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 2 m) : Set ℕ) Ts := by
      intro s₁ _ s₂ _ hne
      change Disjoint (Ts s₁) (Ts s₂)
      rw [Finset.disjoint_left]
      intro τ h1 h2
      have e1 : (supp τ).card = s₁ := (Finset.mem_filter.mp h1).2
      have e2 : (supp τ).card = s₂ := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
    have hcard_le : (BadTotal.card : ℝ) ≤
        ∑ s ∈ Finset.Icc 2 m, ∑ τ ∈ Ts s, ((Bad τ).card : ℝ) := by
      have hnat : BadTotal.card ≤ ∑ τ ∈ Tge2, (Bad τ).card := Finset.card_biUnion_le
      rw [hTge2_eq, Finset.sum_biUnion hdisj] at hnat
      exact_mod_cast hnat
    -- Per-level upper bound using rademacher_tail_bound
    have hlevel_le : ∀ s ∈ Finset.Icc 2 m,
        ∑ τ ∈ Ts s, ((Bad τ).card : ℝ) ≤
          (2 : ℝ) ^ (m * d₁) *
            ((2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
              Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2)) := by
      intro s hs
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
      have hs1 : 1 ≤ s := by omega
      have hR1 : 1 < Rthr s := hRthr_gt1 s hs2
      have hterm : ∀ τ ∈ Ts s, ((Bad τ).card : ℝ) ≤
          (2 : ℝ) ^ (m * d₁) * Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2) := by
        intro τ hτ
        have hscard : (supp τ).card = s := (Finset.mem_filter.mp hτ).2
        have hsupp_eq : Finset.univ.filter (fun j => signOf (τ j) ≠ 0) = supp τ := by
          ext j; simp [supp, signOf_ne_zero_iff]
        have htail := rademacher_tail_bound hd₁ (fun j => signOf (τ j))
          (fun j => signOf_vals (τ j)) hR1 (by rw [hsupp_eq, hscard]; exact hs1)
        dsimp only at htail
        rw [hsupp_eq, hscard] at htail
        have hBad_eq : Bad τ = Finset.univ.filter (fun ω : Fin m → Fin d₁ → Bool =>
            Rthr s * (s : ℝ) < ‖∑ j : Fin m, (signOf (τ j) : ℝ) • radVec d₁ (ω j)‖ ^ 2) := by
          dsimp [Bad]; rw [hscard]
        rw [hBad_eq]
        exact htail
      have hcount : ((Ts s).card : ℝ) ≤ (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s := by
        calc ((Ts s).card : ℝ)
            ≤ (2 : ℝ) ^ s * ((m.choose s : ℕ) : ℝ) := card_signVec_support_le m s
          _ ≤ (2 : ℝ) ^ s * (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s :=
              mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow m hs1) (by positivity)
          _ = (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s := by
              rw [← mul_pow]; congr 1; ring
      calc ∑ τ ∈ Ts s, ((Bad τ).card : ℝ)
          ≤ ∑ _τ ∈ Ts s, ((2 : ℝ) ^ (m * d₁) *
              Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2)) :=
            Finset.sum_le_sum hterm
        _ = ((Ts s).card : ℝ) * ((2 : ℝ) ^ (m * d₁) *
              Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
              ((2 : ℝ) ^ (m * d₁) *
                Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = (2 : ℝ) ^ (m * d₁) *
              ((2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
                Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2)) := by ring
    -- Split the sum over Icc 2 m into Icc 2 (s₀ - 1) and Icc s₀ m
    have hsplit : Finset.Icc 2 m = Finset.Icc 2 (s₀ - 1) ∪ Finset.Icc s₀ m := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hsplit_disj : Disjoint (Finset.Icc 2 (s₀ - 1)) (Finset.Icc s₀ m) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    -- Regime 2 sum < 1/2
    have hsum_lo : ∑ s ∈ Finset.Icc 2 (s₀ - 1),
        (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
          Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2) < 1 / 2 := by
      have hterm_lo : ∀ s ∈ Finset.Icc 2 (s₀ - 1),
          (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
            Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2) ≤
            (Real.exp 1 * (m : ℝ)) ^ s₀ * Real.exp (-((d₁ : ℝ) / 2) * η) := by
        intro s hs
        have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
        have hs_lt : s < s₀ := by have := (Finset.mem_Icc.mp hs).2; omega
        have hR : Rthr s = 1 + δ := by dsimp [Rthr]; rw [if_pos hs_lt]
        rw [hR]
        have hbase : 2 * Real.exp 1 * (m : ℝ) / (s : ℝ) ≤ Real.exp 1 * (m : ℝ) := by
          have hs2_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
          rw [div_le_iff₀ (by linarith)]
          have : (0 : ℝ) ≤ Real.exp 1 * (m : ℝ) := by positivity
          nlinarith
        have hge1 : (1 : ℝ) ≤ Real.exp 1 * (m : ℝ) := by
          have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          nlinarith
        have hpow_le : (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s ≤ (Real.exp 1 * (m : ℝ)) ^ s₀ := by
          calc (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s
              ≤ (Real.exp 1 * (m : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) hbase s
            _ ≤ (Real.exp 1 * (m : ℝ)) ^ s₀ := pow_le_pow_right₀ hge1 hs_lt.le
        exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      have hcard_lo : ((Finset.Icc 2 (s₀ - 1)).card : ℝ) ≤ (s₀ : ℝ) := by
        have hnat : (Finset.Icc 2 (s₀ - 1)).card ≤ s₀ := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast hnat
      calc ∑ s ∈ Finset.Icc 2 (s₀ - 1),
            (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
              Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2)
          ≤ ∑ _s ∈ Finset.Icc 2 (s₀ - 1),
              ((Real.exp 1 * (m : ℝ)) ^ s₀ * Real.exp (-((d₁ : ℝ) / 2) * η)) :=
            Finset.sum_le_sum hterm_lo
        _ = ((Finset.Icc 2 (s₀ - 1)).card : ℝ) *
              ((Real.exp 1 * (m : ℝ)) ^ s₀ * Real.exp (-((d₁ : ℝ) / 2) * η)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s₀ : ℝ) * ((Real.exp 1 * (m : ℝ)) ^ s₀ * Real.exp (-((d₁ : ℝ) / 2) * η)) :=
            mul_le_mul_of_nonneg_right hcard_lo (by positivity)
        _ = (s₀ : ℝ) * (Real.exp 1 * (m : ℝ)) ^ s₀ * Real.exp (-((d₁ : ℝ) / 2) * η) := by ring
        _ < 1 / 2 := hreg2_small
    -- Regime 1 sum < 1/2
    have hsum_hi : ∑ s ∈ Finset.Icc s₀ m,
        (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
          Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2) < 1 / 2 := by
      have hterm_hi : ∀ s ∈ Finset.Icc s₀ m,
          (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
            Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2) ≤ ((1 : ℝ) / 4) ^ s := by
        intro s hs
        have hs_ge : s₀ ≤ s := (Finset.mem_Icc.mp hs).1
        have hs_le : s ≤ m := (Finset.mem_Icc.mp hs).2
        have hnot_lt : ¬ (s < s₀) := by omega
        have hR : Rthr s = γ * (s : ℝ) ^ (2 * p - 1) := by dsimp [Rthr]; rw [if_neg hnot_lt]
        rw [hR]
        have hR_ge4 : 4 ≤ γ * (s : ℝ) ^ (2 * p - 1) := by
          have hge : (s₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
          exact hs₀_rpow.trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hge h2pm1.le) hγ_pos.le)
        exact rademacher_regime1_term_le hp1 hp2 (by omega) hs_le hd₁_pos hγ_pos hR_ge4 hm_pow_le
      calc ∑ s ∈ Finset.Icc s₀ m,
            (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
              Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2)
          ≤ ∑ s ∈ Finset.Icc s₀ m, ((1 : ℝ) / 4) ^ s := Finset.sum_le_sum hterm_hi
        _ ≤ ∑ s ∈ Finset.Icc 2 m, ((1 : ℝ) / 4) ^ s := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
            · intro s _ _; positivity
        _ < 1 / 2 := sum_inv_four_pow_lt_half m
    -- Combine Regime 1 and Regime 2
    have hsum_tot : ∑ s ∈ Finset.Icc 2 m,
        (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
          Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2) < 1 := by
      rw [hsplit, Finset.sum_union hsplit_disj]
      linarith
    calc (BadTotal.card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 2 m, ∑ τ ∈ Ts s, ((Bad τ).card : ℝ) := hcard_le
      _ ≤ ∑ s ∈ Finset.Icc 2 m, (2 : ℝ) ^ (m * d₁) *
            ((2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
              Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2)) :=
          Finset.sum_le_sum hlevel_le
      _ = (2 : ℝ) ^ (m * d₁) * ∑ s ∈ Finset.Icc 2 m,
            (2 * Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
              Real.exp (-((d₁ : ℝ) / 2) * (Real.sqrt (Rthr s) - 1) ^ 2) := by
          rw [← Finset.mul_sum]
      _ < (2 : ℝ) ^ (m * d₁) * 1 :=
          mul_lt_mul_of_pos_left hsum_tot (by positivity)
      _ = (2 : ℝ) ^ (m * d₁) := mul_one _
  -- Hence there exists a good Rademacher configuration ω ∉ BadTotal
  have hcard_univ : ((Finset.univ : Finset (Fin m → Fin d₁ → Bool)).card : ℝ) =
      (2 : ℝ) ^ (m * d₁) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
    norm_cast
  have hlt_univ : BadTotal.card < (Finset.univ : Finset (Fin m → Fin d₁ → Bool)).card := by
    have : (BadTotal.card : ℝ) < ((Finset.univ : Finset (Fin m → Fin d₁ → Bool)).card : ℝ) := by
      rwa [hcard_univ]
    exact_mod_cast this
  have hne_univ : BadTotal ≠ Finset.univ := fun heq => by rw [heq] at hlt_univ; exact lt_irrefl _ hlt_univ
  have hex_good : ∃ ω : Fin m → Fin d₁ → Bool, ω ∉ BadTotal := by
    by_contra hall
    push_neg at hall
    apply hne_univ
    ext ω; simp [hall ω]
  rcases hex_good with ⟨ω, hω⟩
  -- Apply cone_antipodal_optimal to u j := radVec d₁ (ω j)
  let u : Fin m → EuclideanSpace ℝ (Fin d₁) := fun j => radVec d₁ (ω j)
  have hu : ∀ j : Fin m, ‖u j‖ = 1 := fun j => norm_radVec hd₁ (ω j)
  have hred : ∀ (σ : Fin m → ℤ),
      (∀ j, σ j = -1 ∨ σ j = 0 ∨ σ j = 1) →
      let s := (Finset.univ.filter (fun j => σ j ≠ 0)).card
      2 ≤ s →
      (1 - ((2 * m : ℕ) : ℝ) ^ (2 * p - 2)) * ‖∑ j : Fin m, (σ j : ℝ) • u j‖ ^ 2 ≤
        (s : ℝ) ^ (2 * p) - (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := by
    intro σ hσ s hs2
    -- Encode σ as τ : Fin m → Fin 3
    let τ : Fin m → Fin 3 := fun j =>
      if σ j = -1 then 0 else if σ j = 0 then 1 else 2
    have hστ : ∀ j, signOf (τ j) = σ j := by
      intro j; dsimp [τ]
      rcases hσ j with h | h | h <;> simp [h, signOf]
    have hsupp_eq : supp τ = Finset.univ.filter (fun j => σ j ≠ 0) := by
      ext j; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and,
        ← signOf_ne_zero_iff, hστ]
    have hcard_eq : (supp τ).card = s := by rw [hsupp_eq]
    have hτ_mem : τ ∈ Tge2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hnot_bad : ω ∉ Bad τ := fun hmem => hω (Finset.mem_biUnion.mpr ⟨τ, hτ_mem, hmem⟩)
    have hnorm_le : ‖∑ j : Fin m, (σ j : ℝ) • u j‖ ^ 2 ≤ Rthr s * (s : ℝ) := by
      have hnot : ¬ (Rthr (supp τ).card * ((supp τ).card : ℝ) <
          ‖∑ j : Fin m, (signOf (τ j) : ℝ) • radVec d₁ (ω j)‖ ^ 2) := by
        intro hlt
        exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [hcard_eq] at hnot
      have heq_sum : (∑ j : Fin m, (signOf (τ j) : ℝ) • radVec d₁ (ω j)) =
          ∑ j : Fin m, (σ j : ℝ) • u j := by
        apply Finset.sum_congr rfl; intro j _; rw [hστ j]
      rw [heq_sum] at hnot
      exact le_of_not_gt hnot
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hs_le_m : s ≤ m := by
      calc s = (Finset.univ.filter (fun j => σ j ≠ 0)).card := rfl
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := Fintype.card_fin m
    have h1m_le1 : 1 - ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) ≤ 1 := by
      have : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := by positivity
      linarith
    have hRthr_le : Rthr s * (s : ℝ) ≤
        (s : ℝ) ^ (2 * p) - (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := by
      have hs_pow_split : (s : ℝ) ^ (2 * p - 1) * (s : ℝ) = (s : ℝ) ^ (2 * p) := by
        conv_lhs => rhs; rw [← Real.rpow_one (s : ℝ)]
        rw [← Real.rpow_add hs_pos]; ring_nf
      dsimp [Rthr]
      split_ifs with hlt
      · -- Regime 2: 2 ≤ s < s₀
        have hs_ge2_r : (2 : ℝ) ^ (2 * p - 1) ≤ (s : ℝ) ^ (2 * p - 1) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hs2) h2pm1.le
        have hs_le_s0 : (s : ℝ) ≤ ((s₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ s₀ - 1 by omega)
        have htail_s : (s : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) ≤ δ :=
          (mul_le_mul_of_nonneg_right hs_le_s0 (by positivity)).trans hlow_tail
        have h1 : 1 + δ ≤ (s : ℝ) ^ (2 * p - 1) - (s : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := by
          dsimp [δ] at htail_s ⊢; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
        calc (1 + δ) * (s : ℝ)
            ≤ ((s : ℝ) ^ (2 * p - 1) - (s : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2)) * (s : ℝ) := h2
          _ = (s : ℝ) ^ (2 * p - 1) * (s : ℝ) - (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := by
              ring
          _ = (s : ℝ) ^ (2 * p) - (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := by
              rw [hs_pow_split]
      · -- Regime 1: s₀ ≤ s ≤ m
        have hratio : ((s : ℝ) / ((2 * m : ℕ) : ℝ)) ^ (2 - 2 * p) ≤ (2 : ℝ) ^ (2 * p - 2) := by
          have hdiv_le : (s : ℝ) / ((2 * m : ℕ) : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_le_m
            push_cast; linarith
          calc ((s : ℝ) / ((2 * m : ℕ) : ℝ)) ^ (2 - 2 * p)
              ≤ (1 / 2 : ℝ) ^ (2 - 2 * p) :=
                Real.rpow_le_rpow (by positivity) hdiv_le (by linarith)
            _ = (2 : ℝ) ^ (2 * p - 2) := by
                rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                ring_nf
        have hsub_le : (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) ≤
            (2 : ℝ) ^ (2 * p - 2) * (s : ℝ) ^ (2 * p) := by
          have hmul := mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hs_pos.le (2 * p))
          have hlhs : ((s : ℝ) / ((2 * m : ℕ) : ℝ)) ^ (2 - 2 * p) * (s : ℝ) ^ (2 * p) =
              (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := by
            rw [Real.div_rpow hs_pos.le (by positivity)]
            have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
            rw [div_mul_eq_mul_div, ← Real.rpow_add hs_pos,
                show (2 - 2 * p) + 2 * p = (2 : ℝ) by ring, Real.rpow_two,
                div_eq_mul_inv, ← Real.rpow_neg h2m_pos.le,
                show -(2 - 2 * p) = 2 * p - 2 by ring]
          rwa [hlhs] at hmul
        calc γ * (s : ℝ) ^ (2 * p - 1) * (s : ℝ)
            = (1 - (2 : ℝ) ^ (2 * p - 2)) * ((s : ℝ) ^ (2 * p - 1) * (s : ℝ)) := by
              dsimp [γ]; ring
          _ = (s : ℝ) ^ (2 * p) - (2 : ℝ) ^ (2 * p - 2) * (s : ℝ) ^ (2 * p) := by
              rw [hs_pow_split]; ring
          _ ≤ (s : ℝ) ^ (2 * p) - (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := by
              linarith
    calc (1 - ((2 * m : ℕ) : ℝ) ^ (2 * p - 2)) * ‖∑ j : Fin m, (σ j : ℝ) • u j‖ ^ 2
        ≤ 1 * ‖∑ j : Fin m, (σ j : ℝ) • u j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1m_le1 (sq_nonneg _)
      _ = ‖∑ j : Fin m, (σ j : ℝ) • u j‖ ^ 2 := one_mul _
      _ ≤ Rthr s * (s : ℝ) := hnorm_le
      _ ≤ (s : ℝ) ^ (2 * p) - (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 2) := hRthr_le
  exact cone_antipodal_optimal hp1 hp2 hm1 hu hred

end GilbertSteinerDegree

