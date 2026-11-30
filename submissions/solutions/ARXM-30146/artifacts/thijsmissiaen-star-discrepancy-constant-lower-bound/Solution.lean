import Mathlib

/-!
# Resolution of Open Problem 16 in arXiv:1407.2380v1 (Larcher, 2014)

**Problem (Open Problem 16 of Gerhard Larcher, "Discrepancy estimates for sequences:
new results and open problems", arXiv:1407.2380v1).**
Let `c` be maximal such that for every sequence `(x_n)_{n ≥ 0}` in `[0, 1)` we have
`D_N^* ≥ c * (log N) / N` for infinitely many `N`.
Improve the best previously known bounds `0.06015... ≤ c ≤ 0.222...` for `c`.

**Main Result.**
We prove that for every sequence `x : ℕ → ℝ` with `∀ n, 0 ≤ x n ∧ x n < 1`,
there are infinitely many `N ≥ 1` such that
`D_N^*(x) ≥ (187 / (4200 * Real.log 2)) * (Real.log N / N)`.
In particular,
`starDiscrepancyConstant ≥ 187 / (4200 * Real.log 2) > 642 / 10000 = 0.0642 > 0.06015`,
strictly improving Béjian's (1982) lower bound `0.06015...`.

**Method and Attribution.**
Our proof builds on the method of Liardet (1979), Tijdeman–Wagner (1980), and
Larcher (2014, arXiv:1407.2094 / J. Complexity 2015), who observed the slope-variation
constraint ("Condition A") on `max_{A₂} D_n - max_{A₀} D_n` and `min_{A₂} D_n - min_{A₀} D_n`.
Instead of relying on a compactness/variational minimizer argument over admissible functions
(where concavity on the intermediate slope regime breaks equal-length symmetry in general),
we introduce an explicit piecewise-quadratic dual potential `Ψ : ℝ → ℝ` with `λ = 1/5`
and base `a = 4` (giving exact integer block sizes `4^t` with no rounding error).
This yields a completely elementary, direct proof of `∫₀¹ |f(x)| dx ≥ 187/1050`
for every finite point set, and hence `c^* ≥ 187 / (4200 * log 2) ≈ 0.064234... > 0.0642`.
We also prove via the base-2 van der Corput sequence that the set of valid lower-bound
constants is bounded above, so `starDiscrepancyConstant = sSup ...` is well-defined and
satisfies `starDiscrepancyConstant > 0.0642 > 0.06015`.
-/

open scoped BigOperators
open MeasureTheory

namespace ARXM30146

/-! ## Section 1: Problem Definitions -/

/-- Number of indices `0 ≤ n < N` with `x n < α`. -/
noncomputable def countLess (x : ℕ → ℝ) (N : ℕ) (α : ℝ) : ℕ :=
  ((Finset.range N).filter (fun n => x n < α)).card

/-- Unnormalized local discrepancy `D_N(α) = #{0 ≤ n < N : x_n < α} - N * α`. -/
noncomputable def localDiscrepancy (x : ℕ → ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  (countLess x N α : ℝ) - (N : ℝ) * α

/-- One-dimensional star discrepancy `D_N^*` of the first `N` elements of `x`. -/
noncomputable def starDiscrepancy (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1, r = |(countLess x N α : ℝ) / (N : ℝ) - α| }

/-- A constant `c` is a valid universal star-discrepancy lower bound if every sequence in `[0, 1)`
satisfies `D_N^* ≥ c * (log N) / N` for infinitely many `N ≥ 1`. -/
def isValidStarDiscrepancyLowerBound (c : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, (∀ n, 0 ≤ x n ∧ x n < 1) →
    ∀ M : ℕ, ∃ N ≥ M, 1 ≤ N ∧ starDiscrepancy x N ≥ c * (Real.log (N : ℝ) / (N : ℝ))

/-- The one-dimensional star discrepancy constant `c^*`. -/
noncomputable def starDiscrepancyConstant : ℝ :=
  sSup { c : ℝ | isValidStarDiscrepancyLowerBound c }

/-! ## Section 2: Elementary Oscillation Inequality (Larcher Lemma 1) -/

/-- For any finite nonempty set `A` and nonempty subsets `A₀, A₂ ⊆ A`, the oscillation of `f`
on `A` is bounded below by the average of the oscillations on `A₀, A₂` plus half the absolute
differences of their maxima and minima. -/
lemma oscillation_split {A A₀ A₂ : Finset ℕ} (hA : A.Nonempty) (hA₀ : A₀.Nonempty)
    (hA₂ : A₂.Nonempty) (h0 : A₀ ⊆ A) (h2 : A₂ ⊆ A) (f : ℕ → ℝ) :
    A.sup' hA f - A.inf' hA f ≥
      (1 / 2 : ℝ) * (A₂.sup' hA₂ f - A₂.inf' hA₂ f) +
      (1 / 2 : ℝ) * (A₀.sup' hA₀ f - A₀.inf' hA₀ f) +
      (1 / 2 : ℝ) * |A₂.sup' hA₂ f - A₀.sup' hA₀ f| +
      (1 / 2 : ℝ) * |A₂.inf' hA₂ f - A₀.inf' hA₀ f| := by
  have hsup2 : A₂.sup' hA₂ f ≤ A.sup' hA f := Finset.sup'_mono f h2 hA₂
  have hsup0 : A₀.sup' hA₀ f ≤ A.sup' hA f := Finset.sup'_mono f h0 hA₀
  have hinf2 : A.inf' hA f ≤ A₂.inf' hA₂ f := Finset.inf'_mono f h2 hA₂
  have hinf0 : A.inf' hA f ≤ A₀.inf' hA₀ f := Finset.inf'_mono f h0 hA₀
  have hmax : max (A₂.sup' hA₂ f) (A₀.sup' hA₀ f) ≤ A.sup' hA f := max_le hsup2 hsup0
  have hmin : A.inf' hA f ≤ min (A₂.inf' hA₂ f) (A₀.inf' hA₀ f) := le_min hinf2 hinf0
  rcases le_total (A₂.sup' hA₂ f) (A₀.sup' hA₀ f) with hs | hs <;>
    rcases le_total (A₂.inf' hA₂ f) (A₀.inf' hA₀ f) with hi | hi
  · rw [max_eq_right hs] at hmax; rw [min_eq_left hi] at hmin
    rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr hi)]
    linarith
  · rw [max_eq_right hs] at hmax; rw [min_eq_right hi] at hmin
    rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith
  · rw [max_eq_left hs] at hmax; rw [min_eq_left hi] at hmin
    rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonpos (sub_nonpos.mpr hi)]
    linarith
  · rw [max_eq_left hs] at hmax; rw [min_eq_right hi] at hmin
    rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith

/-! ## Section 3: Explicit Dual Potential `Ψ` and Master Algebraic Inequalities -/

noncomputable def fA (y : ℝ) : ℝ := y ^ 2 / 4 - y / 10
noncomputable def fB (y : ℝ) : ℝ := y ^ 2 / 6 - y / 15 - 1 / 300
noncomputable def fC (y : ℝ) : ℝ := y ^ 2 / 8 - y / 20 - 1 / 600
noncomputable def g1 (y : ℝ) : ℝ := -(y ^ 2 / 6) - y / 15
noncomputable def g2 (y : ℝ) : ℝ := -(y ^ 2 / 8) - y / 20 + 1 / 600

/-- Piecewise-quadratic dual potential for `λ = 1/5`, `a = 4`. -/
noncomputable def Psi (y : ℝ) : ℝ :=
  if 0 ≤ y then
    if y ≤ 1 / 5 then fA y else min (fB y) (fC y)
  else
    if -(1 / 5) ≤ y then g1 y else g2 y

lemma Psi_zero : Psi 0 = 0 := by
  unfold Psi fA
  norm_num

lemma Psi_of_nonneg_le {y : ℝ} (h0 : 0 ≤ y) (h5 : y ≤ 1 / 5) : Psi y = fA y := by
  unfold Psi; split_ifs; rfl

lemma Psi_of_gt_fifth {y : ℝ} (h5 : 1 / 5 < y) : Psi y = min (fB y) (fC y) := by
  unfold Psi; split_ifs <;> linarith

lemma Psi_of_neg_ge {y : ℝ} (h0 : y < 0) (h5 : -(1 / 5) ≤ y) : Psi y = g1 y := by
  unfold Psi; split_ifs <;> linarith

lemma Psi_of_lt_neg_fifth {y : ℝ} (h5 : y < -(1 / 5)) : Psi y = g2 y := by
  unfold Psi; split_ifs <;> linarith

lemma Psi_nonneg_ge (y : ℝ) (hy : 0 ≤ y) : -(1 / 100 : ℝ) ≤ Psi y := by
  by_cases h5 : y ≤ 1 / 5
  · rw [Psi_of_nonneg_le hy h5]; unfold fA; nlinarith [sq_nonneg (y - 1 / 5)]
  · push Not at h5
    rw [Psi_of_gt_fifth h5]
    apply le_min
    · unfold fB; nlinarith [sq_nonneg (y - 1 / 5)]
    · unfold fC; nlinarith [sq_nonneg (y - 1 / 5)]

/-- Helper: a concave quadratic `t ↦ t * h / 2 - t^2 / 8 + (d - 1/5) * t` on `[t₁, t₂]`
is bounded below by the minimum of its endpoint values. -/
private lemma concave_quad_ge_min (h d t₁ t₂ t c : ℝ) (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂)
    (h1 : c ≤ t₁ * h / 2 - t₁ ^ 2 / 8 + (d - 1 / 5) * t₁)
    (h2 : c ≤ t₂ * h / 2 - t₂ ^ 2 / 8 + (d - 1 / 5) * t₂) :
    c ≤ t * h / 2 - t ^ 2 / 8 + (d - 1 / 5) * t := by
  by_cases hlen : t₁ = t₂
  · subst hlen
    have : t = t₁ := le_antisymm ht₂ ht₁
    subst this; exact h1
  · have hpos : 0 < t₂ - t₁ := sub_pos.mpr (lt_of_le_of_ne (le_trans ht₁ ht₂) hlen)
    have hmul : 0 ≤ (t₂ - t) * (t - t₁) := mul_nonneg (sub_nonneg.mpr ht₂) (sub_nonneg.mpr ht₁)
    have hlin : (t₂ - t₁) * c ≤
        (t₂ - t) * (t₁ * h / 2 - t₁ ^ 2 / 8 + (d - 1 / 5) * t₁) +
        (t - t₁) * (t₂ * h / 2 - t₂ ^ 2 / 8 + (d - 1 / 5) * t₂) := by
      nlinarith
    have hident :
        (t₂ - t₁) * (t * h / 2 - t ^ 2 / 8 + (d - 1 / 5) * t) -
        ((t₂ - t) * (t₁ * h / 2 - t₁ ^ 2 / 8 + (d - 1 / 5) * t₁) +
         (t - t₁) * (t₂ * h / 2 - t₂ ^ 2 / 8 + (d - 1 / 5) * t₂)) =
        (t₂ - t₁) * ((t₂ - t) * (t - t₁)) / 8 := by ring
    have hnonneg : 0 ≤ (t₂ - t₁) * ((t₂ - t) * (t - t₁)) / 8 := by positivity
    nlinarith

/-- Master Algebraic Inequality 1 (general shifted form):
for `r ∈ [2, 3]`, `d ≥ 0`, `t ≥ 0`, `r * t ≤ h ≤ (r + 1) * t`, we have
`d * t + (h^2 - 2 r t h + r(r+1) t^2)/2 - t/5 ≥ Psi (d + h) + Psi (-d)`. -/
lemma quad_bound_shift (r d t h : ℝ) (hr2 : 2 ≤ r) (hr3 : r ≤ 3)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hl : r * t ≤ h) (hu : h ≤ (r + 1) * t) :
    Psi (d + h) + Psi (-d) ≤
      d * t + (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 - t / 5 := by
  have hh : 0 ≤ h := by nlinarith
  have hdh : 0 ≤ d + h := by linarith
  have hsq : d * t + (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 - t / 5 =
      (r * t - h + t / 2) ^ 2 / 2 + (t * h / 2 - t ^ 2 / 8 + (d - 1 / 5) * t) := by ring
  have hr_ge2 : h ≤ 5 / 2 * t →
      d * t + (h ^ 2 - 4 * t * h + 6 * t ^ 2) / 2 - t / 5 ≤
        d * t + (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 - t / 5 := by
    intro hle
    have hdiff : (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 -
           (h ^ 2 - 4 * t * h + 6 * t ^ 2) / 2 =
           (r - 2) * t * ((r + 3) * t / 2 - h) := by ring
    have h1 : 0 ≤ (r - 2) * t := mul_nonneg (by linarith) ht
    have h2 : 0 ≤ (r + 3) * t / 2 - h := by nlinarith
    have h3 : 0 ≤ (r - 2) * t * ((r + 3) * t / 2 - h) := mul_nonneg h1 h2
    linarith
  have hr_ge3 : 7 / 2 * t ≤ h →
      d * t + (h ^ 2 - 6 * t * h + 12 * t ^ 2) / 2 - t / 5 ≤
        d * t + (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 - t / 5 := by
    intro hge
    have hdiff : (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 -
           (h ^ 2 - 6 * t * h + 12 * t ^ 2) / 2 =
           (3 - r) * t * (h - (r + 4) * t / 2) := by ring
    have h1 : 0 ≤ (3 - r) * t := mul_nonneg (by linarith) ht
    have h2 : 0 ≤ h - (r + 4) * t / 2 := by nlinarith
    have h3 : 0 ≤ (3 - r) * t * (h - (r + 4) * t / 2) := mul_nonneg h1 h2
    linarith
  by_cases hd5 : d ≤ 1 / 5
  · have hPsi_neg : Psi (-d) = g1 (-d) := by
      by_cases hd0 : d = 0
      · subst hd0; rw [neg_zero, Psi_zero]; unfold g1; ring
      · exact Psi_of_neg_ge (by linarith [lt_of_le_of_ne hd (Ne.symm hd0)]) (by linarith)
    rw [hPsi_neg]
    by_cases hdh5 : d + h ≤ 1 / 5
    · rw [Psi_of_nonneg_le hdh hdh5]
      by_cases h52 : h ≤ 5 / 2 * t
      · have h1 := hr_ge2 h52
        have h2 : fA (d + h) + g1 (-d) ≤ d * t + (h ^ 2 - 4 * t * h + 6 * t ^ 2) / 2 - t / 5 := by
          unfold fA g1
          have hident :
              (d * t + (h ^ 2 - 4 * t * h + 6 * t ^ 2) / 2 - t / 5) -
              (((d + h) ^ 2 / 4 - (d + h) / 10) + (-((-d) ^ 2 / 6) - (-d) / 15)) =
              (h - 2 * t) * ((1 / 5 - d - h) / 2 + 3 * (h - 2 * t) / 4) + d * (2 / 5 - d) / 12 := by ring
          have hht : 0 ≤ h - 2 * t := by nlinarith
          have ha1 : 0 ≤ (h - 2 * t) * ((1 / 5 - d - h) / 2 + 3 * (h - 2 * t) / 4) :=
            mul_nonneg hht (by linarith)
          have ha2 : 0 ≤ d * (2 / 5 - d) / 12 := by nlinarith
          linarith
        linarith
      · push Not at h52
        have hmid : t * h / 2 - t ^ 2 / 8 + (d - 1 / 5) * t ≤
            d * t + (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 - t / 5 := by
          rw [hsq]; nlinarith [sq_nonneg (r * t - h + t / 2)]
        have ht_lo : h / 4 ≤ t := by nlinarith
        have ht_hi : t ≤ 2 * h / 5 := by linarith
        have he1 : fA (d + h) + g1 (-d) ≤
            (h / 4) * h / 2 - (h / 4) ^ 2 / 8 + (d - 1 / 5) * (h / 4) := by
          unfold fA g1
          have hident :
              ((h / 4) * h / 2 - (h / 4) ^ 2 / 8 + (d - 1 / 5) * (h / 4)) -
              (((d + h) ^ 2 / 4 - (d + h) / 10) + (-((-d) ^ 2 / 6) - (-d) / 15)) =
              h * ((1 / 5 - d - h) / 4 + 15 * h / 128) + d * (2 / 5 - d) / 12 := by ring
          have ha1 : 0 ≤ h * ((1 / 5 - d - h) / 4 + 15 * h / 128) := mul_nonneg hh (by linarith)
          have ha2 : 0 ≤ d * (2 / 5 - d) / 12 := by nlinarith
          linarith
        have he2 : fA (d + h) + g1 (-d) ≤
            (2 * h / 5) * h / 2 - (2 * h / 5) ^ 2 / 8 + (d - 1 / 5) * (2 * h / 5) := by
          unfold fA g1
          have hident :
              ((2 * h / 5) * h / 2 - (2 * h / 5) ^ 2 / 8 + (d - 1 / 5) * (2 * h / 5)) -
              (((d + h) ^ 2 / 4 - (d + h) / 10) + (-((-d) ^ 2 / 6) - (-d) / 15)) =
              h * ((1 / 5 - d - h) / 10 + 3 * h / 100) + d * (2 / 5 - d) / 12 := by ring
          have ha1 : 0 ≤ h * ((1 / 5 - d - h) / 10 + 3 * h / 100) := mul_nonneg hh (by linarith)
          have ha2 : 0 ≤ d * (2 / 5 - d) / 12 := by nlinarith
          linarith
        exact le_trans (concave_quad_ge_min h d (h / 4) (2 * h / 5) t _ ht_lo ht_hi he1 he2) hmid
    · push Not at hdh5
      rw [Psi_of_gt_fifth hdh5]
      have hB_bound : ∀ s : ℝ, fB (d + h) + g1 (-d) ≤
          d * s + (h ^ 2 - 4 * s * h + 6 * s ^ 2) / 2 - s / 5 := by
        intro s; unfold fB g1
        have hident :
            (d * s + (h ^ 2 - 4 * s * h + 6 * s ^ 2) / 2 - s / 5) -
            (((d + h) ^ 2 / 6 - (d + h) / 15 - 1 / 300) + (-((-d) ^ 2 / 6) - (-d) / 15)) =
            3 * (s - (2 * h - d + 1 / 5) / 6) ^ 2 + d * (2 / 5 - d) / 12 := by ring
        have ha1 : 0 ≤ 3 * (s - (2 * h - d + 1 / 5) / 6) ^ 2 := by positivity
        have ha2 : 0 ≤ d * (2 / 5 - d) / 12 := by nlinarith
        linarith
      have hC_bound : ∀ s : ℝ, fC (d + h) + g1 (-d) ≤
          d * s + (h ^ 2 - 6 * s * h + 12 * s ^ 2) / 2 - s / 5 := by
        intro s; unfold fC g1
        have hident :
            (d * s + (h ^ 2 - 6 * s * h + 12 * s ^ 2) / 2 - s / 5) -
            (((d + h) ^ 2 / 8 - (d + h) / 20 - 1 / 600) + (-((-d) ^ 2 / 6) - (-d) / 15)) =
            6 * (s - (3 * h - d + 1 / 5) / 12) ^ 2 := by ring
        have ha1 : 0 ≤ 6 * (s - (3 * h - d + 1 / 5) / 12) ^ 2 := by positivity
        linarith
      by_cases h52 : h ≤ 5 / 2 * t
      · exact le_trans (add_le_add (min_le_left _ _) le_rfl) (le_trans (hB_bound t) (hr_ge2 h52))
      · by_cases h72 : 7 / 2 * t ≤ h
        · exact le_trans (add_le_add (min_le_right _ _) le_rfl) (le_trans (hC_bound t) (hr_ge3 h72))
        · push Not at h52 h72
          have hmid : t * h / 2 - t ^ 2 / 8 + (d - 1 / 5) * t ≤
              d * t + (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 - t / 5 := by
            rw [hsq]; nlinarith [sq_nonneg (r * t - h + t / 2)]
          have ht_lo : 2 * h / 7 ≤ t := by linarith
          have ht_hi : t ≤ 2 * h / 5 := by linarith
          have he1 : min (fB (d + h)) (fC (d + h)) + g1 (-d) ≤
              (2 * h / 7) * h / 2 - (2 * h / 7) ^ 2 / 8 + (d - 1 / 5) * (2 * h / 7) := by
            have eq1 : (2 * h / 7) * h / 2 - (2 * h / 7) ^ 2 / 8 + (d - 1 / 5) * (2 * h / 7) =
                d * (2 * h / 7) + (h ^ 2 - 6 * (2 * h / 7) * h + 12 * (2 * h / 7) ^ 2) / 2 -
                  (2 * h / 7) / 5 := by ring
            rw [eq1]
            exact le_trans (add_le_add (min_le_right _ _) le_rfl) (hC_bound (2 * h / 7))
          have he2 : min (fB (d + h)) (fC (d + h)) + g1 (-d) ≤
              (2 * h / 5) * h / 2 - (2 * h / 5) ^ 2 / 8 + (d - 1 / 5) * (2 * h / 5) := by
            have eq2 : (2 * h / 5) * h / 2 - (2 * h / 5) ^ 2 / 8 + (d - 1 / 5) * (2 * h / 5) =
                d * (2 * h / 5) + (h ^ 2 - 4 * (2 * h / 5) * h + 6 * (2 * h / 5) ^ 2) / 2 -
                  (2 * h / 5) / 5 := by ring
            rw [eq2]
            exact le_trans (add_le_add (min_le_left _ _) le_rfl) (hB_bound (2 * h / 5))
          exact le_trans (concave_quad_ge_min h d (2 * h / 7) (2 * h / 5) t _ ht_lo ht_hi he1 he2) hmid
  · push Not at hd5
    rw [Psi_of_gt_fifth (by linarith), Psi_of_lt_neg_fifth (by linarith)]
    refine le_trans (add_le_add (min_le_right _ _) le_rfl) ?_
    unfold fC g2
    have hident :
        (d * t + (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 - t / 5) -
        (((d + h) ^ 2 / 8 - (d + h) / 20 - 1 / 600) + (-((-d) ^ 2 / 8) - (-d) / 20 + 1 / 600)) =
        (d - 1 / 5) * (t - h / 4) + 3 / 8 * (h - 4 * r * t / 3) ^ 2 + r * (3 - r) / 6 * t ^ 2 := by ring
    have ht_ge : h / 4 ≤ t := by nlinarith
    have hterm1 : 0 ≤ (d - 1 / 5) * (t - h / 4) := mul_nonneg (by linarith) (by linarith)
    have hterm2 : 0 ≤ 3 / 8 * (h - 4 * r * t / 3) ^ 2 := by positivity
    have hterm3 : 0 ≤ r * (3 - r) / 6 * t ^ 2 := by
      have : 0 ≤ r * (3 - r) := mul_nonneg (by linarith) (by linarith)
      positivity
    linarith

/-- Specialization `d = 0` of `quad_bound_shift`. -/
lemma quad_bound_pos (r s h : ℝ) (hr2 : 2 ≤ r) (hr3 : r ≤ 3)
    (hs : 0 ≤ s) (hl : r * s ≤ h) (hu : h ≤ (r + 1) * s) :
    Psi h ≤ (h ^ 2 - 2 * r * s * h + r * (r + 1) * s ^ 2) / 2 - s / 5 := by
  have h0 := quad_bound_shift r 0 s h hr2 hr3 le_rfl hs hl hu
  simpa [Psi_zero] using h0

/-- Master Algebraic Inequality 2a: for all `a, b ∈ ℝ` with `a + b ≥ 0`,
`Psi a + Psi b ≥ -1/50`. -/
lemma Psi_pair_nonneg (a b : ℝ) (hab : 0 ≤ a + b) : -(1 / 50 : ℝ) ≤ Psi a + Psi b := by
  suffices hsym : ∀ x y : ℝ, 0 ≤ x → 0 ≤ x + y → -(1 / 50 : ℝ) ≤ Psi x + Psi y by
    rcases le_total 0 a with ha | ha
    · exact hsym a b ha hab
    · rw [add_comm]; exact hsym b a (by linarith) (by linarith)
  intro x y hx hxy
  by_cases hy : 0 ≤ y
  · linarith [Psi_nonneg_ge x hx, Psi_nonneg_ge y hy]
  · push Not at hy
    by_cases hy5 : -(1 / 5 : ℝ) ≤ y
    · rw [Psi_of_neg_ge hy hy5]
      have hg1 : 0 ≤ g1 y := by unfold g1; nlinarith
      linarith [Psi_nonneg_ge x hx]
    · push Not at hy5
      rw [Psi_of_lt_neg_fifth hy5, Psi_of_gt_fifth (by linarith)]
      have hC : 0 ≤ fC x + g2 y := by
        unfold fC g2
        have : (x ^ 2 / 8 - x / 20 - 1 / 600) + (-(y ^ 2 / 8) - y / 20 + 1 / 600) =
            (x + y) * ((x - y) / 8 - 1 / 20) := by ring
        nlinarith
      have hBC : -(1 / 300 : ℝ) ≤ fB x - fC x := by
        unfold fB fC
        have : (x ^ 2 / 6 - x / 15 - 1 / 300) - (x ^ 2 / 8 - x / 20 - 1 / 600) =
            ((5 * x - 1) ^ 2 - 2) / 600 := by ring
        nlinarith [sq_nonneg (5 * x - 1)]
      rw [min_add]
      exact le_min (by linarith) (by linarith)

/-- Helper: all 6 quadratic pairs `(f_i a + f_j b)` are `≥ (19/2100) * (a + b)` for `a + b ≥ 1`. -/
private lemma fA_fA_ge (a b : ℝ) (hab : 1 ≤ a + b) : (19 / 2100 : ℝ) * (a + b) ≤ fA a + fA b := by
  unfold fA
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 1)]

private lemma fA_fB_ge (a b : ℝ) (hab : 1 ≤ a + b) : (19 / 2100 : ℝ) * (a + b) ≤ fA a + fB b := by
  unfold fA fB
  nlinarith [sq_nonneg (5 * a - 2 * (a + b) - 1 / 5), sq_nonneg (a + b - 1)]

private lemma fA_fC_ge (a b : ℝ) (hab : 1 ≤ a + b) : (19 / 2100 : ℝ) * (a + b) ≤ fA a + fC b := by
  unfold fA fC
  nlinarith [sq_nonneg (3 * a - (a + b) - 1 / 5), sq_nonneg (a + b - 1)]

private lemma fB_fB_ge (a b : ℝ) (hab : 1 ≤ a + b) : (19 / 2100 : ℝ) * (a + b) ≤ fB a + fB b := by
  unfold fB
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 1)]

private lemma fB_fC_ge (a b : ℝ) (hab : 1 ≤ a + b) : (19 / 2100 : ℝ) * (a + b) ≤ fB a + fC b := by
  unfold fB fC
  have hident :
      (a ^ 2 / 6 - a / 15 - 1 / 300) + (b ^ 2 / 8 - b / 20 - 1 / 600) - (19 / 2100) * (a + b) =
      (7 * a - 3 * (a + b) - 1 / 5) ^ 2 / 168 + (a + b - 1) ^ 2 / 14 +
      23 / 300 * (a + b - 1) := by ring
  nlinarith [sq_nonneg (7 * a - 3 * (a + b) - 1 / 5), sq_nonneg (a + b - 1)]

private lemma fC_fC_ge (a b : ℝ) (hab : 1 ≤ a + b) : (19 / 2100 : ℝ) * (a + b) ≤ fC a + fC b := by
  unfold fC
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 1)]

/-- Master Algebraic Inequality 2b: for all `a, b ∈ ℝ` with `a + b ≥ 1`,
`Psi a + Psi b ≥ (19 / 2100) * (a + b)`. -/
lemma Psi_pair_ge_one (a b : ℝ) (hab : 1 ≤ a + b) :
    (19 / 2100 : ℝ) * (a + b) ≤ Psi a + Psi b := by
  suffices hsym : ∀ x y : ℝ, 0 ≤ x → 1 ≤ x + y → (19 / 2100 : ℝ) * (x + y) ≤ Psi x + Psi y by
    rcases le_total 0 a with ha | ha
    · exact hsym a b ha hab
    · rw [add_comm (Psi a) (Psi b), add_comm a b]; exact hsym b a (by linarith) (by linarith)
  intro x y hx hxy
  by_cases hy : 0 ≤ y
  · by_cases hx5 : x ≤ 1 / 5 <;> by_cases hy5 : y ≤ 1 / 5
    · rw [Psi_of_nonneg_le hx hx5, Psi_of_nonneg_le hy hy5]; exact fA_fA_ge x y hxy
    · push Not at hy5
      rw [Psi_of_nonneg_le hx hx5, Psi_of_gt_fifth hy5, add_min]
      exact le_min (fA_fB_ge x y hxy) (fA_fC_ge x y hxy)
    · push Not at hx5
      rw [Psi_of_gt_fifth hx5, Psi_of_nonneg_le hy hy5, min_add]
      refine le_min ?_ ?_
      · rw [add_comm (fB x) (fA y), add_comm x y]; exact fA_fB_ge y x (by linarith)
      · rw [add_comm (fC x) (fA y), add_comm x y]; exact fA_fC_ge y x (by linarith)
    · push Not at hx5 hy5
      rw [Psi_of_gt_fifth hx5, Psi_of_gt_fifth hy5, min_add]
      refine le_min ?_ ?_
      · rw [add_min]; exact le_min (fB_fB_ge x y hxy) (fB_fC_ge x y hxy)
      · rw [add_min]
        refine le_min ?_ (fC_fC_ge x y hxy)
        rw [add_comm (fC x) (fB y), add_comm x y]; exact fB_fC_ge y x (by linarith)
  · push Not at hy
    have hx1 : 1 < x := by linarith
    have hPx : Psi x = fC x := by
      rw [Psi_of_gt_fifth (by linarith)]
      apply min_eq_right
      unfold fB fC
      have : (x ^ 2 / 6 - x / 15 - 1 / 300) - (x ^ 2 / 8 - x / 20 - 1 / 600) =
          ((5 * x - 1) ^ 2 - 2) / 600 := by ring
      nlinarith
    rw [hPx]
    by_cases hy5 : -(1 / 5 : ℝ) ≤ y
    · rw [Psi_of_neg_ge hy hy5]
      have hg1 : 0 ≤ g1 y := by unfold g1; nlinarith
      have hfC : (19 / 2100 : ℝ) * x ≤ fC x := by unfold fC; nlinarith
      nlinarith
    · push Not at hy5
      rw [Psi_of_lt_neg_fifth hy5]
      unfold fC g2
      have hident :
          (x ^ 2 / 8 - x / 20 - 1 / 600) + (-(y ^ 2 / 8) - y / 20 + 1 / 600) =
          (x + y) * ((x - y) / 8 - 1 / 20) := by ring
      nlinarith

/-! ## Section 4: Per-Arc Integral Lower Bound under Bilipschitz Condition A -/

/-- On `[a, b]` with `F a = h ≥ 0`, `F b = 0`, and slope `-F' ∈ [q₀, q₀ + M]`,
integrating the two-piece linear lower bound split at `x* = a + (h - q₀(b - a)) / M` gives
`M * ∫ a..b, F x ≥ (h^2 - 2 r t h + r(r+1) t^2) / 2` where `r = q₀ / M`, `t = M(b - a)`. -/
lemma integral_bilipschitz_zero {M q₀ a b : ℝ} (hM : 0 < M) (hab : a ≤ b)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Icc a b))
    (hbilip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      q₀ * (y - x) ≤ F x - F y ∧ F x - F y ≤ (q₀ + M) * (y - x))
    (hFb : F b = 0) :
    let h := F a
    let r := q₀ / M
    let t := M * (b - a)
    (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 ≤ M * ∫ x in a..b, F x := by
  intro h r t
  have hbounds := hbilip a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  rw [hFb, sub_zero] at hbounds
  set xs : ℝ := a + (h - q₀ * (b - a)) / M with hxs_def
  have hxs_lo : a ≤ xs := by
    have : 0 ≤ (h - q₀ * (b - a)) / M := div_nonneg (by linarith [hbounds.1]) (le_of_lt hM)
    linarith
  have hxs_hi : xs ≤ b := by
    have : (h - q₀ * (b - a)) / M ≤ b - a := by
      rw [div_le_iff₀ hM]; nlinarith [hbounds.2]
    linarith
  have hint1 : IntervalIntegrable F volume a xs :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl hxs_hi)).intervalIntegrable_of_Icc hxs_lo
  have hint2 : IntervalIntegrable F volume xs b :=
    (hcont.mono (Set.Icc_subset_Icc hxs_lo le_rfl)).intervalIntegrable_of_Icc hxs_hi
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ x in a..xs, (h - (q₀ + M) * (x - a)) ≤ ∫ x in a..xs, F x := by
    apply intervalIntegral.integral_mono_on hxs_lo
    · exact ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).intervalIntegrable
    · exact hint1
    · intro x hx
      have hb := hbilip a ⟨le_rfl, hab⟩ x ⟨hx.1, le_trans hx.2 hxs_hi⟩ hx.1
      linarith [hb.2]
  have hright : ∫ x in xs..b, (q₀ * (b - x)) ≤ ∫ x in xs..b, F x := by
    apply intervalIntegral.integral_mono_on hxs_hi
    · exact ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn).intervalIntegrable
    · exact hint2
    · intro x hx
      have hb := hbilip x ⟨le_trans hxs_lo hx.1, hx.2⟩ b ⟨hab, le_rfl⟩ hx.2
      rw [hFb, sub_zero] at hb
      linarith [hb.1]
  have heval1 : ∫ x in a..xs, (h - (q₀ + M) * (x - a)) =
      h * (xs - a) - (q₀ + M) * (xs - a) ^ 2 / 2 := by
    have hfun : (fun x : ℝ => h - (q₀ + M) * (x - a)) =
        (fun x : ℝ => (h + (q₀ + M) * a) - (q₀ + M) * x) := by ext x; ring
    have hint_lin : IntervalIntegrable (fun x : ℝ => (q₀ + M) * x) volume a xs :=
      (continuous_id.const_mul (q₀ + M)).intervalIntegrable a xs
    rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const hint_lin,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_id, smul_eq_mul]
    ring
  have heval2 : ∫ x in xs..b, (q₀ * (b - x)) = q₀ * (b - xs) ^ 2 / 2 := by
    have hfun : (fun x : ℝ => q₀ * (b - x)) = (fun x : ℝ => q₀ * b - q₀ * x) := by ext x; ring
    have hint_lin : IntervalIntegrable (fun x : ℝ => q₀ * x) volume xs b :=
      (continuous_id.const_mul q₀).intervalIntegrable xs b
    rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const hint_lin,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_id, smul_eq_mul]
    ring
  have hsum : M * ((h * (xs - a) - (q₀ + M) * (xs - a) ^ 2 / 2) + q₀ * (b - xs) ^ 2 / 2) =
      (h ^ 2 - 2 * r * t * h + r * (r + 1) * t ^ 2) / 2 := by
    have hM0 : M ≠ 0 := ne_of_gt hM
    simp only [hxs_def, r, t]
    field_simp [hM0]
    ring
  nlinarith

/-- Per-Arc Master Integral Bound: for ANY continuous `F` on `[a, b]` satisfying
Bilipschitz Condition A with `q₀ ∈ [2M, 3M]`,
`M * ∫ a..b, |F x| - (1/5) * M * (b - a) ≥ Psi (F a) + Psi (-F b)`. -/
lemma integral_bilipschitz_abs {M q₀ a b : ℝ} (hM : 0 < M) (hq2 : 2 * M ≤ q₀)
    (hq3 : q₀ ≤ 3 * M) (hab : a ≤ b)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Icc a b))
    (hbilip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      q₀ * (y - x) ≤ F x - F y ∧ F x - F y ≤ (q₀ + M) * (y - x)) :
    Psi (F a) + Psi (-F b) ≤ M * (∫ x in a..b, |F x|) - (1 / 5 : ℝ) * M * (b - a) := by
  have hr2 : 2 ≤ q₀ / M := by rw [le_div_iff₀ hM]; linarith
  have hr3 : q₀ / M ≤ 3 := by rw [div_le_iff₀ hM]; linarith
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hnonneg_case : ∀ (G : ℝ → ℝ), ContinuousOn G (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
        q₀ * (y - x) ≤ G x - G y ∧ G x - G y ≤ (q₀ + M) * (y - x)) →
      0 ≤ G b →
      Psi (G a) + Psi (-G b) ≤ M * (∫ x in a..b, |G x|) - (1 / 5 : ℝ) * M * (b - a) := by
    intro G hGc hGb hG0
    have hG_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ G x := by
      intro x hx
      have h1 := (hGb x hx b ⟨hab, le_rfl⟩ hx.2).1
      nlinarith [hx.2]
    have habs_eq : ∫ x in a..b, |G x| = ∫ x in a..b, G x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact abs_of_nonneg (hG_nonneg x hx)
    rw [habs_eq]
    have hGt_cont : ContinuousOn (fun x => G x - G b) (Set.Icc a b) :=
      hGc.sub continuousOn_const
    have hGt_bilip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
        q₀ * (y - x) ≤ (G x - G b) - (G y - G b) ∧
        (G x - G b) - (G y - G b) ≤ (q₀ + M) * (y - x) := by
      intro x hx y hy hxy
      simpa using hGb x hx y hy hxy
    have hzero := integral_bilipschitz_zero hM hab hGt_cont hGt_bilip (sub_self (G b))
    have hint_split : ∫ x in a..b, G x = (∫ x in a..b, (G x - G b)) + G b * (b - a) := by
      have h1 := intervalIntegral.integral_sub (hGc.intervalIntegrable_of_Icc hab)
          (intervalIntegrable_const (μ := volume) (a := a) (b := b) (c := G b))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hbounds := hGb a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
    have hl : (q₀ / M) * (M * (b - a)) ≤ G a - G b := by
      have heq : (q₀ / M) * (M * (b - a)) = q₀ * (b - a) := by field_simp [hM0]
      linarith [hbounds.1]
    have hu : G a - G b ≤ (q₀ / M + 1) * (M * (b - a)) := by
      have heq : (q₀ / M + 1) * (M * (b - a)) = (q₀ + M) * (b - a) := by field_simp [hM0]
      linarith [hbounds.2]
    have hq := quad_bound_shift (q₀ / M) (G b) (M * (b - a)) (G a - G b) hr2 hr3 hG0
      (mul_nonneg (le_of_lt hM) (sub_nonneg.mpr hab)) hl hu
    have hadd : G b + (G a - G b) = G a := by ring
    rw [hadd] at hq
    rw [hint_split]
    linarith
  by_cases hFb0 : 0 ≤ F b
  · exact hnonneg_case F hcont hbilip hFb0
  · push Not at hFb0
    by_cases hFa0 : F a ≤ 0
    · set G : ℝ → ℝ := fun x => -F (a + b - x) with hG_def
      have hmap : Set.MapsTo (fun x => a + b - x) (Set.Icc a b) (Set.Icc a b) := by
        intro x hx; constructor <;> linarith [hx.1, hx.2]
      have hGc : ContinuousOn G (Set.Icc a b) :=
        (hcont.comp (continuous_const.sub continuous_id).continuousOn hmap).neg
      have hGb : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
          q₀ * (y - x) ≤ G x - G y ∧ G x - G y ≤ (q₀ + M) * (y - x) := by
        intro x hx y hy hxy
        have h1 := hbilip (a + b - y) (hmap hy) (a + b - x) (hmap hx) (by linarith)
        have heq1 : G x - G y = F (a + b - y) - F (a + b - x) := by simp [hG_def]; ring
        have heq2 : (a + b - x) - (a + b - y) = y - x := by ring
        rw [heq1, ← heq2]; exact h1
      have hGb_val : G b = -F a := by simp [hG_def]
      have hGa_val : G a = -F b := by simp [hG_def]
      have hres := hnonneg_case G hGc hGb (by linarith)
      have hint_eq : ∫ x in a..b, |G x| = ∫ x in a..b, |F x| := by
        have h1 : (fun x => |G x|) = (fun x => |F (a + b - x)|) := by
          ext x; simp [hG_def, abs_neg]
        rw [h1, intervalIntegral.integral_comp_sub_left (fun x => |F x|) (a + b)]
        simp
      rw [hint_eq, hGa_val, hGb_val, neg_neg, add_comm] at hres
      exact hres
    · push Not at hFa0
      have h0mem : (0 : ℝ) ∈ Set.Icc (F b) (F a) := ⟨le_of_lt hFb0, le_of_lt hFa0⟩
      obtain ⟨z, hz, hFz⟩ := intermediate_value_Icc' hab hcont h0mem
      have hint1 : IntervalIntegrable (fun x => |F x|) volume a z :=
        (hcont.abs.mono (Set.Icc_subset_Icc le_rfl hz.2)).intervalIntegrable_of_Icc hz.1
      have hint2 : IntervalIntegrable (fun x => |F x|) volume z b :=
        (hcont.abs.mono (Set.Icc_subset_Icc hz.1 le_rfl)).intervalIntegrable_of_Icc hz.2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hF_left_nn : ∀ x ∈ Set.Icc a z, 0 ≤ F x := by
        intro x hx
        have h1 := (hbilip x ⟨hx.1, le_trans hx.2 hz.2⟩ z hz hx.2).1
        rw [hFz, sub_zero] at h1
        nlinarith [hx.2]
      have habs1 : ∫ x in a..z, |F x| = ∫ x in a..z, F x := by
        apply intervalIntegral.integral_congr
        intro x hx; rw [Set.uIcc_of_le hz.1] at hx
        exact abs_of_nonneg (hF_left_nn x hx)
      have hzero1 := integral_bilipschitz_zero hM hz.1
        (hcont.mono (Set.Icc_subset_Icc le_rfl hz.2))
        (fun x hx y hy hxy => hbilip x ⟨hx.1, le_trans hx.2 hz.2⟩ y ⟨hy.1, le_trans hy.2 hz.2⟩ hxy)
        hFz
      have hbd1 := hbilip a ⟨le_rfl, hab⟩ z hz hz.1
      rw [hFz, sub_zero] at hbd1
      have hl1 : (q₀ / M) * (M * (z - a)) ≤ F a := by
        have heq : (q₀ / M) * (M * (z - a)) = q₀ * (z - a) := by field_simp [hM0]
        linarith [hbd1.1]
      have hu1 : F a ≤ (q₀ / M + 1) * (M * (z - a)) := by
        have heq : (q₀ / M + 1) * (M * (z - a)) = (q₀ + M) * (z - a) := by field_simp [hM0]
        linarith [hbd1.2]
      have hq1 := quad_bound_pos (q₀ / M) (M * (z - a)) (F a) hr2 hr3
        (mul_nonneg (le_of_lt hM) (sub_nonneg.mpr hz.1)) hl1 hu1
      set G : ℝ → ℝ := fun x => -F (z + b - x) with hG_def
      have hmap : Set.MapsTo (fun x => z + b - x) (Set.Icc z b) (Set.Icc z b) := by
        intro x hx; constructor <;> linarith [hx.1, hx.2]
      have hGc : ContinuousOn G (Set.Icc z b) :=
        ((hcont.mono (Set.Icc_subset_Icc hz.1 le_rfl)).comp
          (continuous_const.sub continuous_id).continuousOn hmap).neg
      have hGb : ∀ x ∈ Set.Icc z b, ∀ y ∈ Set.Icc z b, x ≤ y →
          q₀ * (y - x) ≤ G x - G y ∧ G x - G y ≤ (q₀ + M) * (y - x) := by
        intro x hx y hy hxy
        have h1 := hbilip (z + b - y) ⟨le_trans hz.1 (hmap hy).1, (hmap hy).2⟩
          (z + b - x) ⟨le_trans hz.1 (hmap hx).1, (hmap hx).2⟩ (by linarith)
        have heq1 : G x - G y = F (z + b - y) - F (z + b - x) := by simp [hG_def]; ring
        have heq2 : (z + b - x) - (z + b - y) = y - x := by ring
        rw [heq1, ← heq2]; exact h1
      have hGb0 : G b = 0 := by simp [hG_def, hFz]
      have hGz : G z = -F b := by simp [hG_def]
      have hG_nn : ∀ x ∈ Set.Icc z b, 0 ≤ G x := by
        intro x hx
        have h1 := (hGb x hx b ⟨hz.2, le_rfl⟩ hx.2).1
        rw [hGb0, sub_zero] at h1
        nlinarith [hx.2]
      have habs2 : ∫ x in z..b, |F x| = ∫ x in z..b, G x := by
        have h1 : ∫ x in z..b, |F x| = ∫ x in z..b, |G x| := by
          have h2 : (fun x => |G x|) = (fun x => |F (z + b - x)|) := by
            ext x; simp [hG_def, abs_neg]
          rw [h2, intervalIntegral.integral_comp_sub_left (fun x => |F x|) (z + b)]
          simp
        rw [h1]
        apply intervalIntegral.integral_congr
        intro x hx; rw [Set.uIcc_of_le hz.2] at hx
        exact abs_of_nonneg (hG_nn x hx)
      have hzero2 := integral_bilipschitz_zero hM hz.2 hGc hGb hGb0
      rw [hGz] at hzero2
      have hbd2 := hGb z ⟨le_rfl, hz.2⟩ b ⟨hz.2, le_rfl⟩ hz.2
      rw [hGz, hGb0, sub_zero] at hbd2
      have hl2 : (q₀ / M) * (M * (b - z)) ≤ -F b := by
        have heq : (q₀ / M) * (M * (b - z)) = q₀ * (b - z) := by field_simp [hM0]
        linarith [hbd2.1]
      have hu2 : -F b ≤ (q₀ / M + 1) * (M * (b - z)) := by
        have heq : (q₀ / M + 1) * (M * (b - z)) = (q₀ + M) * (b - z) := by field_simp [hM0]
        linarith [hbd2.2]
      have hq2' := quad_bound_pos (q₀ / M) (M * (b - z)) (-F b) hr2 hr3
        (mul_nonneg (le_of_lt hM) (sub_nonneg.mpr hz.2)) hl2 hu2
      rw [habs1, habs2]
      linarith

/-! ## Section 5: Bilipschitz Condition A for `max - max` and `min - min` of Affine Functions -/

/-- Helper: if `F` satisfies Bilipschitz Condition A on each adjacent subinterval `[s_i, s_{i+1}]`
of a strictly increasing list `s`, then the same holds on all of `[s.head, s.getLast]`. -/
private lemma bilipschitz_of_partition {q₀ M : ℝ} {F : ℝ → ℝ}
    (s : List ℝ) (hs_ne : s ≠ []) (hs_sorted : s.Pairwise (· < ·))
    (hstep : ∀ i : ℕ, (hi : i + 1 < s.length) →
      ∀ x ∈ Set.Icc s[i] s[i + 1], ∀ y ∈ Set.Icc s[i] s[i + 1], x ≤ y →
        q₀ * (y - x) ≤ F x - F y ∧ F x - F y ≤ (q₀ + M) * (y - x)) :
    ∀ x ∈ Set.Icc (s.head hs_ne) (s.getLast hs_ne),
      ∀ y ∈ Set.Icc (s.head hs_ne) (s.getLast hs_ne), x ≤ y →
        q₀ * (y - x) ≤ F x - F y ∧ F x - F y ≤ (q₀ + M) * (y - x) := by
  induction s with
  | nil => exact absurd rfl hs_ne
  | cons a tail ih =>
    cases tail with
    | nil =>
      intro x hx y hy _
      simp only [List.head_cons, List.getLast_singleton] at hx hy
      have hx' : x = a := le_antisymm hx.2 hx.1
      have hy' : y = a := le_antisymm hy.2 hy.1
      subst hx'; subst hy'; simp
    | cons b rest =>
      have htail_ne : b :: rest ≠ [] := List.cons_ne_nil _ _
      have htail_sorted : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hs_sorted).2
      have hab : a < b := (List.pairwise_cons.mp hs_sorted).1 b (List.mem_cons_self ..)
      have hstep_tail : ∀ i : ℕ, (hi : i + 1 < (b :: rest).length) →
          ∀ x ∈ Set.Icc (b :: rest)[i] (b :: rest)[i + 1],
            ∀ y ∈ Set.Icc (b :: rest)[i] (b :: rest)[i + 1], x ≤ y →
              q₀ * (y - x) ≤ F x - F y ∧ F x - F y ≤ (q₀ + M) * (y - x) := by
        intro i hi
        exact hstep (i + 1) (by simpa using hi)
      have hih := ih htail_ne htail_sorted hstep_tail
      have hfirst := hstep 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfirst
      simp only [List.head_cons, List.getLast_cons htail_ne] at hih ⊢
      have hbl : b ≤ (b :: rest).getLast htail_ne := by
        cases rest with
        | nil => simp
        | cons c rest' =>
          have hmem : (b :: c :: rest').getLast htail_ne ∈ c :: rest' := by
            rw [List.getLast_cons (List.cons_ne_nil _ _)]
            exact List.getLast_mem _
          exact le_of_lt ((List.pairwise_cons.mp htail_sorted).1 _ hmem)
      intro x hx y hy hxy
      by_cases hyb : y ≤ b
      · exact hfirst x ⟨hx.1, le_trans hxy hyb⟩ y ⟨le_trans hx.1 hxy, hyb⟩ hxy
      · push Not at hyb
        by_cases hxb : b ≤ x
        · exact hih x ⟨hxb, le_trans hxy hy.2⟩ y ⟨le_of_lt hyb, hy.2⟩ hxy
        · push Not at hxb
          have h1 := hfirst x ⟨hx.1, le_of_lt hxb⟩ b ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hxb)
          have h2 := hih b ⟨le_rfl, hbl⟩ y ⟨le_of_lt hyb, hy.2⟩ (le_of_lt hyb)
          constructor <;> linarith

/-- Key monotonicity of maximizers of `k ↦ c k - k * x`. -/
private lemma affine_max_index_antitone {A : Finset ℕ} (c : ℕ → ℝ) {x y : ℝ} (hxy : x < y)
    {k k' : ℕ} (hk : k ∈ A) (hk' : k' ∈ A)
    (hx : ∀ j ∈ A, c j - (j : ℝ) * x ≤ c k - (k : ℝ) * x)
    (hy : ∀ j ∈ A, c j - (j : ℝ) * y ≤ c k' - (k' : ℝ) * y) :
    k' ≤ k := by
  have h1 := hx k' hk'
  have h2 := hy k hk
  have h3 : ((k' : ℝ) - (k : ℝ)) * (y - x) ≤ 0 := by linarith
  have h4 : (k' : ℝ) ≤ (k : ℝ) := by nlinarith
  exact_mod_cast h4

/-- Bilipschitz Condition A for `F x = max_{k ∈ [3M+1, 4M]} (c k - k x) - max_{k ∈ [1, M]} (c k - k x)`. -/
lemma max_sub_max_bilipschitz (M : ℕ) (hM : 1 ≤ M) (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    let A₀ := Finset.Icc 1 M
    let A₂ := Finset.Icc (3 * M + 1) (4 * M)
    have hA₀ : A₀.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    have hA₂ : A₂.Nonempty := ⟨3 * M + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    let F : ℝ → ℝ := fun x =>
      A₂.sup' hA₂ (fun k => c k - (k : ℝ) * x) - A₀.sup' hA₀ (fun k => c k - (k : ℝ) * x)
    ∃ q₀ : ℝ, 2 * (M : ℝ) ≤ q₀ ∧ q₀ ≤ 3 * (M : ℝ) ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
        q₀ * (y - x) ≤ F x - F y ∧ F x - F y ≤ (q₀ + (M : ℝ)) * (y - x) := by
  intro A₀ A₂ hA₀ hA₂ F
  by_cases heq : a = b
  · subst heq
    refine ⟨2 * (M : ℝ), le_rfl, by linarith, ?_⟩
    intro x hx y hy _
    have hx' : x = a := le_antisymm hx.2 hx.1
    have hy' : y = a := le_antisymm hy.2 hy.1
    subst hx'; subst hy'; simp
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  let U := A₀ ∪ A₂
  let inters : Finset ℝ :=
    ((U ×ˢ U).filter (fun p => p.1 ≠ p.2)).image
      (fun p => (c p.1 - c p.2) / ((p.1 : ℝ) - (p.2 : ℝ)))
  let pts : Finset ℝ := (inters.filter (fun z => a < z ∧ z < b)) ∪ {a, b}
  let s : List ℝ := pts.sort (· ≤ ·)
  have hpts_ne : pts.Nonempty := ⟨a, Finset.mem_union_right _ (by simp)⟩
  have hs_ne : s ≠ [] := by
    intro h
    have hcard : pts.card = 0 := by
      rw [← Finset.length_sort (s := pts) (r := (· ≤ ·))]
      change s.length = 0
      rw [h]; rfl
    exact Finset.card_ne_zero.mpr hpts_ne hcard
  have hs_sorted_le : s.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
  have hs_nodup : s.Nodup := Finset.sort_nodup pts (· ≤ ·)
  have hs_sorted : s.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hs_sorted_le ⊢
    intro i j hi hj hij
    have hle := hs_sorted_le i j hi hj hij
    have hne : s[i] ≠ s[j] := fun heq => absurd (hs_nodup.getElem_inj_iff.mp heq) (ne_of_lt hij)
    exact lt_of_le_of_ne hle hne
  have hpts_bounds : ∀ z ∈ pts, a ≤ z ∧ z ≤ b := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · have := (Finset.mem_filter.mp h1).2
      exact ⟨le_of_lt this.1, le_of_lt this.2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hab, le_rfl⟩
  have ha_mem_s : a ∈ s := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ (by simp))
  have hb_mem_s : b ∈ s := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ (by simp))
  have hs_head : s.head hs_ne = a := by
    apply le_antisymm
    · obtain ⟨i, hi, hsi⟩ := List.getElem_of_mem ha_mem_s
      rw [List.head_eq_getElem_zero hs_ne, ← hsi]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hs_sorted) 0 i (List.length_pos_of_ne_nil hs_ne) hi hpos)
    · exact (hpts_bounds _ ((Finset.mem_sort (· ≤ ·)).mp (List.head_mem hs_ne))).1
  have hs_last : s.getLast hs_ne = b := by
    apply le_antisymm
    · exact (hpts_bounds _ ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hs_ne))).2
    · obtain ⟨i, hi, hsi⟩ := List.getElem_of_mem hb_mem_s
      rw [List.getLast_eq_getElem hs_ne, ← hsi]
      by_cases hij : i = s.length - 1
      · subst hij; exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hs_sorted) i (s.length - 1) hi _ (by omega))
  have hs_len : 2 ≤ s.length := by
    by_contra h
    push Not at h
    have h1 : s.length = 1 := by have := List.length_pos_of_ne_nil hs_ne; omega
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h1
    have hha : z = a := by simpa [hz] using hs_head
    have hhb : z = b := by simpa [hz] using hs_last
    linarith
  let n := s.length - 1
  have hn_pos : 0 < n := by omega
  let mid : Fin n → ℝ := fun i => (s[i.1]'(by omega) + s[i.1 + 1]'(by omega)) / 2
  have hmid_lt : ∀ i : Fin n, s[i.1]'(by omega) < mid i ∧ mid i < s[i.1 + 1]'(by omega) := by
    intro i
    have hlt : s[i.1]'(by omega) < s[i.1 + 1]'(by omega) :=
      (List.pairwise_iff_getElem.mp hs_sorted) i.1 (i.1 + 1) (by omega) (by omega) (Nat.lt_succ_self _)
    constructor <;> simp only [mid] <;> linarith
  have hmid_mono : ∀ i j : Fin n, i < j → mid i < mid j := by
    intro i j hij
    have h1 := (hmid_lt i).2
    have h2 := (hmid_lt j).1
    have h3 : s[i.1 + 1]'(by omega) ≤ s[j.1]'(by omega) := by
      by_cases he : i.1 + 1 = j.1
      · simp [he]
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hs_sorted) (i.1 + 1) j.1 (by omega) (by omega) (by omega))
    linarith
  have hex2 : ∀ i : Fin n, ∃ k ∈ A₂, ∀ j ∈ A₂,
      c j - (j : ℝ) * mid i ≤ c k - (k : ℝ) * mid i := by
    intro i
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hA₂ (fun k => c k - (k : ℝ) * mid i)
    refine ⟨k, hk, fun j hj => ?_⟩
    rw [← hmax]; exact Finset.le_sup' (fun k => c k - (k : ℝ) * mid i) hj
  have hex0 : ∀ i : Fin n, ∃ k ∈ A₀, ∀ j ∈ A₀,
      c j - (j : ℝ) * mid i ≤ c k - (k : ℝ) * mid i := by
    intro i
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hA₀ (fun k => c k - (k : ℝ) * mid i)
    refine ⟨k, hk, fun j hj => ?_⟩
    rw [← hmax]; exact Finset.le_sup' (fun k => c k - (k : ℝ) * mid i) hj
  choose k2 hk2_mem hk2_max using hex2
  choose k0 hk0_mem hk0_max using hex0
  have hconst_max : ∀ (A : Finset ℕ) (hAU : A ⊆ U) (i : Fin n) (k : ℕ) (_hk : k ∈ A)
      (hkm : ∀ j ∈ A, c j - (j : ℝ) * mid i ≤ c k - (k : ℝ) * mid i)
      (x : ℝ) (hx : x ∈ Set.Icc (s[i.1]'(by omega)) (s[i.1 + 1]'(by omega))),
      ∀ j ∈ A, c j - (j : ℝ) * x ≤ c k - (k : ℝ) * x := by
    intro A hAU i k hk hkm x hx j hj
    by_contra hgt
    push Not at hgt
    have hkj : k ≠ j := by intro heq; subst heq; linarith
    have hkj_r : (k : ℝ) - (j : ℝ) ≠ 0 := by
      intro heq; exact hkj (Nat.cast_injective (sub_eq_zero.mp heq))
    set z := (c k - c j) / ((k : ℝ) - (j : ℝ))
    have hzm := hkm j hj
    have hz_in : s[i.1]'(by omega) < z ∧ z < s[i.1 + 1]'(by omega) := by
      have hm_lt := hmid_lt i
      have hcz : c k - c j = ((k : ℝ) - (j : ℝ)) * z := (mul_div_cancel₀ _ hkj_r).symm
      have hfm : 0 ≤ ((k : ℝ) - (j : ℝ)) * (z - mid i) := by linarith
      have hfx : ((k : ℝ) - (j : ℝ)) * (z - x) < 0 := by linarith
      rcases lt_or_gt_of_ne hkj_r with hneg | hpos
      · have hz1 : z ≤ mid i := by nlinarith
        have hz2 : x < z := by nlinarith
        exact ⟨lt_of_le_of_lt hx.1 hz2, lt_of_le_of_lt hz1 hm_lt.2⟩
      · have hz1 : mid i ≤ z := by nlinarith
        have hz2 : z < x := by nlinarith
        exact ⟨lt_of_lt_of_le hm_lt.1 hz1, lt_of_lt_of_le hz2 hx.2⟩
    have hsi_ge : a ≤ s[i.1]'(by omega) := (hpts_bounds _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
    have hsi1_le : s[i.1 + 1]'(by omega) ≤ b := (hpts_bounds _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    have hz_pts : z ∈ pts := by
      apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨?_, lt_of_le_of_lt hsi_ge hz_in.1, lt_of_lt_of_le hz_in.2 hsi1_le⟩
      exact Finset.mem_image.mpr ⟨(k, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAU hk, hAU hj⟩, hkj⟩, rfl⟩
    have hz_s : z ∈ s := (Finset.mem_sort (· ≤ ·)).mpr hz_pts
    obtain ⟨idx, hidx, hzs⟩ := List.getElem_of_mem hz_s
    rw [← hzs] at hz_in
    by_cases hle : idx ≤ i.1
    · have : s[idx] ≤ s[i.1]'(by omega) := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hs_sorted) idx i.1 hidx (by omega) hlt)
      linarith [hz_in.1]
    · have hge : i.1 + 1 ≤ idx := by omega
      have : s[i.1 + 1]'(by omega) ≤ s[idx] := by
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hs_sorted) (i.1 + 1) idx (by omega) hidx hlt)
      linarith [hz_in.2]
  let p : Fin n → ℝ := fun i => (k2 i : ℝ) - (k0 i : ℝ)
  have hp_bounds : ∀ i : Fin n, 2 * (M : ℝ) ≤ p i ∧ p i ≤ 4 * (M : ℝ) := by
    intro i
    have h2 := Finset.mem_Icc.mp (hk2_mem i)
    have h0 := Finset.mem_Icc.mp (hk0_mem i)
    have h2_lo : (3 * M + 1 : ℝ) ≤ (k2 i : ℝ) := by exact_mod_cast h2.1
    have h2_hi : (k2 i : ℝ) ≤ (4 * M : ℝ) := by exact_mod_cast h2.2
    have h0_lo : (1 : ℝ) ≤ (k0 i : ℝ) := by exact_mod_cast h0.1
    have h0_hi : (k0 i : ℝ) ≤ (M : ℝ) := by exact_mod_cast h0.2
    simp only [p]; constructor <;> linarith
  have hp_diff : ∀ i j : Fin n, p i - p j ≤ (M : ℝ) := by
    intro i j
    have h2i := Finset.mem_Icc.mp (hk2_mem i)
    have h2j := Finset.mem_Icc.mp (hk2_mem j)
    have h0i := Finset.mem_Icc.mp (hk0_mem i)
    have h0j := Finset.mem_Icc.mp (hk0_mem j)
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hk0_le : k0 j ≤ k0 i := affine_max_index_antitone c (hmid_mono i j hij)
        (hk0_mem i) (hk0_mem j) (hk0_max i) (hk0_max j)
      have h1 : (k2 i : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast h2i.2
      have h2 : 3 * (M : ℝ) + 1 ≤ (k2 j : ℝ) := by exact_mod_cast h2j.1
      have h0_le_r : (k0 j : ℝ) ≤ (k0 i : ℝ) := by exact_mod_cast hk0_le
      simp only [p]; linarith
    · simp only [sub_self]; positivity
    · have hk2_le : k2 i ≤ k2 j := affine_max_index_antitone c (hmid_mono j i hji)
        (hk2_mem j) (hk2_mem i) (hk2_max j) (hk2_max i)
      have h1 : (k0 j : ℝ) ≤ (M : ℝ) := by exact_mod_cast h0j.2
      have h2 : (1 : ℝ) ≤ (k0 i : ℝ) := by exact_mod_cast h0i.1
      have h2_le_r : (k2 i : ℝ) ≤ (k2 j : ℝ) := by exact_mod_cast hk2_le
      simp only [p]; linarith
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let pmin := Finset.univ.inf' hfin_ne p
  let q₀ := min pmin (3 * (M : ℝ))
  have hq2 : 2 * (M : ℝ) ≤ q₀ := by
    apply le_min
    · exact Finset.le_inf' hfin_ne p (fun i _ => (hp_bounds i).1)
    · linarith
  have hq3 : q₀ ≤ 3 * (M : ℝ) := min_le_right _ _
  have hp_in_q : ∀ i : Fin n, q₀ ≤ p i ∧ p i ≤ q₀ + (M : ℝ) := by
    intro i
    constructor
    · exact le_trans (min_le_left _ _) (Finset.inf'_le p (Finset.mem_univ i))
    · rcases le_total pmin (3 * (M : ℝ)) with hpm | hpm
      · have hqeq : q₀ = pmin := min_eq_left hpm
        rw [hqeq]
        obtain ⟨j, _, hjp⟩ := Finset.exists_mem_eq_inf' hfin_ne p
        have hpm_eq : pmin = p j := hjp
        rw [hpm_eq]; linarith [hp_diff i j]
      · have hqeq : q₀ = 3 * (M : ℝ) := min_eq_right hpm
        rw [hqeq]; linarith [(hp_bounds i).2]
  refine ⟨q₀, hq2, hq3, ?_⟩
  have hpart := bilipschitz_of_partition (q₀ := q₀) (M := (M : ℝ)) (F := F) s hs_ne hs_sorted ?_
  · rw [hs_head, hs_last] at hpart; exact hpart
  · intro i hi x hx y hy hxy
    let idx : Fin n := ⟨i, by omega⟩
    have hF_eq : ∀ z ∈ Set.Icc (s[i]'(by omega)) (s[i + 1]'(by omega)),
        F z = (c (k2 idx) - (k2 idx : ℝ) * z) - (c (k0 idx) - (k0 idx : ℝ) * z) := by
      intro z hz
      have hU2 : A₂.sup' hA₂ (fun k => c k - (k : ℝ) * z) = c (k2 idx) - (k2 idx : ℝ) * z := by
        apply le_antisymm
        · exact Finset.sup'_le hA₂ _ (fun j hj => hconst_max A₂ Finset.subset_union_right idx (k2 idx) (hk2_mem idx) (hk2_max idx) z hz j hj)
        · exact Finset.le_sup' (fun k => c k - (k : ℝ) * z) (hk2_mem idx)
      have hU0 : A₀.sup' hA₀ (fun k => c k - (k : ℝ) * z) = c (k0 idx) - (k0 idx : ℝ) * z := by
        apply le_antisymm
        · exact Finset.sup'_le hA₀ _ (fun j hj => hconst_max A₀ Finset.subset_union_left idx (k0 idx) (hk0_mem idx) (hk0_max idx) z hz j hj)
        · exact Finset.le_sup' (fun k => c k - (k : ℝ) * z) (hk0_mem idx)
      simp only [F, hU2, hU0]
    rw [hF_eq x hx, hF_eq y hy]
    have hdiff : ((c (k2 idx) - (k2 idx : ℝ) * x) - (c (k0 idx) - (k0 idx : ℝ) * x)) -
        ((c (k2 idx) - (k2 idx : ℝ) * y) - (c (k0 idx) - (k0 idx : ℝ) * y)) =
        p idx * (y - x) := by simp only [p]; ring
    rw [hdiff]
    have hpi := hp_in_q idx
    have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
    exact ⟨mul_le_mul_of_nonneg_right hpi.1 hyx, mul_le_mul_of_nonneg_right hpi.2 hyx⟩

/-- Bilipschitz Condition A for `G x = min_{k ∈ [3M+1, 4M]} (c k - k x) - min_{k ∈ [1, M]} (c k - k x)`,
deduced in 5 lines from `max_sub_max_bilipschitz` via `G x = -F̃ (-x)`. -/
lemma min_sub_min_bilipschitz (M : ℕ) (hM : 1 ≤ M) (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    let A₀ := Finset.Icc 1 M
    let A₂ := Finset.Icc (3 * M + 1) (4 * M)
    have hA₀ : A₀.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    have hA₂ : A₂.Nonempty := ⟨3 * M + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    let G : ℝ → ℝ := fun x =>
      A₂.inf' hA₂ (fun k => c k - (k : ℝ) * x) - A₀.inf' hA₀ (fun k => c k - (k : ℝ) * x)
    ∃ q₀ : ℝ, 2 * (M : ℝ) ≤ q₀ ∧ q₀ ≤ 3 * (M : ℝ) ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
        q₀ * (y - x) ≤ G x - G y ∧ G x - G y ≤ (q₀ + (M : ℝ)) * (y - x) := by
  intro A₀ A₂ hA₀ hA₂ G
  obtain ⟨q₀, hq2, hq3, hbilip⟩ := max_sub_max_bilipschitz M hM (fun k => -c k) (show -b ≤ -a by linarith)
  refine ⟨q₀, hq2, hq3, ?_⟩
  intro x hx y hy hxy
  have hinf_eq : ∀ (A : Finset ℕ) (hA : A.Nonempty) (z : ℝ),
      A.inf' hA (fun k => c k - (k : ℝ) * z) = -A.sup' hA (fun k => -c k - (k : ℝ) * (-z)) := by
    intro A hA z
    apply le_antisymm
    · rw [le_neg]
      refine Finset.sup'_le hA _ (fun k hk => ?_)
      have h1 : A.inf' hA (fun k => c k - (k : ℝ) * z) ≤ c k - (k : ℝ) * z :=
        Finset.inf'_le (fun k => c k - (k : ℝ) * z) hk
      linarith
    · refine Finset.le_inf' hA _ (fun k hk => ?_)
      have h1 : -c k - (k : ℝ) * (-z) ≤ A.sup' hA (fun k => -c k - (k : ℝ) * (-z)) :=
        Finset.le_sup' (fun k => -c k - (k : ℝ) * (-z)) hk
      linarith
  have h1 := hbilip (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hG_diff : G x - G y =
      (A₂.sup' hA₂ (fun k => -c k - (k : ℝ) * (-y)) - A₀.sup' hA₀ (fun k => -c k - (k : ℝ) * (-y))) -
      (A₂.sup' hA₂ (fun k => -c k - (k : ℝ) * (-x)) - A₀.sup' hA₀ (fun k => -c k - (k : ℝ) * (-x))) := by
    simp only [G, hinf_eq]; ring
  have hxy_eq : (-x) - (-y) = y - x := by ring
  rw [hG_diff, ← hxy_eq]
  exact h1

/-! ## Section 6: One-Step Block Integral Bound (`∫₀¹ |f| ≥ 187/1050` and `∫₀¹ |g| ≥ 187/1050`) -/

/-- Partition point set `{0, 1} ∪ {y_i : 0 ≤ i < 4M}`. -/
noncomputable def blockPts (M : ℕ) (y : ℕ → ℝ) : Finset ℝ :=
  ((Finset.range (4 * M)).image y) ∪ {0, 1}

/-- Sorted partition grid of `[0, 1]` from `blockPts M y`. -/
noncomputable def blockGrid (M : ℕ) (y : ℕ → ℝ) : List ℝ :=
  (blockPts M y).sort (· ≤ ·)

private lemma blockGrid_sorted (M : ℕ) (y : ℕ → ℝ) :
    (blockGrid M y).Pairwise (· < ·) := by
  have hle : (blockGrid M y).Pairwise (· ≤ ·) := Finset.pairwise_sort (blockPts M y) (· ≤ ·)
  have hnd : (blockGrid M y).Nodup := Finset.sort_nodup (blockPts M y) (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij)
    (fun heq => absurd (hnd.getElem_inj_iff.mp heq) (ne_of_lt hij))

private lemma blockGrid_ne_nil (M : ℕ) (y : ℕ → ℝ) : blockGrid M y ≠ [] := by
  intro h
  have hne : (blockPts M y).Nonempty := ⟨0, Finset.mem_union_right _ (by simp)⟩
  have hcard : (blockPts M y).card = 0 := by
    rw [← Finset.length_sort (s := blockPts M y) (r := (· ≤ ·))]
    change (blockGrid M y).length = 0
    rw [h]; rfl
  exact Finset.card_ne_zero.mpr hne hcard

private lemma blockPts_bounds (M : ℕ) (y : ℕ → ℝ) (hy : ∀ i < 4 * M, 0 ≤ y i ∧ y i < 1)
    {z : ℝ} (hz : z ∈ blockPts M y) : (0 : ℝ) ≤ z ∧ z ≤ 1 := by
  rcases Finset.mem_union.mp hz with h1 | h2
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    exact ⟨(hy i (Finset.mem_range.mp hi)).1, le_of_lt (hy i (Finset.mem_range.mp hi)).2⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl <;> norm_num

private lemma blockGrid_getElem_zero (M : ℕ) (y : ℕ → ℝ)
    (hy : ∀ i < 4 * M, 0 ≤ y i ∧ y i < 1) (h0 : 0 < (blockGrid M y).length) :
    (blockGrid M y)[0]'h0 = 0 := by
  apply le_antisymm
  · have hmem : (0 : ℝ) ∈ blockGrid M y :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ (by simp))
    obtain ⟨idx, hidx, hti⟩ := List.getElem_of_mem hmem
    rw [← hti]
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp (blockGrid_sorted M y)) 0 idx h0 hidx hpos)
  · exact (blockPts_bounds M y hy ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0))).1

private lemma blockGrid_getElem_last (M : ℕ) (y : ℕ → ℝ)
    (hy : ∀ i < 4 * M, 0 ≤ y i ∧ y i < 1)
    (hlast : (blockGrid M y).length - 1 < (blockGrid M y).length) :
    (blockGrid M y)[(blockGrid M y).length - 1]'hlast = 1 := by
  apply le_antisymm
  · exact (blockPts_bounds M y hy ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast))).2
  · have hmem : (1 : ℝ) ∈ blockGrid M y :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ (by simp))
    obtain ⟨idx, hidx, hti⟩ := List.getElem_of_mem hmem
    rw [← hti]
    by_cases he : idx = (blockGrid M y).length - 1
    · subst he; exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp (blockGrid_sorted M y)) idx
        ((blockGrid M y).length - 1) hidx hlast (by omega))

private lemma blockGrid_two_le_length (M : ℕ) (y : ℕ → ℝ)
    (hy : ∀ i < 4 * M, 0 ≤ y i ∧ y i < 1) : 2 ≤ (blockGrid M y).length := by
  have hpos : 0 < (blockGrid M y).length := List.length_pos_of_ne_nil (blockGrid_ne_nil M y)
  by_contra h
  push Not at h
  have hlen1 : (blockGrid M y).length = 1 := by omega
  have h0 := blockGrid_getElem_zero M y hy hpos
  have h1 := blockGrid_getElem_last M y hy (by omega)
  have hidx_eq : (blockGrid M y).length - 1 = 0 := by omega
  have heq : (blockGrid M y)[(blockGrid M y).length - 1]'(by omega) = (blockGrid M y)[0]'hpos := by
    congr 1
  linarith

/-- Continuity of `x ↦ A.sup' hA (fun k => c k - k * x)`. -/
private lemma continuous_finset_sup_affine {A : Finset ℕ} (hA : A.Nonempty) (c : ℕ → ℝ) :
    Continuous (fun x : ℝ => A.sup' hA (fun k => c k - (k : ℝ) * x)) := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]; fun_prop
  | cons a s ha hs ih =>
    have hfun : (fun x : ℝ => (Finset.cons a s ha).sup' (⟨a, Finset.mem_cons_self a s⟩) (fun k => c k - (k : ℝ) * x)) =
        (fun x : ℝ => max (c a - (a : ℝ) * x) (s.sup' hs (fun k => c k - (k : ℝ) * x))) := by
      ext x; exact Finset.sup'_cons hs (fun k => c k - (k : ℝ) * x)
    rw [hfun]
    exact Continuous.max (by fun_prop) ih

/-- Continuity of `x ↦ A.inf' hA (fun k => c k - k * x)`. -/
private lemma continuous_finset_inf_affine {A : Finset ℕ} (hA : A.Nonempty) (c : ℕ → ℝ) :
    Continuous (fun x : ℝ => A.inf' hA (fun k => c k - (k : ℝ) * x)) := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.inf'_singleton]; fun_prop
  | cons a s ha hs ih =>
    have hfun : (fun x : ℝ => (Finset.cons a s ha).inf' (⟨a, Finset.mem_cons_self a s⟩) (fun k => c k - (k : ℝ) * x)) =
        (fun x : ℝ => min (c a - (a : ℝ) * x) (s.inf' hs (fun k => c k - (k : ℝ) * x))) := by
      ext x; exact Finset.inf'_cons hs (fun k => c k - (k : ℝ) * x)
    rw [hfun]
    exact Continuous.min (by fun_prop) ih

/-- Helper: agreeing on the open interval `(a, b)` implies equal interval integrals and transfer
of `IntervalIntegrable` (since endpoints have measure zero). -/
private lemma intervalIntegral_eq_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (heq : Set.EqOn f g (Set.Ioo a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable f volume a b ∧ ∫ x in a..b, f x = ∫ x in a..b, g x := by
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → f x = g x := by
    rw [Set.uIoc_of_le hab]
    have hne : ∀ᵐ x ∂volume, x ≠ b := by simp [ae_iff]
    filter_upwards [hne] with x hxb hx
    exact heq ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hf : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff] at hg ⊢
    exact hg.congr_fun_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (by filter_upwards [hae] with x hx hmem; exact (hx hmem).symm))
  exact ⟨hf, intervalIntegral.integral_congr_ae hae⟩

/-- Master block integral lower bound: given `M ≥ 1` and points `y_0, ..., y_{4M-1} ∈ [0, 1)`,
any function `f` agreeing on each open subinterval of `blockGrid M y` with a continuous Bilipschitz
piece `F r` having jump `≥ m1` at each vertex satisfies `∫₀¹ |f x| dx ≥ 187 / 1050`. -/
private lemma block_integral_lower_bound (M : ℕ) (hM : 1 ≤ M) (y : ℕ → ℝ)
    (hy : ∀ i < 4 * M, 0 ≤ y i ∧ y i < 1)
    (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hF_cont : ∀ r < (blockGrid M y).length - 1, Continuous (F r))
    (hF_eq : ∀ r (hr : r < (blockGrid M y).length - 1),
      Set.EqOn f (F r) (Set.Ioo ((blockGrid M y)[r]'(by omega)) ((blockGrid M y)[r + 1]'(by omega))))
    (hF_bilip : ∀ r (hr : r < (blockGrid M y).length - 1),
      ∃ q₀ : ℝ, 2 * (M : ℝ) ≤ q₀ ∧ q₀ ≤ 3 * (M : ℝ) ∧
        ∀ x ∈ Set.Icc ((blockGrid M y)[r]'(by omega)) ((blockGrid M y)[r + 1]'(by omega)),
        ∀ z ∈ Set.Icc ((blockGrid M y)[r]'(by omega)) ((blockGrid M y)[r + 1]'(by omega)), x ≤ z →
          q₀ * (z - x) ≤ F r x - F r z ∧ F r x - F r z ≤ (q₀ + (M : ℝ)) * (z - x))
    (hF_end : F ((blockGrid M y).length - 2) 1 = 0)
    (hF_jump : ∀ r (hr : r < (blockGrid M y).length - 1) (hr0 : 0 < r),
      (((Finset.Ico M (3 * M)).filter (fun i => y i = (blockGrid M y)[r]'(by omega))).card : ℝ) ≤
        F r ((blockGrid M y)[r]'(by omega)) - F (r - 1) ((blockGrid M y)[r]'(by omega)))
    (hF_zero :
      (((Finset.Ico M (3 * M)).filter (fun i => y i = 0)).card : ℝ) ≤ F 0 0 ∧
      (0 ∉ (Finset.range (4 * M)).image y → F 0 0 = 0)) :
    IntervalIntegrable (fun x => |f x|) volume 0 1 ∧
      (187 / 1050 : ℝ) ≤ ∫ x in (0 : ℝ)..1, |f x| := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set t := blockGrid M y with ht_def
  set K := t.length - 1 with hK_def
  have ht_sorted : t.Pairwise (· < ·) := blockGrid_sorted M y
  have ht_nodup : t.Nodup := Finset.sort_nodup (blockPts M y) (· ≤ ·)
  have ht_len : 2 ≤ t.length := blockGrid_two_le_length M y hy
  have hK_pos : 0 < K := by omega
  have ht0 : t[0]'(by omega) = 0 := blockGrid_getElem_zero M y hy (by rw [← ht_def]; omega)
  have htK : t[K]'(by omega) = 1 := blockGrid_getElem_last M y hy (by rw [← ht_def]; omega)
  have hF_end' : F (K - 1) 1 = 0 := by
    have : K - 1 = t.length - 2 := by omega
    rw [this]; exact hF_end
  let τ : ℕ → ℝ := fun r => if h : r < t.length then t[r] else 1
  have hτ_eq : ∀ r (hr : r < t.length), τ r = t[r] := fun r hr => by simp only [τ, hr, ↓reduceDIte]
  have hτ0 : τ 0 = 0 := by rw [hτ_eq 0 (by omega), ht0]
  have hτK : τ K = 1 := by rw [hτ_eq K (by omega), htK]
  have hpiece : ∀ r (hr : r < K),
      IntervalIntegrable (fun x => |f x|) volume (τ r) (τ (r + 1)) ∧
      ∫ x in τ r..τ (r + 1), |f x| = ∫ x in τ r..τ (r + 1), |F r x| := by
    intro r hr
    rw [hτ_eq r (by omega), hτ_eq (r + 1) (by omega)]
    have hle : t[r]'(by omega) ≤ t[r + 1]'(by omega) :=
      le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r))
    have heq_abs : Set.EqOn (fun x => |f x|) (fun x => |F r x|)
        (Set.Ioo (t[r]'(by omega)) (t[r + 1]'(by omega))) := by
      intro x hx; simp [hF_eq r hr hx]
    exact intervalIntegral_eq_of_eqOn_Ioo hle heq_abs ((hF_cont r hr).abs.intervalIntegrable _ _)
  have hcomb_int : ∀ m ≤ K, IntervalIntegrable (fun x => |f x|) volume (τ 0) (τ m) := by
    intro m hm
    induction m with
    | zero => exact IntervalIntegrable.refl
    | succ m ih =>
      exact (ih (by omega)).trans (hpiece m (by omega)).1
  have hf_int : IntervalIntegrable (fun x => |f x|) volume 0 1 := by
    have := hcomb_int K le_rfl
    rwa [hτ0, hτK] at this
  have hsum_int : ∑ r ∈ Finset.range K, ∫ x in τ r..τ (r + 1), |f x| = ∫ x in (0 : ℝ)..1, |f x| := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => |f x|) (μ := volume)
      (a := τ) (n := K) (fun r hr => (hpiece r hr).1)
    rwa [hτ0, hτK] at h
  have harc : ∀ r ∈ Finset.range K,
      Psi (F r (τ r)) + Psi (-F r (τ (r + 1))) ≤
        (M : ℝ) * (∫ x in τ r..τ (r + 1), |f x|) - (1 / 5 : ℝ) * (M : ℝ) * (τ (r + 1) - τ r) := by
    intro r hr
    have hr' : r < K := Finset.mem_range.mp hr
    rw [(hpiece r hr').2, hτ_eq r (by omega), hτ_eq (r + 1) (by omega)]
    obtain ⟨q₀, hq2, hq3, hbl⟩ := hF_bilip r hr'
    have hle : t[r]'(by omega) ≤ t[r + 1]'(by omega) :=
      le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r))
    exact integral_bilipschitz_abs hM_pos hq2 hq3 hle (hF_cont r hr').continuousOn hbl
  have hsum_arc := Finset.sum_le_sum harc
  have hsum_len : ∑ r ∈ Finset.range K, (τ (r + 1) - τ r) = 1 := by
    rw [Finset.sum_range_sub τ K, hτK, hτ0, sub_zero]
  have hrhs_simp :
      ∑ r ∈ Finset.range K, ((M : ℝ) * (∫ x in τ r..τ (r + 1), |f x|) - (1 / 5 : ℝ) * (M : ℝ) * (τ (r + 1) - τ r)) =
      (M : ℝ) * (∫ x in (0 : ℝ)..1, |f x|) - (1 / 5 : ℝ) * (M : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_int, hsum_len, mul_one]
  rw [hrhs_simp] at hsum_arc
  let prev : ℕ → ℕ := fun r => if r = 0 then K - 1 else r - 1
  have hsum_cyc :
      ∑ r ∈ Finset.range K, Psi (-F r (τ (r + 1))) =
      ∑ r ∈ Finset.range K, Psi (-F (prev r) (τ (prev r + 1))) := by
    refine Finset.sum_bij (fun r _ => if r + 1 < K then r + 1 else 0) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      split_ifs <;> exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := Finset.mem_range.mp hr₁
      have h2 := Finset.mem_range.mp hr₂
      split_ifs at heq <;> omega
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      refine ⟨prev r, Finset.mem_range.mpr (by simp only [prev]; split_ifs <;> omega), ?_⟩
      simp only [prev]; split_ifs <;> omega
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      by_cases h : r + 1 < K
      · simp only [h, ↓reduceIte, prev, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
      · have hr_eq : r = K - 1 := by omega
        have hp0 : prev 0 = K - 1 := rfl
        simp only [h, ↓reduceIte]
        rw [hp0, hr_eq]
  have hlhs_cyc :
      ∑ r ∈ Finset.range K, (Psi (F r (τ r)) + Psi (-F r (τ (r + 1)))) =
      ∑ r ∈ Finset.range K, (Psi (F r (τ r)) + Psi (-F (prev r) (τ (prev r + 1)))) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_cyc]
  rw [hlhs_cyc] at hsum_arc
  let A1 : Finset ℕ := Finset.Ico M (3 * M)
  let A02 : Finset ℕ := (Finset.range M) ∪ (Finset.Ico (3 * M) (4 * M))
  let m1 : ℝ → ℕ := fun z => (A1.filter (fun i => y i = z)).card
  let m02 : ℝ → ℕ := fun z => (A02.filter (fun i => y i = z)).card
  have hvertex : ∀ r ∈ Finset.range K,
      (19 / 2100 : ℝ) * (m1 (τ r) : ℝ) - (1 / 50 : ℝ) * (m02 (τ r) : ℝ) ≤
        Psi (F r (τ r)) + Psi (-F (prev r) (τ (prev r + 1))) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hjump_ge : (m1 (τ r) : ℝ) ≤ F r (τ r) + (-F (prev r) (τ (prev r + 1))) := by
      by_cases hr0 : r = 0
      · subst hr0
        have hp0 : prev 0 = K - 1 := rfl
        rw [hp0, show K - 1 + 1 = K by omega, hτK, hτ0, hF_end', neg_zero, add_zero]
        exact hF_zero.1
      · have hp : prev r = r - 1 := by simp [prev, hr0]
        rw [hp, show r - 1 + 1 = r by omega, hτ_eq r (by omega)]
        have hj := hF_jump r hr' (by omega)
        linarith
    by_cases hm1 : 1 ≤ m1 (τ r)
    · have hm1_r : (1 : ℝ) ≤ (m1 (τ r) : ℝ) := by exact_mod_cast hm1
      have hge1 : 1 ≤ F r (τ r) + (-F (prev r) (τ (prev r + 1))) := le_trans hm1_r hjump_ge
      have hp1 := Psi_pair_ge_one (F r (τ r)) (-F (prev r) (τ (prev r + 1))) hge1
      have hm02_nn : (0 : ℝ) ≤ (m02 (τ r) : ℝ) := Nat.cast_nonneg _
      linarith
    · have hm1_0 : m1 (τ r) = 0 := by omega
      rw [hm1_0, Nat.cast_zero, mul_zero, zero_sub]
      by_cases hm02 : 1 ≤ m02 (τ r)
      · have hm02_r : (1 : ℝ) ≤ (m02 (τ r) : ℝ) := by exact_mod_cast hm02
        have hge0 : 0 ≤ F r (τ r) + (-F (prev r) (τ (prev r + 1))) := by
          rw [hm1_0, Nat.cast_zero] at hjump_ge; exact hjump_ge
        have hp0 := Psi_pair_nonneg (F r (τ r)) (-F (prev r) (τ (prev r + 1))) hge0
        linarith
      · have hm02_0 : m02 (τ r) = 0 := by omega
        rw [hm02_0, Nat.cast_zero, mul_zero, neg_zero]
        have hnot_im : τ r ∉ (Finset.range (4 * M)).image y := by
          intro hmem
          obtain ⟨i, hi, hyi⟩ := Finset.mem_image.mp hmem
          have hi4 : i < 4 * M := Finset.mem_range.mp hi
          by_cases hi1 : M ≤ i ∧ i < 3 * M
          · have : i ∈ A1.filter (fun j => y j = τ r) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi1, hyi⟩
            have hpos := Finset.card_pos.mpr ⟨i, this⟩
            simp only [m1] at hm1_0; omega
          · have : i ∈ A02.filter (fun j => y j = τ r) := by
              refine Finset.mem_filter.mpr ⟨?_, hyi⟩
              simp only [A02, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
              omega
            have hpos := Finset.card_pos.mpr ⟨i, this⟩
            simp only [m02] at hm02_0; omega
        have hr0 : r = 0 := by
          have hmem_pts : τ r ∈ blockPts M y := by
            rw [hτ_eq r (by omega)]
            exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
          rcases Finset.mem_union.mp hmem_pts with him | h01
          · exact absurd him hnot_im
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h01
            rcases h01 with h0 | h1
            · by_contra hne
              have hlt : t[0]'(by omega) < t[r]'(by omega) :=
                (List.pairwise_iff_getElem.mp ht_sorted) 0 r (by omega) (by omega) (by omega)
              rw [hτ_eq r (by omega)] at h0
              linarith [ht0]
            · have hlt : t[r]'(by omega) < t[K]'(by omega) :=
                (List.pairwise_iff_getElem.mp ht_sorted) r K (by omega) (by omega) hr'
              rw [hτ_eq r (by omega)] at h1
              linarith [htK]
        subst hr0
        rw [hτ0] at hnot_im ⊢
        have hp0 : prev 0 = K - 1 := rfl
        rw [hp0, show K - 1 + 1 = K by omega, hτK, hF_end', hF_zero.2 hnot_im,
          neg_zero, Psi_zero, add_zero]
  have hτ_inj : Set.InjOn τ (Finset.range K : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < K := Finset.mem_coe.mp hr₁ |> Finset.mem_range.mp
    have h2 : r₂ < K := Finset.mem_coe.mp hr₂ |> Finset.mem_range.mp
    rw [hτ_eq r₁ (by omega), hτ_eq r₂ (by omega)] at heq
    exact ht_nodup.getElem_inj_iff.mp heq
  have hy_in_τ : ∀ i < 4 * M, ∃ r ∈ Finset.range K, y i = τ r := by
    intro i hi
    have hmem_pts : y i ∈ blockPts M y := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    have hmem_t : y i ∈ t := (Finset.mem_sort (· ≤ ·)).mpr hmem_pts
    obtain ⟨r, hr, htr⟩ := List.getElem_of_mem hmem_t
    have hrK : r < K := by
      by_contra hge
      have hr_eq : r = K := by omega
      subst hr_eq
      have h1 : y i < 1 := (hy i hi).2
      linarith [htK, htr]
    exact ⟨r, Finset.mem_range.mpr hrK, by rw [hτ_eq r (by omega)]; exact htr.symm⟩
  have hsum_fiber : ∀ (S : Finset ℕ), (∀ i ∈ S, i < 4 * M) →
      ∑ r ∈ Finset.range K, (S.filter (fun i => y i = τ r)).card = S.card := by
    intro S hS
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun i => y i) (s := S)
      (t := (Finset.range K).image τ) (fun i hi => by
        obtain ⟨r, hr, hyr⟩ := hy_in_τ i (hS i hi)
        exact Finset.mem_image.mpr ⟨r, hr, hyr.symm⟩)
    rw [h1, Finset.sum_image (fun a ha b hb hab => hτ_inj ha hb hab)]
  have hsum_m1 : ∑ r ∈ Finset.range K, m1 (τ r) = 2 * M := by
    have h := hsum_fiber A1 (fun i hi => by have := (Finset.mem_Ico.mp hi).2; omega)
    rw [h]; simp [A1]; omega
  have hsum_m02 : ∑ r ∈ Finset.range K, m02 (τ r) = 2 * M := by
    have h := hsum_fiber A02 (fun i hi => by
      simp only [A02, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi; omega)
    rw [h]
    have hdisj : Disjoint (Finset.range M) (Finset.Ico (3 * M) (4 * M)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have := Finset.mem_range.mp hi1
      have := (Finset.mem_Ico.mp hi2).1
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]
    omega
  have hsum_v := Finset.sum_le_sum hvertex
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_v
  have hm1_cast : ∑ r ∈ Finset.range K, (m1 (τ r) : ℝ) = 2 * (M : ℝ) := by
    have : (∑ r ∈ Finset.range K, (m1 (τ r) : ℝ)) = ((∑ r ∈ Finset.range K, m1 (τ r) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [this, hsum_m1]; push_cast; ring
  have hm02_cast : ∑ r ∈ Finset.range K, (m02 (τ r) : ℝ) = 2 * (M : ℝ) := by
    have : (∑ r ∈ Finset.range K, (m02 (τ r) : ℝ)) = ((∑ r ∈ Finset.range K, m02 (τ r) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [this, hsum_m02]; push_cast; ring
  rw [hm1_cast, hm02_cast] at hsum_v
  have hfinal : (M : ℝ) * (187 / 1050 : ℝ) ≤ (M : ℝ) * ∫ x in (0 : ℝ)..1, |f x| := by linarith
  exact ⟨hf_int, le_of_mul_le_mul_left hfinal hM_pos⟩

/-- Helper: counting points `≤ t_r` vs `< x` on an open partition interval `(t_r, t_{r+1})`. -/
private lemma countLess_eq_countLe_on_Ioo (M : ℕ) (y : ℕ → ℝ)
    {r : ℕ} (hr : r + 1 < (blockGrid M y).length)
    {k : ℕ} (hk : k ≤ 4 * M) {x : ℝ}
    (hx : x ∈ Set.Ioo ((blockGrid M y)[r]'(by omega)) ((blockGrid M y)[r + 1]'(by omega))) :
    countLess y k x = ((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r]'(by omega))).card := by
  unfold countLess
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hik, hyx⟩
    refine ⟨hik, ?_⟩
    by_contra hgt
    push Not at hgt
    have hi4 : i < 4 * M := by omega
    have hmem_pts : y i ∈ blockPts M y := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi4, rfl⟩)
    have hmem_t : y i ∈ blockGrid M y := (Finset.mem_sort (· ≤ ·)).mpr hmem_pts
    obtain ⟨idx, hidx, hti⟩ := List.getElem_of_mem hmem_t
    have ht_sorted := blockGrid_sorted M y
    by_cases hle : idx ≤ r
    · have : (blockGrid M y)[idx] ≤ (blockGrid M y)[r]'(by omega) := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) idx r hidx (by omega) hlt)
      linarith [hti]
    · have hge : r + 1 ≤ idx := by omega
      have : (blockGrid M y)[r + 1]'(by omega) ≤ (blockGrid M y)[idx] := by
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) (r + 1) idx (by omega) hidx hlt)
      linarith [hti, hx.2]
  · rintro ⟨hik, hyle⟩
    exact ⟨hik, lt_of_le_of_lt hyle hx.1⟩

/-- Helper: difference between `countLe (t[r])` and `countLe (t[r-1])` is exact multiplicity at `t[r]`. -/
private lemma countLe_sub_prev (M : ℕ) (y : ℕ → ℝ)
    {r : ℕ} (hr : r < (blockGrid M y).length) (hr0 : 0 < r)
    {k : ℕ} (hk : k ≤ 4 * M) :
    (((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r])).card : ℝ) -
    (((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r - 1]'(by omega))).card : ℝ) =
    (((Finset.range k).filter (fun i => y i = (blockGrid M y)[r])).card : ℝ) := by
  have ht_sorted := blockGrid_sorted M y
  have hlt_prev : (blockGrid M y)[r - 1]'(by omega) < (blockGrid M y)[r] :=
    (List.pairwise_iff_getElem.mp ht_sorted) (r - 1) r (by omega) hr (by omega)
  have hunion : (Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r]) =
      ((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r - 1]'(by omega))) ∪
      ((Finset.range k).filter (fun i => y i = (blockGrid M y)[r])) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨hik, hle⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inr ⟨hik, heq⟩
      · refine Or.inl ⟨hik, ?_⟩
        by_contra hgt
        push Not at hgt
        have hi4 : i < 4 * M := by omega
        have hmem_pts : y i ∈ blockPts M y := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi4, rfl⟩)
        have hmem_t : y i ∈ blockGrid M y := (Finset.mem_sort (· ≤ ·)).mpr hmem_pts
        obtain ⟨idx, hidx, hti⟩ := List.getElem_of_mem hmem_t
        by_cases h1 : idx ≤ r - 1
        · have : (blockGrid M y)[idx] ≤ (blockGrid M y)[r - 1]'(by omega) := by
            rcases eq_or_lt_of_le h1 with rfl | hlt'
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) idx (r - 1) hidx (by omega) hlt')
          linarith [hti]
        · have h2 : r ≤ idx := by omega
          have : (blockGrid M y)[r] ≤ (blockGrid M y)[idx] := by
            rcases eq_or_lt_of_le h2 with rfl | hlt'
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) r idx hr hidx hlt')
          linarith [hti]
    · rintro (⟨hik, hle⟩ | ⟨hik, heq⟩)
      · exact ⟨hik, le_of_lt (lt_of_le_of_lt hle hlt_prev)⟩
      · exact ⟨hik, le_of_eq heq⟩
  have hdisj : Disjoint ((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r - 1]'(by omega)))
      ((Finset.range k).filter (fun i => y i = (blockGrid M y)[r])) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    linarith
  have hcard : ((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r])).card =
      ((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r - 1]'(by omega))).card +
      ((Finset.range k).filter (fun i => y i = (blockGrid M y)[r])).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcast : (((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r])).card : ℝ) =
      (((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r - 1]'(by omega))).card : ℝ) +
      (((Finset.range k).filter (fun i => y i = (blockGrid M y)[r])).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Helper: for any `k ∈ [3M+1, 4M]`, the multiplicity at `z` in `range k` is at least
`m0(z) + m1(z)`, while for any `k ∈ [1, M]` it is at most `m0(z)`. -/
private lemma mult_bounds (M : ℕ) (y : ℕ → ℝ) (z : ℝ) :
    (∀ k ∈ Finset.Icc 1 M,
      ((Finset.range k).filter (fun i => y i = z)).card ≤
      ((Finset.range M).filter (fun i => y i = z)).card) ∧
    (∀ k ∈ Finset.Icc (3 * M + 1) (4 * M),
      ((Finset.range M).filter (fun i => y i = z)).card +
      ((Finset.Ico M (3 * M)).filter (fun i => y i = z)).card ≤
      ((Finset.range k).filter (fun i => y i = z)).card) := by
  constructor
  · intro k hk
    have hkM := (Finset.mem_Icc.mp hk).2
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hkM))
  · intro k hk
    have hk3 := (Finset.mem_Icc.mp hk).1
    have hdisj : Disjoint ((Finset.range M).filter (fun i => y i = z))
        ((Finset.Ico M (3 * M)).filter (fun i => y i = z)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
    rcases hi with ⟨h1, hy1⟩ | ⟨h2, hy2⟩
    · exact ⟨by omega, hy1⟩
    · exact ⟨by omega, hy2⟩

/-- One-Step Integral Bound for `max - max`: `∫₀¹ |max_{A₂} D_k - max_{A₀} D_k| ≥ 187 / 1050`. -/
lemma one_step_max_integral (M : ℕ) (hM : 1 ≤ M) (y : ℕ → ℝ)
    (hy : ∀ i < 4 * M, 0 ≤ y i ∧ y i < 1) :
    let A₀ := Finset.Icc 1 M
    let A₂ := Finset.Icc (3 * M + 1) (4 * M)
    have hA₀ : A₀.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    have hA₂ : A₂.Nonempty := ⟨3 * M + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (187 / 1050 : ℝ) ≤
      ∫ x in (0 : ℝ)..1,
        |A₂.sup' hA₂ (fun k => localDiscrepancy y k x) -
         A₀.sup' hA₀ (fun k => localDiscrepancy y k x)| := by
  intro A₀ A₂ hA₀ hA₂
  have ht_sorted := blockGrid_sorted M y
  have ht_len := blockGrid_two_le_length M y hy
  let c : ℕ → ℕ → ℝ := fun r k =>
    if hr : r < (blockGrid M y).length then
      (((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r])).card : ℝ)
    else 0
  let F : ℕ → ℝ → ℝ := fun r x =>
    A₂.sup' hA₂ (fun k => c r k - (k : ℝ) * x) - A₀.sup' hA₀ (fun k => c r k - (k : ℝ) * x)
  refine (block_integral_lower_bound M hM y hy
    (fun x => A₂.sup' hA₂ (fun k => localDiscrepancy y k x) - A₀.sup' hA₀ (fun k => localDiscrepancy y k x))
    F ?_ ?_ ?_ ?_ ?_ ?_).2
  · intro r _
    exact (continuous_finset_sup_affine hA₂ (c r)).sub (continuous_finset_sup_affine hA₀ (c r))
  · intro r hr x hx
    have h2 : ∀ k ∈ A₂, localDiscrepancy y k x = c r k - (k : ℝ) * x := by
      intro k hk
      have hk4 : k ≤ 4 * M := (Finset.mem_Icc.mp hk).2
      simp only [localDiscrepancy, c, dif_pos (by omega : r < (blockGrid M y).length)]
      rw [countLess_eq_countLe_on_Ioo M y (by omega) hk4 hx]
    have h0 : ∀ k ∈ A₀, localDiscrepancy y k x = c r k - (k : ℝ) * x := by
      intro k hk
      have hk4 : k ≤ 4 * M := by have := (Finset.mem_Icc.mp hk).2; omega
      simp only [localDiscrepancy, c, dif_pos (by omega : r < (blockGrid M y).length)]
      rw [countLess_eq_countLe_on_Ioo M y (by omega) hk4 hx]
    dsimp only [F]
    rw [Finset.sup'_congr hA₂ rfl h2, Finset.sup'_congr hA₀ rfl h0]
  · intro r hr
    have hle : (blockGrid M y)[r]'(by omega) ≤ (blockGrid M y)[r + 1]'(by omega) :=
      le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r))
    exact max_sub_max_bilipschitz M hM (c r) hle
  · have hc_end : ∀ k ≤ 4 * M, c ((blockGrid M y).length - 2) k = (k : ℝ) := by
      intro k hk
      simp only [c, dif_pos (by omega : (blockGrid M y).length - 2 < (blockGrid M y).length)]
      have hfil : (Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[(blockGrid M y).length - 2]'(by omega)) =
          Finset.range k := by
        rw [Finset.filter_eq_self]
        intro i hi
        have hi4 : i < 4 * M := by have := Finset.mem_range.mp hi; omega
        have hmem_t : y i ∈ blockGrid M y := (Finset.mem_sort (· ≤ ·)).mpr
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi4, rfl⟩))
        obtain ⟨idx, hidx, hti⟩ := List.getElem_of_mem hmem_t
        have hlt1 : y i < 1 := (hy i hi4).2
        have hlast1 := blockGrid_getElem_last M y hy (by omega)
        have hidx_le : idx ≤ (blockGrid M y).length - 2 := by
          by_contra hgt
          have heq : idx = (blockGrid M y).length - 1 := by omega
          subst heq; linarith [hlast1, hti]
        rw [← hti]
        rcases eq_or_lt_of_le hidx_le with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) idx ((blockGrid M y).length - 2) hidx (by omega) hlt)
      rw [hfil, Finset.card_range]
    dsimp only [F]
    have h2 : A₂.sup' hA₂ (fun k => c ((blockGrid M y).length - 2) k - (k : ℝ) * 1) = 0 := by
      have : ∀ k ∈ A₂, c ((blockGrid M y).length - 2) k - (k : ℝ) * 1 = 0 := fun k hk => by
        rw [hc_end k (Finset.mem_Icc.mp hk).2]; ring
      rw [Finset.sup'_congr hA₂ rfl this, Finset.sup'_const]
    have h0 : A₀.sup' hA₀ (fun k => c ((blockGrid M y).length - 2) k - (k : ℝ) * 1) = 0 := by
      have : ∀ k ∈ A₀, c ((blockGrid M y).length - 2) k - (k : ℝ) * 1 = 0 := fun k hk => by
        rw [hc_end k (by have := (Finset.mem_Icc.mp hk).2; omega)]; ring
      rw [Finset.sup'_congr hA₀ rfl this, Finset.sup'_const]
    rw [h2, h0, sub_zero]
  · intro r hr hr0
    set z := (blockGrid M y)[r]'(by omega)
    have hmb := mult_bounds M y z
    have h2 : A₂.sup' hA₂ (fun k => c (r - 1) k - (k : ℝ) * z) +
        ((((Finset.range M).filter (fun i => y i = z)).card : ℝ) +
         (((Finset.Ico M (3 * M)).filter (fun i => y i = z)).card : ℝ)) ≤
        A₂.sup' hA₂ (fun k => c r k - (k : ℝ) * z) := by
      obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hA₂ (fun k => c (r - 1) k - (k : ℝ) * z)
      rw [hmax]
      have hk4 : k ≤ 4 * M := (Finset.mem_Icc.mp hk).2
      have hdiff : c r k - c (r - 1) k = (((Finset.range k).filter (fun i => y i = z)).card : ℝ) := by
        simp only [c, dif_pos (by omega : r < (blockGrid M y).length),
          dif_pos (by omega : r - 1 < (blockGrid M y).length)]
        exact countLe_sub_prev M y (by omega) hr0 hk4
      have hle_sup := Finset.le_sup' (fun j => c r j - (j : ℝ) * z) hk
      have hmk : (((Finset.range M).filter (fun i => y i = z)).card : ℝ) +
          (((Finset.Ico M (3 * M)).filter (fun i => y i = z)).card : ℝ) ≤
          (((Finset.range k).filter (fun i => y i = z)).card : ℝ) := by
        exact_mod_cast hmb.2 k hk
      linarith
    have h0 : A₀.sup' hA₀ (fun k => c r k - (k : ℝ) * z) ≤
        A₀.sup' hA₀ (fun k => c (r - 1) k - (k : ℝ) * z) +
        (((Finset.range M).filter (fun i => y i = z)).card : ℝ) := by
      refine Finset.sup'_le hA₀ _ (fun k hk => ?_)
      have hk4 : k ≤ 4 * M := by have := (Finset.mem_Icc.mp hk).2; omega
      have hdiff : c r k - c (r - 1) k = (((Finset.range k).filter (fun i => y i = z)).card : ℝ) := by
        simp only [c, dif_pos (by omega : r < (blockGrid M y).length),
          dif_pos (by omega : r - 1 < (blockGrid M y).length)]
        exact countLe_sub_prev M y (by omega) hr0 hk4
      have hle_sup := Finset.le_sup' (fun j => c (r - 1) j - (j : ℝ) * z) hk
      have hmk : (((Finset.range k).filter (fun i => y i = z)).card : ℝ) ≤
          (((Finset.range M).filter (fun i => y i = z)).card : ℝ) := by
        exact_mod_cast hmb.1 k hk
      linarith
    dsimp only [F]; linarith
  · have hc0 : ∀ k ≤ 4 * M, c 0 k = (((Finset.range k).filter (fun i => y i = 0)).card : ℝ) := by
      intro k hk
      simp only [c, dif_pos (by omega : 0 < (blockGrid M y).length),
        blockGrid_getElem_zero M y hy (by omega)]
      congr 2; ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hik, hle⟩; exact ⟨hik, le_antisymm hle (hy i (by omega)).1⟩
      · rintro ⟨hik, heq⟩; exact ⟨hik, le_of_eq heq⟩
    have hmb := mult_bounds M y 0
    constructor
    · dsimp only [F]
      have h2 : (((Finset.range M).filter (fun i => y i = 0)).card : ℝ) +
          (((Finset.Ico M (3 * M)).filter (fun i => y i = 0)).card : ℝ) ≤
          A₂.sup' hA₂ (fun k => c 0 k - (k : ℝ) * 0) := by
        have hk : 3 * M + 1 ∈ A₂ := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have h1 := Finset.le_sup' (fun k => c 0 k - (k : ℝ) * 0) hk
        rw [hc0 (3 * M + 1) (by omega), mul_zero, sub_zero] at h1
        have hmk : (((Finset.range M).filter (fun i => y i = 0)).card : ℝ) +
            (((Finset.Ico M (3 * M)).filter (fun i => y i = 0)).card : ℝ) ≤
            (((Finset.range (3 * M + 1)).filter (fun i => y i = 0)).card : ℝ) := by
          exact_mod_cast hmb.2 (3 * M + 1) hk
        linarith
      have h0 : A₀.sup' hA₀ (fun k => c 0 k - (k : ℝ) * 0) ≤
          (((Finset.range M).filter (fun i => y i = 0)).card : ℝ) := by
        refine Finset.sup'_le hA₀ _ (fun k hk => ?_)
        rw [hc0 k (by have := (Finset.mem_Icc.mp hk).2; omega), mul_zero, sub_zero]
        exact_mod_cast hmb.1 k hk
      linarith
    · intro h0not
      have hc0_zero : ∀ k ≤ 4 * M, c 0 k = 0 := by
        intro k hk
        rw [hc0 k hk]
        have hempty : (Finset.range k).filter (fun i => y i = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi heq
          exact h0not (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), heq⟩)
        rw [hempty]; simp
      dsimp only [F]
      have h2 : A₂.sup' hA₂ (fun k => c 0 k - (k : ℝ) * 0) = 0 := by
        have : ∀ k ∈ A₂, c 0 k - (k : ℝ) * 0 = 0 := fun k hk => by
          rw [hc0_zero k (Finset.mem_Icc.mp hk).2]; ring
        rw [Finset.sup'_congr hA₂ rfl this, Finset.sup'_const]
      have h0 : A₀.sup' hA₀ (fun k => c 0 k - (k : ℝ) * 0) = 0 := by
        have : ∀ k ∈ A₀, c 0 k - (k : ℝ) * 0 = 0 := fun k hk => by
          rw [hc0_zero k (by have := (Finset.mem_Icc.mp hk).2; omega)]; ring
        rw [Finset.sup'_congr hA₀ rfl this, Finset.sup'_const]
      rw [h2, h0, sub_zero]

/-- One-Step Integral Bound for `min - min`: `∫₀¹ |min_{A₂} D_k - min_{A₀} D_k| ≥ 187 / 1050`. -/
lemma one_step_min_integral (M : ℕ) (hM : 1 ≤ M) (y : ℕ → ℝ)
    (hy : ∀ i < 4 * M, 0 ≤ y i ∧ y i < 1) :
    let A₀ := Finset.Icc 1 M
    let A₂ := Finset.Icc (3 * M + 1) (4 * M)
    have hA₀ : A₀.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    have hA₂ : A₂.Nonempty := ⟨3 * M + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (187 / 1050 : ℝ) ≤
      ∫ x in (0 : ℝ)..1,
        |A₂.inf' hA₂ (fun k => localDiscrepancy y k x) -
         A₀.inf' hA₀ (fun k => localDiscrepancy y k x)| := by
  intro A₀ A₂ hA₀ hA₂
  have ht_sorted := blockGrid_sorted M y
  have ht_len := blockGrid_two_le_length M y hy
  let c : ℕ → ℕ → ℝ := fun r k =>
    if hr : r < (blockGrid M y).length then
      (((Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[r])).card : ℝ)
    else 0
  let G : ℕ → ℝ → ℝ := fun r x =>
    A₂.inf' hA₂ (fun k => c r k - (k : ℝ) * x) - A₀.inf' hA₀ (fun k => c r k - (k : ℝ) * x)
  refine (block_integral_lower_bound M hM y hy
    (fun x => A₂.inf' hA₂ (fun k => localDiscrepancy y k x) - A₀.inf' hA₀ (fun k => localDiscrepancy y k x))
    G ?_ ?_ ?_ ?_ ?_ ?_).2
  · intro r _
    exact (continuous_finset_inf_affine hA₂ (c r)).sub (continuous_finset_inf_affine hA₀ (c r))
  · intro r hr x hx
    have h2 : ∀ k ∈ A₂, localDiscrepancy y k x = c r k - (k : ℝ) * x := by
      intro k hk
      have hk4 : k ≤ 4 * M := (Finset.mem_Icc.mp hk).2
      simp only [localDiscrepancy, c, dif_pos (by omega : r < (blockGrid M y).length)]
      rw [countLess_eq_countLe_on_Ioo M y (by omega) hk4 hx]
    have h0 : ∀ k ∈ A₀, localDiscrepancy y k x = c r k - (k : ℝ) * x := by
      intro k hk
      have hk4 : k ≤ 4 * M := by have := (Finset.mem_Icc.mp hk).2; omega
      simp only [localDiscrepancy, c, dif_pos (by omega : r < (blockGrid M y).length)]
      rw [countLess_eq_countLe_on_Ioo M y (by omega) hk4 hx]
    dsimp only [G]
    rw [Finset.inf'_congr hA₂ rfl h2, Finset.inf'_congr hA₀ rfl h0]
  · intro r hr
    have hle : (blockGrid M y)[r]'(by omega) ≤ (blockGrid M y)[r + 1]'(by omega) :=
      le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r))
    exact min_sub_min_bilipschitz M hM (c r) hle
  · have hc_end : ∀ k ≤ 4 * M, c ((blockGrid M y).length - 2) k = (k : ℝ) := by
      intro k hk
      simp only [c, dif_pos (by omega : (blockGrid M y).length - 2 < (blockGrid M y).length)]
      have hfil : (Finset.range k).filter (fun i => y i ≤ (blockGrid M y)[(blockGrid M y).length - 2]'(by omega)) =
          Finset.range k := by
        rw [Finset.filter_eq_self]
        intro i hi
        have hi4 : i < 4 * M := by have := Finset.mem_range.mp hi; omega
        have hmem_t : y i ∈ blockGrid M y := (Finset.mem_sort (· ≤ ·)).mpr
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi4, rfl⟩))
        obtain ⟨idx, hidx, hti⟩ := List.getElem_of_mem hmem_t
        have hlt1 : y i < 1 := (hy i hi4).2
        have hlast1 := blockGrid_getElem_last M y hy (by omega)
        have hidx_le : idx ≤ (blockGrid M y).length - 2 := by
          by_contra hgt
          have heq : idx = (blockGrid M y).length - 1 := by omega
          subst heq; linarith [hlast1, hti]
        rw [← hti]
        rcases eq_or_lt_of_le hidx_le with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp ht_sorted) idx ((blockGrid M y).length - 2) hidx (by omega) hlt)
      rw [hfil, Finset.card_range]
    dsimp only [G]
    have h2 : A₂.inf' hA₂ (fun k => c ((blockGrid M y).length - 2) k - (k : ℝ) * 1) = 0 := by
      have : ∀ k ∈ A₂, c ((blockGrid M y).length - 2) k - (k : ℝ) * 1 = 0 := fun k hk => by
        rw [hc_end k (Finset.mem_Icc.mp hk).2]; ring
      rw [Finset.inf'_congr hA₂ rfl this, Finset.inf'_const]
    have h0 : A₀.inf' hA₀ (fun k => c ((blockGrid M y).length - 2) k - (k : ℝ) * 1) = 0 := by
      have : ∀ k ∈ A₀, c ((blockGrid M y).length - 2) k - (k : ℝ) * 1 = 0 := fun k hk => by
        rw [hc_end k (by have := (Finset.mem_Icc.mp hk).2; omega)]; ring
      rw [Finset.inf'_congr hA₀ rfl this, Finset.inf'_const]
    rw [h2, h0, sub_zero]
  · intro r hr hr0
    set z := (blockGrid M y)[r]'(by omega)
    have hmb := mult_bounds M y z
    have h2 : A₂.inf' hA₂ (fun k => c (r - 1) k - (k : ℝ) * z) +
        ((((Finset.range M).filter (fun i => y i = z)).card : ℝ) +
         (((Finset.Ico M (3 * M)).filter (fun i => y i = z)).card : ℝ)) ≤
        A₂.inf' hA₂ (fun k => c r k - (k : ℝ) * z) := by
      refine Finset.le_inf' hA₂ _ (fun k hk => ?_)
      have hk4 : k ≤ 4 * M := (Finset.mem_Icc.mp hk).2
      have hdiff : c r k - c (r - 1) k = (((Finset.range k).filter (fun i => y i = z)).card : ℝ) := by
        simp only [c, dif_pos (by omega : r < (blockGrid M y).length),
          dif_pos (by omega : r - 1 < (blockGrid M y).length)]
        exact countLe_sub_prev M y (by omega) hr0 hk4
      have hle_inf := Finset.inf'_le (fun j => c (r - 1) j - (j : ℝ) * z) hk
      have hmk : (((Finset.range M).filter (fun i => y i = z)).card : ℝ) +
          (((Finset.Ico M (3 * M)).filter (fun i => y i = z)).card : ℝ) ≤
          (((Finset.range k).filter (fun i => y i = z)).card : ℝ) := by
        exact_mod_cast hmb.2 k hk
      linarith
    have h0 : A₀.inf' hA₀ (fun k => c r k - (k : ℝ) * z) ≤
        A₀.inf' hA₀ (fun k => c (r - 1) k - (k : ℝ) * z) +
        (((Finset.range M).filter (fun i => y i = z)).card : ℝ) := by
      obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hA₀ (fun k => c (r - 1) k - (k : ℝ) * z)
      rw [hmin]
      have hk4 : k ≤ 4 * M := by have := (Finset.mem_Icc.mp hk).2; omega
      have hdiff : c r k - c (r - 1) k = (((Finset.range k).filter (fun i => y i = z)).card : ℝ) := by
        simp only [c, dif_pos (by omega : r < (blockGrid M y).length),
          dif_pos (by omega : r - 1 < (blockGrid M y).length)]
        exact countLe_sub_prev M y (by omega) hr0 hk4
      have hle_inf := Finset.inf'_le (fun j => c r j - (j : ℝ) * z) hk
      have hmk : (((Finset.range k).filter (fun i => y i = z)).card : ℝ) ≤
          (((Finset.range M).filter (fun i => y i = z)).card : ℝ) := by
        exact_mod_cast hmb.1 k hk
      linarith
    dsimp only [G]; linarith
  · have hc0 : ∀ k ≤ 4 * M, c 0 k = (((Finset.range k).filter (fun i => y i = 0)).card : ℝ) := by
      intro k hk
      simp only [c, dif_pos (by omega : 0 < (blockGrid M y).length),
        blockGrid_getElem_zero M y hy (by omega)]
      congr 2; ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hik, hle⟩; exact ⟨hik, le_antisymm hle (hy i (by omega)).1⟩
      · rintro ⟨hik, heq⟩; exact ⟨hik, le_of_eq heq⟩
    have hmb := mult_bounds M y 0
    constructor
    · dsimp only [G]
      have h2 : (((Finset.range M).filter (fun i => y i = 0)).card : ℝ) +
          (((Finset.Ico M (3 * M)).filter (fun i => y i = 0)).card : ℝ) ≤
          A₂.inf' hA₂ (fun k => c 0 k - (k : ℝ) * 0) := by
        refine Finset.le_inf' hA₂ _ (fun k hk => ?_)
        rw [hc0 k (Finset.mem_Icc.mp hk).2, mul_zero, sub_zero]
        exact_mod_cast hmb.2 k hk
      have h0 : A₀.inf' hA₀ (fun k => c 0 k - (k : ℝ) * 0) ≤
          (((Finset.range M).filter (fun i => y i = 0)).card : ℝ) := by
        have hk : 1 ∈ A₀ := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
        have h1 := Finset.inf'_le (fun k => c 0 k - (k : ℝ) * 0) hk
        rw [hc0 1 (by omega), mul_zero, sub_zero] at h1
        have hmk : (((Finset.range 1).filter (fun i => y i = 0)).card : ℝ) ≤
            (((Finset.range M).filter (fun i => y i = 0)).card : ℝ) := by
          exact_mod_cast hmb.1 1 hk
        linarith
      linarith
    · intro h0not
      have hc0_zero : ∀ k ≤ 4 * M, c 0 k = 0 := by
        intro k hk
        rw [hc0 k hk]
        have hempty : (Finset.range k).filter (fun i => y i = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi heq
          exact h0not (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), heq⟩)
        rw [hempty]; simp
      dsimp only [G]
      have h2 : A₂.inf' hA₂ (fun k => c 0 k - (k : ℝ) * 0) = 0 := by
        have : ∀ k ∈ A₂, c 0 k - (k : ℝ) * 0 = 0 := fun k hk => by
          rw [hc0_zero k (Finset.mem_Icc.mp hk).2]; ring
        rw [Finset.inf'_congr hA₂ rfl this, Finset.inf'_const]
      have h0 : A₀.inf' hA₀ (fun k => c 0 k - (k : ℝ) * 0) = 0 := by
        have : ∀ k ∈ A₀, c 0 k - (k : ℝ) * 0 = 0 := fun k hk => by
          rw [hc0_zero k (by have := (Finset.mem_Icc.mp hk).2; omega)]; ring
        rw [Finset.inf'_congr hA₀ rfl this, Finset.inf'_const]
      rw [h2, h0, sub_zero]

/-! ## Section 7: Base-4 Recursion and Main Lower Bound Theorem -/

/-- `localDiscrepancy x n` is `IntervalIntegrable` on `0..1`. -/
private lemma intervalIntegrable_localDiscrepancy (x : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (localDiscrepancy x n) volume 0 1 := by
  have hmono : Monotone (fun α : ℝ => (countLess x n α : ℝ)) := by
    intro a b hab
    dsimp only
    apply Nat.cast_le.mpr
    unfold countLess
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 hab⟩
  exact (hmono.intervalIntegrable).sub ((continuous_id.const_mul (n : ℝ)).intervalIntegrable 0 1)

private lemma intervalIntegrable_max {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable (fun α => max (f α) (g α)) volume 0 1 := by
  have heq : (fun α => max (f α) (g α)) = fun α => (f α + g α + |f α - g α|) / 2 := by
    ext α; exact max_def' (f α) (g α) |> fun _ => by
      rcases le_total (f α) (g α) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [heq]
  exact ((hf.add hg).add (hf.sub hg).abs).div_const 2

private lemma intervalIntegrable_min {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable (fun α => min (f α) (g α)) volume 0 1 := by
  have heq : (fun α => min (f α) (g α)) = fun α => (f α + g α - |f α - g α|) / 2 := by
    ext α
    rcases le_total (f α) (g α) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [heq]
  exact ((hf.add hg).sub (hf.sub hg).abs).div_const 2

private lemma intervalIntegrable_finset_sup' {A : Finset ℕ} (hA : A.Nonempty)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n ∈ A, IntervalIntegrable (f n) volume 0 1) :
    IntervalIntegrable (fun α => A.sup' hA (fun n => f n α)) volume 0 1 := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun α => (Finset.cons a s ha).sup' ⟨a, Finset.mem_cons_self a s⟩ (fun n => f n α)) =
        (fun α => max (f a α) (s.sup' hs (fun n => f n α))) := by
      ext α; exact Finset.sup'_cons hs (fun n => f n α)
    rw [hfun]
    exact intervalIntegrable_max (hf a (Finset.mem_cons_self a s))
      (ih (fun n hn => hf n (Finset.mem_cons.mpr (Or.inr hn))))

private lemma intervalIntegrable_finset_inf' {A : Finset ℕ} (hA : A.Nonempty)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n ∈ A, IntervalIntegrable (f n) volume 0 1) :
    IntervalIntegrable (fun α => A.inf' hA (fun n => f n α)) volume 0 1 := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun α => (Finset.cons a s ha).inf' ⟨a, Finset.mem_cons_self a s⟩ (fun n => f n α)) =
        (fun α => min (f a α) (s.inf' hs (fun n => f n α))) := by
      ext α; exact Finset.inf'_cons hs (fun n => f n α)
    rw [hfun]
    exact intervalIntegrable_min (hf a (Finset.mem_cons_self a s))
      (ih (fun n hn => hf n (Finset.mem_cons.mpr (Or.inr hn))))

/-- Shift identity: `D_{s + k}(x, α) = D_s(x, α) + D_k(i ↦ x (s + i), α)`. -/
private lemma localDiscrepancy_shift (x : ℕ → ℝ) (s k : ℕ) (α : ℝ) :
    localDiscrepancy x (s + k) α =
      localDiscrepancy x s α + localDiscrepancy (fun i => x (s + i)) k α := by
  unfold localDiscrepancy countLess
  have hsplit : ((Finset.range (s + k)).filter (fun n => x n < α)).card =
      ((Finset.range s).filter (fun n => x n < α)).card +
      ((Finset.range k).filter (fun i => x (s + i) < α)).card := by
    have hunion : (Finset.range (s + k)).filter (fun n => x n < α) =
        ((Finset.range s).filter (fun n => x n < α)) ∪
        ((Finset.range k).filter (fun i => x (s + i) < α)).image (fun i => s + i) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hn, hxn⟩
        by_cases hns : n < s
        · exact Or.inl ⟨hns, hxn⟩
        · exact Or.inr ⟨n - s, ⟨by omega, by simpa [Nat.add_sub_of_le (by omega : s ≤ n)] using hxn⟩, by omega⟩
      · rintro (⟨hns, hxn⟩ | ⟨i, ⟨hik, hxi⟩, rfl⟩)
        · exact ⟨by omega, hxn⟩
        · exact ⟨by omega, hxi⟩
    have hdisj : Disjoint ((Finset.range s).filter (fun n => x n < α))
        (((Finset.range k).filter (fun i => x (s + i) < α)).image (fun i => s + i)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b hab => by omega)]
  rw [hsplit]
  push_cast
  ring

/-- Base-4 recursion: for every `t : ℕ` and every sequence `x` in `[0, 1)`,
the integrated oscillation of `D_n` over `n ∈ [1, 4^t]` is at least `(187 / 1050) * t`. -/
lemma block_oscillation_lower_bound (t : ℕ) :
    ∀ (x : ℕ → ℝ), (∀ n, 0 ≤ x n ∧ x n < 1) →
      let A := Finset.Icc (1 : ℕ) (4 ^ t)
      have hA : A.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow t 4 (by omega)⟩⟩
      (187 / 1050 : ℝ) * (t : ℝ) ≤
        ∫ α in (0 : ℝ)..1,
          (A.sup' hA (fun n => localDiscrepancy x n α) -
           A.inf' hA (fun n => localDiscrepancy x n α)) := by
  induction t with
  | zero =>
    intro x _ A hA
    simp only [Nat.cast_zero, mul_zero]
    have hnn : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ A.sup' hA (fun n => localDiscrepancy x n α) -
            A.inf' hA (fun n => localDiscrepancy x n α) := by
      intro α _
      have h1mem : (1 : ℕ) ∈ A := Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩
      have h1 := Finset.inf'_le (fun n => localDiscrepancy x n α) h1mem
      have h2 := Finset.le_sup' (fun n => localDiscrepancy x n α) h1mem
      linarith
    exact intervalIntegral.integral_nonneg (by norm_num) hnn
  | succ t ih =>
    intro x hx A hA
    set M := 4 ^ t with hM_def
    have hM : 1 ≤ M := Nat.one_le_pow t 4 (by omega)
    have h4M : 4 ^ (t + 1) = 4 * M := by rw [hM_def, pow_succ]; ring
    let A₀ := Finset.Icc (1 : ℕ) M
    let A₂ := Finset.Icc (3 * M + 1) (4 * M)
    have hA₀ : A₀.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    have hA₂ : A₂.Nonempty := ⟨3 * M + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have h0sub : A₀ ⊆ A := by
      intro k hk; simp only [A₀, A, Finset.mem_Icc] at hk ⊢; omega
    have h2sub : A₂ ⊆ A := by
      intro k hk; simp only [A₂, A, Finset.mem_Icc] at hk ⊢; omega
    have hintA : IntervalIntegrable (fun α => A.sup' hA (fun n => localDiscrepancy x n α) -
        A.inf' hA (fun n => localDiscrepancy x n α)) volume 0 1 :=
      (intervalIntegrable_finset_sup' hA _ (fun n _ => intervalIntegrable_localDiscrepancy x n)).sub
      (intervalIntegrable_finset_inf' hA _ (fun n _ => intervalIntegrable_localDiscrepancy x n))
    have hint0 : IntervalIntegrable (fun α => A₀.sup' hA₀ (fun n => localDiscrepancy x n α) -
        A₀.inf' hA₀ (fun n => localDiscrepancy x n α)) volume 0 1 :=
      (intervalIntegrable_finset_sup' hA₀ _ (fun n _ => intervalIntegrable_localDiscrepancy x n)).sub
      (intervalIntegrable_finset_inf' hA₀ _ (fun n _ => intervalIntegrable_localDiscrepancy x n))
    have hint2 : IntervalIntegrable (fun α => A₂.sup' hA₂ (fun n => localDiscrepancy x n α) -
        A₂.inf' hA₂ (fun n => localDiscrepancy x n α)) volume 0 1 :=
      (intervalIntegrable_finset_sup' hA₂ _ (fun n _ => intervalIntegrable_localDiscrepancy x n)).sub
      (intervalIntegrable_finset_inf' hA₂ _ (fun n _ => intervalIntegrable_localDiscrepancy x n))
    have hintMax : IntervalIntegrable (fun α => |A₂.sup' hA₂ (fun n => localDiscrepancy x n α) -
        A₀.sup' hA₀ (fun n => localDiscrepancy x n α)|) volume 0 1 :=
      ((intervalIntegrable_finset_sup' hA₂ _ (fun n _ => intervalIntegrable_localDiscrepancy x n)).sub
       (intervalIntegrable_finset_sup' hA₀ _ (fun n _ => intervalIntegrable_localDiscrepancy x n))).abs
    have hintMin : IntervalIntegrable (fun α => |A₂.inf' hA₂ (fun n => localDiscrepancy x n α) -
        A₀.inf' hA₀ (fun n => localDiscrepancy x n α)|) volume 0 1 :=
      ((intervalIntegrable_finset_inf' hA₂ _ (fun n _ => intervalIntegrable_localDiscrepancy x n)).sub
       (intervalIntegrable_finset_inf' hA₀ _ (fun n _ => intervalIntegrable_localDiscrepancy x n))).abs
    have hsplit_int :
        (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, (A₂.sup' hA₂ (fun n => localDiscrepancy x n α) -
            A₂.inf' hA₂ (fun n => localDiscrepancy x n α))) +
        (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, (A₀.sup' hA₀ (fun n => localDiscrepancy x n α) -
            A₀.inf' hA₀ (fun n => localDiscrepancy x n α))) +
        (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, |A₂.sup' hA₂ (fun n => localDiscrepancy x n α) -
            A₀.sup' hA₀ (fun n => localDiscrepancy x n α)|) +
        (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, |A₂.inf' hA₂ (fun n => localDiscrepancy x n α) -
            A₀.inf' hA₀ (fun n => localDiscrepancy x n α)|) ≤
        ∫ α in (0 : ℝ)..1, (A.sup' hA (fun n => localDiscrepancy x n α) -
            A.inf' hA (fun n => localDiscrepancy x n α)) := by
      have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (by norm_num)
        (((hint2.const_mul (1 / 2)).add (hint0.const_mul (1 / 2))).add
          (hintMax.const_mul (1 / 2)) |>.add (hintMin.const_mul (1 / 2)))
        hintA (fun α _ => oscillation_split hA hA₀ hA₂ h0sub h2sub (fun n => localDiscrepancy x n α))
      rw [intervalIntegral.integral_add
            (((hint2.const_mul (1 / 2)).add (hint0.const_mul (1 / 2))).add (hintMax.const_mul (1 / 2)))
            (hintMin.const_mul (1 / 2)),
          intervalIntegral.integral_add
            ((hint2.const_mul (1 / 2)).add (hint0.const_mul (1 / 2)))
            (hintMax.const_mul (1 / 2)),
          intervalIntegral.integral_add (hint2.const_mul (1 / 2)) (hint0.const_mul (1 / 2)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      exact hmono
    have hIH0 := ih x hx
    have hshift_osc : ∀ α : ℝ,
        A₂.sup' hA₂ (fun n => localDiscrepancy x n α) -
        A₂.inf' hA₂ (fun n => localDiscrepancy x n α) =
        A₀.sup' hA₀ (fun k => localDiscrepancy (fun i => x (3 * M + i)) k α) -
        A₀.inf' hA₀ (fun k => localDiscrepancy (fun i => x (3 * M + i)) k α) := by
      intro α
      set s := 3 * M
      have hsup_eq : A₂.sup' hA₂ (fun n => localDiscrepancy x n α) =
          localDiscrepancy x s α + A₀.sup' hA₀ (fun k => localDiscrepancy (fun i => x (s + i)) k α) := by
        apply le_antisymm
        · refine Finset.sup'_le hA₂ _ (fun n hn => ?_)
          have hn' := Finset.mem_Icc.mp hn
          have hk : n - s ∈ A₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have heq : s + (n - s) = n := by omega
          rw [← heq, localDiscrepancy_shift]
          linarith [Finset.le_sup' (fun k => localDiscrepancy (fun i => x (s + i)) k α) hk]
        · obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hA₀
            (fun k => localDiscrepancy (fun i => x (s + i)) k α)
          rw [hmax, ← localDiscrepancy_shift]
          have hk' := Finset.mem_Icc.mp hk
          exact Finset.le_sup' (fun n => localDiscrepancy x n α)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hinf_eq : A₂.inf' hA₂ (fun n => localDiscrepancy x n α) =
          localDiscrepancy x s α + A₀.inf' hA₀ (fun k => localDiscrepancy (fun i => x (s + i)) k α) := by
        apply le_antisymm
        · obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hA₀
            (fun k => localDiscrepancy (fun i => x (s + i)) k α)
          rw [hmin, ← localDiscrepancy_shift]
          have hk' := Finset.mem_Icc.mp hk
          exact Finset.inf'_le (fun n => localDiscrepancy x n α)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · refine Finset.le_inf' hA₂ _ (fun n hn => ?_)
          have hn' := Finset.mem_Icc.mp hn
          have hk : n - s ∈ A₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have heq : s + (n - s) = n := by omega
          rw [← heq, localDiscrepancy_shift]
          linarith [Finset.inf'_le (fun k => localDiscrepancy (fun i => x (s + i)) k α) hk]
      rw [hsup_eq, hinf_eq]; ring
    have hIH2 : (187 / 1050 : ℝ) * (t : ℝ) ≤
        ∫ α in (0 : ℝ)..1, (A₂.sup' hA₂ (fun n => localDiscrepancy x n α) -
            A₂.inf' hA₂ (fun n => localDiscrepancy x n α)) := by
      have hcongr : (fun α => A₂.sup' hA₂ (fun n => localDiscrepancy x n α) -
          A₂.inf' hA₂ (fun n => localDiscrepancy x n α)) =
          (fun α => A₀.sup' hA₀ (fun k => localDiscrepancy (fun i => x (3 * M + i)) k α) -
          A₀.inf' hA₀ (fun k => localDiscrepancy (fun i => x (3 * M + i)) k α)) :=
        funext hshift_osc
      rw [hcongr]
      exact ih (fun i => x (3 * M + i)) (fun i => hx (3 * M + i))
    have hmax1 := one_step_max_integral M hM x (fun i _ => hx i)
    have hmin1 := one_step_min_integral M hM x (fun i _ => hx i)
    push_cast
    linarith

/-- Helper: `|D_n(α)| ≤ n * starDiscrepancy x n` for `n ≥ 1` and `α ∈ [0, 1]`. -/
private lemma abs_localDiscrepancy_le_mul_starDiscrepancy (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    |localDiscrepancy x n α| ≤ (n : ℝ) * starDiscrepancy x n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbdd : BddAbove { r : ℝ | ∃ β ∈ Set.Icc (0 : ℝ) 1, r = |(countLess x n β : ℝ) / (n : ℝ) - β| } := by
    refine ⟨2, ?_⟩
    rintro r ⟨β, hβ, rfl⟩
    have hc_le : (countLess x n β : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hdiv_nn : 0 ≤ (countLess x n β : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hdiv_le : (countLess x n β : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hc_le
    rw [abs_le]; constructor <;> linarith [hβ.1, hβ.2]
  have hle : |(countLess x n α : ℝ) / (n : ℝ) - α| ≤ starDiscrepancy x n :=
    le_csSup hbdd ⟨α, hα, rfl⟩
  have heq : |localDiscrepancy x n α| = (n : ℝ) * |(countLess x n α : ℝ) / (n : ℝ) - α| := by
    unfold localDiscrepancy
    have h1 : (countLess x n α : ℝ) - (n : ℝ) * α = (n : ℝ) * ((countLess x n α : ℝ) / (n : ℝ) - α) := by
      field_simp [ne_of_gt hn_pos]
    rw [h1, abs_mul, abs_of_pos hn_pos]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hle (le_of_lt hn_pos)

/-- Helper: `n * starDiscrepancy x n ≤ n` for all `n ≥ 1`. -/
private lemma mul_starDiscrepancy_le_self (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * starDiscrepancy x n ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hle1 : starDiscrepancy x n ≤ 1 := by
    apply csSup_le
    · exact ⟨|(countLess x n 0 : ℝ) / (n : ℝ) - 0|, 0, ⟨le_rfl, by norm_num⟩, rfl⟩
    · rintro r ⟨β, hβ, rfl⟩
      have hc_le : (countLess x n β : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hdiv_nn : 0 ≤ (countLess x n β : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
      have hdiv_le : (countLess x n β : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hc_le
      rw [abs_le]; constructor <;> linarith [hβ.1, hβ.2]
  nlinarith

/-- In every block `[1, 4^t]`, there exists `n` with `n * D_n^* ≥ (187 / 2100) * t`. -/
theorem exists_large_starDiscrepancy_in_block (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n ∧ x n < 1) (t : ℕ) :
    ∃ n ∈ Finset.Icc (1 : ℕ) (4 ^ t), (187 / 2100 : ℝ) * (t : ℝ) ≤ (n : ℝ) * starDiscrepancy x n := by
  let A := Finset.Icc (1 : ℕ) (4 ^ t)
  have hA : A.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow t 4 (by omega)⟩⟩
  obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_mem_eq_sup' hA (fun n => (n : ℝ) * starDiscrepancy x n)
  refine ⟨n₀, hn₀, ?_⟩
  set B := (n₀ : ℝ) * starDiscrepancy x n₀
  have hosc_le : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      A.sup' hA (fun n => localDiscrepancy x n α) - A.inf' hA (fun n => localDiscrepancy x n α) ≤ 2 * B := by
    intro α hα
    have hsup : A.sup' hA (fun n => localDiscrepancy x n α) ≤ B := by
      refine Finset.sup'_le hA _ (fun n hn => ?_)
      have h1 : localDiscrepancy x n α ≤ |localDiscrepancy x n α| := le_abs_self _
      have h2 := abs_localDiscrepancy_le_mul_starDiscrepancy x (Finset.mem_Icc.mp hn).1 hα
      have h3 : (n : ℝ) * starDiscrepancy x n ≤ B := by
        rw [← hmax]; exact Finset.le_sup' (fun k : ℕ => (k : ℝ) * starDiscrepancy x k) hn
      linarith
    have hinf : -B ≤ A.inf' hA (fun n => localDiscrepancy x n α) := by
      refine Finset.le_inf' hA _ (fun n hn => ?_)
      have h1 : -|localDiscrepancy x n α| ≤ localDiscrepancy x n α := neg_abs_le _
      have h2 := abs_localDiscrepancy_le_mul_starDiscrepancy x (Finset.mem_Icc.mp hn).1 hα
      have h3 : (n : ℝ) * starDiscrepancy x n ≤ B := by
        rw [← hmax]; exact Finset.le_sup' (fun k : ℕ => (k : ℝ) * starDiscrepancy x k) hn
      linarith
    linarith
  have hintA : IntervalIntegrable (fun α => A.sup' hA (fun n => localDiscrepancy x n α) -
      A.inf' hA (fun n => localDiscrepancy x n α)) volume 0 1 :=
    (intervalIntegrable_finset_sup' hA _ (fun n _ => intervalIntegrable_localDiscrepancy x n)).sub
    (intervalIntegrable_finset_inf' hA _ (fun n _ => intervalIntegrable_localDiscrepancy x n))
  have hint_le : ∫ α in (0 : ℝ)..1,
      (A.sup' hA (fun n => localDiscrepancy x n α) - A.inf' hA (fun n => localDiscrepancy x n α)) ≤ 2 * B := by
    have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (by norm_num)
      hintA intervalIntegrable_const hosc_le
    simpa [intervalIntegral.integral_const] using h
  have hlow := block_oscillation_lower_bound t x hx
  linarith

/-- **Main Lower Bound Theorem**: `187 / (4200 * log 2)` is a valid universal star-discrepancy
lower bound constant. -/
theorem star_discrepancy_lower_bound_exact :
    isValidStarDiscrepancyLowerBound (187 / (4200 * Real.log 2)) := by
  intro x hx M
  obtain ⟨t, ht⟩ := exists_nat_gt ((2100 / 187 : ℝ) * (M : ℝ))
  obtain ⟨n, hn, hbd⟩ := exists_large_starDiscrepancy_in_block x hx t
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn4t : n ≤ 4 ^ t := (Finset.mem_Icc.mp hn).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hgtM : (M : ℝ) < (n : ℝ) * starDiscrepancy x n := by nlinarith
  have hle_n : (n : ℝ) * starDiscrepancy x n ≤ (n : ℝ) := mul_starDiscrepancy_le_self x hn1
  have hnM : M ≤ n := by
    have : (M : ℝ) < (n : ℝ) := lt_of_lt_of_le hgtM hle_n
    exact le_of_lt (by exact_mod_cast this)
  have hlog_le : Real.log (n : ℝ) ≤ (t : ℝ) * (2 * Real.log 2) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log ((4 ^ t : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast hn4t)
    have h4 : ((4 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ (2 * t) := by
      push_cast; rw [pow_mul]; norm_num
    rw [h4, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : (187 / (4200 * Real.log 2)) * Real.log (n : ℝ) ≤ (n : ℝ) * starDiscrepancy x n := by
    have h1 : (187 / (4200 * Real.log 2)) * ((t : ℝ) * (2 * Real.log 2)) =
        (187 / 2100 : ℝ) * (t : ℝ) := by
      field_simp [ne_of_gt hlog2_pos]; ring
    have h2 : (187 / (4200 * Real.log 2)) * Real.log (n : ℝ) ≤
        (187 / (4200 * Real.log 2)) * ((t : ℝ) * (2 * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith
  refine ⟨n, hnM, hn1, ?_⟩
  rw [ge_iff_le, mul_div_assoc', div_le_iff₀ hn_pos]
  linarith

/-- Numerical corollary: `0.0642 = 642 / 10000` is a valid lower bound (strictly improving `0.06015`). -/
theorem star_discrepancy_lower_bound_numeric :
    isValidStarDiscrepancyLowerBound (642 / 10000) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hc_lt : (642 / 10000 : ℝ) < 187 / (4200 * Real.log 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  intro x hx M
  obtain ⟨N, hNM, hN1, hD⟩ := star_discrepancy_lower_bound_exact x hx (max M 1)
  refine ⟨N, le_trans (le_max_left _ _) hNM, hN1, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hfrac_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) := div_nonneg hlog_nn (le_of_lt hN_pos)
  exact le_trans (mul_le_mul_of_nonneg_right (le_of_lt hc_lt) hfrac_nn) hD

/-! ## Section 8: Upper Bound on `starDiscrepancyConstant` via Base-2 van der Corput Sequence -/

/-- Base-2 van der Corput sequence. -/
noncomputable def vdc : ℕ → ℝ
  | 0 => 0
  | n + 1 => (((n + 1) % 2 : ℕ) : ℝ) / 2 + vdc ((n + 1) / 2) / 2

lemma vdc_bounds (n : ℕ) : 0 ≤ vdc n ∧ vdc n < 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [vdc]
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have hih := ih ((m + 1) / 2) hdiv
      have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 1)
      simp only [vdc]
      rcases hmod with h0 | h1
      · rw [h0]; simp; constructor <;> linarith
      · rw [h1]; simp; constructor <;> linarith

lemma vdc_two_mul (k : ℕ) : vdc (2 * k) = vdc k / 2 := by
  cases k with
  | zero => simp [vdc]
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, vdc]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hmod, hdiv]; simp

lemma vdc_two_mul_add_one (k : ℕ) : vdc (2 * k + 1) = 1 / 2 + vdc k / 2 := by
  rw [vdc]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]; simp

/-- Recursive bound on the unnormalized local discrepancy of the base-2 van der Corput sequence:
for all `k` and `N ≤ 2^k` and `α ∈ [0, 1]`, `|D_N(vdc, α)| ≤ k / 2 + 1`. -/
lemma vdc_localDiscrepancy_bound :
    ∀ k N : ℕ, N ≤ 2 ^ k → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      |localDiscrepancy vdc N α| ≤ (k : ℝ) / 2 + 1 := by
  intro k
  induction k with
  | zero =>
    intro N hN α hα
    have hN1 : N ≤ 1 := by simpa using hN
    unfold localDiscrepancy
    have hc : (countLess vdc N α : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp; omega)
    have hN_r : (N : ℝ) ≤ 1 := by exact_mod_cast hN1
    rw [abs_le]; constructor <;> nlinarith [hα.1, hα.2, Nat.cast_nonneg (α := ℝ) (countLess vdc N α)]
  | succ k ih =>
    intro N hN α hα
    let Ne := (N + 1) / 2
    let No := N / 2
    have hNeNo : Ne + No = N := by omega
    have hNe_le : Ne ≤ 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hNo_le : No ≤ 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hdiff_eo : Ne = No ∨ Ne = No + 1 := by omega
    by_cases hhalf : α < 1 / 2
    · have hcount : countLess vdc N α = countLess vdc Ne (2 * α) := by
        unfold countLess
        refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
          have heven : n % 2 = 0 := by
            by_contra hodd
            have hnv : n = 2 * (n / 2) + 1 := by omega
            rw [hnv, vdc_two_mul_add_one] at hn
            linarith [(vdc_bounds (n / 2)).1]
          have hnv : n = 2 * (n / 2) := by omega
          rw [hnv, vdc_two_mul] at hn
          exact ⟨by omega, by linarith⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
          have he1 : n₁ % 2 = 0 := by
            by_contra hodd; have h1 : n₁ = 2 * (n₁ / 2) + 1 := by omega
            rw [h1, vdc_two_mul_add_one] at hn₁; linarith [(vdc_bounds (n₁ / 2)).1]
          have he2 : n₂ % 2 = 0 := by
            by_contra hodd; have h2 : n₂ = 2 * (n₂ / 2) + 1 := by omega
            rw [h2, vdc_two_mul_add_one] at hn₂; linarith [(vdc_bounds (n₂ / 2)).1]
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          refine ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
          rw [vdc_two_mul]; linarith
      have hih := ih Ne hNe_le (2 * α) ⟨by linarith [hα.1], by linarith⟩
      unfold localDiscrepancy at hih ⊢
      rw [hcount]
      have hdiff_r : (2 * (Ne : ℝ) - (N : ℝ)) = 0 ∨ (2 * (Ne : ℝ) - (N : ℝ)) = 1 := by
        rcases hdiff_eo with h | h
        · left; have : 2 * Ne = N := by omega
          exact_mod_cast sub_eq_zero.mpr (by exact_mod_cast this : (2 * (Ne : ℝ)) = (N : ℝ))
        · right; have : 2 * Ne = N + 1 := by omega
          have : (2 * (Ne : ℝ)) = (N : ℝ) + 1 := by exact_mod_cast this
          linarith
      have hident : (countLess vdc Ne (2 * α) : ℝ) - (N : ℝ) * α =
          ((countLess vdc Ne (2 * α) : ℝ) - (Ne : ℝ) * (2 * α)) + (2 * (Ne : ℝ) - (N : ℝ)) * α := by ring
      rw [hident]
      have hrem : |(2 * (Ne : ℝ) - (N : ℝ)) * α| ≤ 1 / 2 := by
        rcases hdiff_r with h0 | h1
        · rw [h0, zero_mul, abs_zero]; norm_num
        · rw [h1, one_mul, abs_of_nonneg hα.1]; linarith
      have htri := abs_add_le ((countLess vdc Ne (2 * α) : ℝ) - (Ne : ℝ) * (2 * α))
          ((2 * (Ne : ℝ) - (N : ℝ)) * α)
      push_cast; linarith
    · push Not at hhalf
      have hcount : countLess vdc N α = Ne + countLess vdc No (2 * α - 1) := by
        unfold countLess
        have hpart : (Finset.range N).filter (fun n => vdc n < α) =
            ((Finset.range Ne).image (fun j => 2 * j)) ∪
            (((Finset.range No).filter (fun j => vdc j < 2 * α - 1)).image (fun j => 2 * j + 1)) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hn, hvn⟩
            rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
            · exact Or.inl ⟨n / 2, by omega, by omega⟩
            · refine Or.inr ⟨n / 2, ⟨by omega, ?_⟩, by omega⟩
              have hnv : n = 2 * (n / 2) + 1 := by omega
              rw [hnv, vdc_two_mul_add_one] at hvn; linarith
          · rintro (⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hvj⟩, rfl⟩)
            · refine ⟨by omega, ?_⟩
              rw [vdc_two_mul]; linarith [(vdc_bounds j).2]
            · refine ⟨by omega, ?_⟩
              rw [vdc_two_mul_add_one]; linarith
        have hdisj : Disjoint ((Finset.range Ne).image (fun j => 2 * j))
            (((Finset.range No).filter (fun j => vdc j < 2 * α - 1)).image (fun j => 2 * j + 1)) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
          omega
        rw [hpart, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun a b h => by omega),
          Finset.card_image_of_injective _ (fun a b h => by omega),
          Finset.card_range]
      have hih := ih No hNo_le (2 * α - 1) ⟨by linarith, by linarith [hα.2]⟩
      unfold localDiscrepancy at hih ⊢
      rw [hcount]
      have hNeNo_r : (Ne : ℝ) + (No : ℝ) = (N : ℝ) := by exact_mod_cast hNeNo
      have hident : ((Ne + countLess vdc No (2 * α - 1) : ℕ) : ℝ) - (N : ℝ) * α =
          ((countLess vdc No (2 * α - 1) : ℝ) - (No : ℝ) * (2 * α - 1)) +
          ((Ne : ℝ) - (No : ℝ)) * (1 - α) := by
        push_cast; rw [← hNeNo_r]; ring
      rw [hident]
      have hrem : |((Ne : ℝ) - (No : ℝ)) * (1 - α)| ≤ 1 / 2 := by
        rcases hdiff_eo with h0 | h1
        · have : (Ne : ℝ) - (No : ℝ) = 0 := by exact_mod_cast sub_eq_zero.mpr (by exact_mod_cast h0 : (Ne : ℝ) = (No : ℝ))
          rw [this, zero_mul, abs_zero]; norm_num
        · have : (Ne : ℝ) - (No : ℝ) = 1 := by
            have : (Ne : ℝ) = (No : ℝ) + 1 := by exact_mod_cast h1
            linarith
          rw [this, one_mul, abs_of_nonneg (by linarith [hα.2])]; linarith
      have htri := abs_add_le ((countLess vdc No (2 * α - 1) : ℝ) - (No : ℝ) * (2 * α - 1))
          (((Ne : ℝ) - (No : ℝ)) * (1 - α))
      push_cast; linarith

/-- The set of valid universal star-discrepancy lower bounds is bounded above (by `4`). -/
lemma bddAbove_validStarDiscrepancyLowerBounds :
    BddAbove { c : ℝ | isValidStarDiscrepancyLowerBound c } := by
  refine ⟨4, ?_⟩
  intro c hc
  obtain ⟨N, hN4, _, hD⟩ := hc vdc vdc_bounds 4
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  let k := Nat.clog 2 N
  have hN_le : N ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) N
  have hk_ge1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0] at hN_le; omega
  have hpow_lt : 2 ^ (k - 1) < N := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < N)
  have hD_upper : (N : ℝ) * starDiscrepancy vdc N ≤ (k : ℝ) / 2 + 1 := by
    have hsup : starDiscrepancy vdc N ≤ ((k : ℝ) / 2 + 1) / (N : ℝ) := by
      apply csSup_le
      · exact ⟨|(countLess vdc N 0 : ℝ) / (N : ℝ) - 0|, 0, ⟨le_rfl, by norm_num⟩, rfl⟩
      · rintro r ⟨α, hα, rfl⟩
        have hb := vdc_localDiscrepancy_bound k N hN_le α hα
        rw [le_div_iff₀ hN_pos]
        have heq : |(countLess vdc N α : ℝ) / (N : ℝ) - α| * (N : ℝ) = |localDiscrepancy vdc N α| := by
          unfold localDiscrepancy
          have h1 : |(countLess vdc N α : ℝ) / (N : ℝ) - α| * (N : ℝ) =
              |((countLess vdc N α : ℝ) / (N : ℝ) - α) * (N : ℝ)| := by
            rw [abs_mul, abs_of_pos hN_pos]
          rw [h1]; congr 1; field_simp [ne_of_gt hN_pos]
        rw [heq]; exact hb
    rwa [le_div_iff₀ hN_pos, mul_comm] at hsup
  have hlog_ge : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((2 ^ (k - 1) : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hpow_lt)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    exact h1
  have hlogN_ge : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((4 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN4)
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow] at h1
    simpa using h1
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk_ge1, Nat.cast_one]
  rw [hk_cast] at hlog_ge
  have h4log : (k : ℝ) / 2 + 1 ≤ 4 * Real.log (N : ℝ) := by nlinarith
  have hc_mul : c * Real.log (N : ℝ) ≤ (N : ℝ) * starDiscrepancy vdc N := by
    rw [ge_iff_le, mul_div_assoc', div_le_iff₀ hN_pos] at hD
    linarith
  nlinarith

/-- **Resolution of Open Problem 16 (arXiv:1407.2380v1)**:
The one-dimensional star discrepancy constant `c^*` satisfies
`c^* ≥ 187 / (4200 * log 2) > 642 / 10000 = 0.0642 > 0.06015`,
strictly improving Béjian's (1982) lower bound `0.06015...`. -/
theorem open_problem_16_resolved :
    (6015 / 100000 : ℝ) < (642 / 10000 : ℝ) ∧
    (642 / 10000 : ℝ) < 187 / (4200 * Real.log 2) ∧
    187 / (4200 * Real.log 2) ≤ starDiscrepancyConstant := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · exact le_csSup bddAbove_validStarDiscrepancyLowerBounds star_discrepancy_lower_bound_exact

end ARXM30146
