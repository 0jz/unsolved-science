import Mathlib

/-! A self-adjoint counterexample to Problem 22 of arXiv:2410.00416v2. -/

noncomputable section

namespace WeightedContraction

abbrev Vec := Fin 3 → ℂ

def total (x : Vec) : ℂ := x 0 + x 1 + x 2

def projection (x : Vec) : Vec := fun _ => total x / 3

def form (x y : Vec) : ℂ := (total x / 3) * star (total y)

def evolution (q : ℂ) (x : Vec) : Vec :=
  fun i => x i - (1 - q) * projection x i

def semigroup (z : ℂ) : Vec → Vec := evolution (Complex.exp (-z))

def weightedNorm (g : Fin 3 → ℝ) (x : Vec) : ℝ :=
  max (g 0 * ‖x 0‖) (max (g 1 * ‖x 1‖) (g 2 * ‖x 2‖))

def energy (x : Vec) : ℝ :=
  Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (x 2)

theorem projection_idempotent (x : Vec) : projection (projection x) = projection x := by
  funext i
  simp only [projection, total]
  ring

theorem form_from_projection (x y : Vec) :
    form x y = ∑ i : Fin 3, projection x i * star (y i) := by
  simp only [Fin.sum_univ_three, projection, form, total, star_add]
  ring

theorem form_nonnegative (x : Vec) :
    form x x = ((Complex.normSq (total x) / 3 : ℝ) : ℂ) ∧ 0 ≤ (form x x).re := by
  have h : form x x = ((Complex.normSq (total x) / 3 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [form, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im] <;> ring
  exact ⟨h, by rw [h, Complex.ofReal_re]; exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)⟩

theorem semigroup_zero (x : Vec) : semigroup 0 x = x := by
  funext i
  simp [semigroup, evolution]

theorem semigroup_add (z w : ℂ) (x : Vec) :
    semigroup (z + w) x = semigroup z (semigroup w x) := by
  funext i
  simp only [semigroup, evolution, projection, total, neg_add, Complex.exp_add]
  ring

theorem analytic_entry (x : Vec) (i : Fin 3) :
    Differentiable ℂ (fun z => semigroup z x i) := by
  unfold semigroup evolution
  fun_prop

theorem generator_entry (x : Vec) (i : Fin 3) :
    HasDerivAt (fun z => semigroup z x i) (-projection x i) 0 := by
  unfold semigroup evolution
  convert (hasDerivAt_const (0 : ℂ) (x i)).sub
    (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      ((Complex.hasDerivAt_exp (-(0 : ℂ))).comp 0 ((hasDerivAt_id (0 : ℂ)).neg))).mul_const
        (projection x i)) using 1
  · rfl
  · simp

private lemma energy_evolution (q : ℂ) (x : Vec) :
    energy (evolution q x) =
      energy x + (Complex.normSq q - 1) * (Complex.normSq (total x) / 3) := by
  have re_three : (3 : ℂ).re = 3 := by norm_num
  have im_three : (3 : ℂ).im = 0 := by norm_num
  simp only [energy, evolution, projection, total, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.one_re, Complex.one_im, re_three, im_three,
    Complex.add_re, Complex.add_im]
  ring

theorem hilbert_contractivity (z : ℂ) (hz : 0 ≤ z.re) (x : Vec) :
    energy (semigroup z x) ≤ energy x := by
  rw [semigroup, energy_evolution, ← Complex.sq_norm, Complex.norm_exp, Complex.neg_re]
  have h : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsq : Real.exp (-z.re) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-z.re)]
  have hmul : (Real.exp (-z.re) ^ 2 - 1) * (Complex.normSq (total x) / 3) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq)
      (div_nonneg (Complex.normSq_nonneg _) (by norm_num))
  linarith

private lemma entry_bound (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (x y z : ℂ) (M : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖(1 - (a : ℂ)) * x - (a : ℂ) * y - (a : ℂ) * z‖ ≤ (1 + a) * M := by
  have h := norm_sub_le ((1 - (a : ℂ)) * x - (a : ℂ) * y) ((a : ℂ) * z)
  have h' := norm_sub_le ((1 - (a : ℂ)) * x) ((a : ℂ) * y)
  rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ha'), abs_of_nonneg ha] at h'
  push_cast at h'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at h
  have h0 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha')
  have h1 := mul_le_mul_of_nonneg_left hy ha
  have h2 := mul_le_mul_of_nonneg_left hz ha
  nlinarith only [h, h', h0, h1, h2]

private lemma real_time (t : ℝ) (x : Vec) (i : Fin 3) :
    semigroup (t : ℂ) x i =
      x i - (((1 - Real.exp (-t)) / 3 : ℝ) : ℂ) * total x := by
  simp only [semigroup, evolution, projection, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

theorem sup_bound (t : ℝ) (ht : 0 ≤ t) (x : Vec) :
    weightedNorm (fun _ => 1) (semigroup (t : ℂ) x) ≤
      (4 / 3 : ℝ) * weightedNorm (fun _ => 1) x := by
  let a := (1 - Real.exp (-t)) / 3
  let M := max ‖x 0‖ (max ‖x 1‖ ‖x 2‖)
  have ha : 0 ≤ a := by
    dsimp [a]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
  have ha' : a ≤ 1 / 3 := by dsimp [a]; linarith [Real.exp_pos (-t)]
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have h0 : ‖x 0‖ ≤ M := le_max_left _ _
  have h1 : ‖x 1‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ‖x 2‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hbound : (1 + a) * M ≤ (4 / 3 : ℝ) * M :=
    mul_le_mul_of_nonneg_right (by linarith) hM
  simp only [weightedNorm, one_mul]
  rw [max_le_iff, max_le_iff]
  have entry (i j k : Fin 3) (hsum : total x = x i + x j + x k)
      (hi : ‖x i‖ ≤ M) (hj : ‖x j‖ ≤ M) (hk : ‖x k‖ ≤ M) :
      ‖semigroup (t : ℂ) x i‖ ≤ (4 / 3 : ℝ) * M := by
    rw [real_time, hsum]
    change ‖x i - (a : ℂ) * (x i + x j + x k)‖ ≤ _
    rw [show x i - (a : ℂ) * (x i + x j + x k) =
      (1 - (a : ℂ)) * x i - (a : ℂ) * x j - (a : ℂ) * x k by ring]
    exact (entry_bound a ha (by linarith) _ _ _ _ hi hj hk).trans hbound
  exact ⟨entry 0 1 2 rfl h0 h1 h2,
    entry 1 0 2 (by unfold total; ring) h1 h0 h2,
    entry 2 0 1 (by unfold total; ring) h2 h0 h1⟩

theorem every_weight_expands (g : Fin 3 → ℝ) (hg : ∀ i, 0 < g i)
    (t : ℝ) (ht : 0 < t) : ∃ x : Vec, weightedNorm g x = 1 ∧
      1 < weightedNorm g (semigroup (t : ℂ) x) := by
  classical
  let h : Fin 3 → ℝ := fun i => (g i)⁻¹
  have hh (i : Fin 3) : 0 < h i := inv_pos.mpr (hg i)
  have ghi (i : Fin 3) : g i * h i = 1 := mul_inv_cancel₀ (ne_of_gt (hg i))
  let a := (1 - Real.exp (-t)) / 3
  have ha : 0 < a := by
    dsimp [a]
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)]
  have witness (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
      (hmin : h i ≤ h j) (hsum : ∀ x : Vec, total x = x i + x j + x k) :
      ∃ x : Vec, weightedNorm g x = 1 ∧ 1 < weightedNorm g (semigroup (t : ℂ) x) := by
    let x : Vec := fun l => ((if l = i then h l else -h l : ℝ) : ℂ)
    have w (l : Fin 3) : g l * ‖x l‖ = 1 := by
      dsimp [x]
      rw [Complex.norm_real, Real.norm_eq_abs]
      split
      · rw [abs_of_pos (hh l), ghi]
      · rw [abs_neg, abs_of_pos (hh l), ghi]
    have y : semigroup (t : ℂ) x i = ((h i + a * (h j + h k - h i) : ℝ) : ℂ) := by
      rw [real_time, hsum x]
      simp only [x, ite_true, eq_self, ite_eq_right hij.symm, ite_eq_right hik.symm,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg]
      change _ - (a : ℂ) * _ = _
      ring
    have hval : h i < h i + a * (h j + h k - h i) := by
      linarith [mul_pos ha (show 0 < h j + h k - h i by linarith [hh k])]
    have houtput : 1 < g i * ‖semigroup (t : ℂ) x i‖ := by
      rw [y, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((hh i).trans hval), ← ghi i]
      exact mul_lt_mul_of_pos_left hval (hg i)
    have lower (z : Vec) (l : Fin 3) : g l * ‖z l‖ ≤ weightedNorm g z := by
      fin_cases l
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨x, by simp only [weightedNorm, w, max_self], houtput.trans_le (lower _ i)⟩
  rcases le_total (h 0) (h 1) with h01 | h10
  · exact witness 0 1 2 (by decide) (by decide) h01 (fun _ => rfl)
  · exact witness 1 0 2 (by decide) (by decide) h10 (by intro x; unfold total; ring)

theorem problem22_counterexample :
    (∀ t : ℝ, 0 ≤ t → ∀ x : Vec,
      weightedNorm (fun _ => 1) (semigroup (t : ℂ) x) ≤
        (4 / 3 : ℝ) * weightedNorm (fun _ => 1) x) ∧
    ¬ ∃ g : Fin 3 → ℝ, (∀ i, 0 < g i) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : Vec,
        weightedNorm g (semigroup (t : ℂ) x) ≤ weightedNorm g x := by
  refine ⟨sup_bound, ?_⟩
  rintro ⟨g, hg, h⟩
  obtain ⟨x, hx, hbad⟩ := every_weight_expands g hg 1 zero_lt_one
  have hle := h 1 zero_le_one x
  rw [hx] at hle
  exact (not_lt_of_ge hle) hbad

end WeightedContraction
