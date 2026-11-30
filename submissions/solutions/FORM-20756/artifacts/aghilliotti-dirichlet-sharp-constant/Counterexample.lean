import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped BigOperators

namespace DirichletSharp

noncomputable def s (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1) / 4
noncomputable def frequency (n : ℕ) : ℝ := s n ^ 2
noncomputable def coefficient (n : ℕ) : ℝ := Real.exp (s n - 1)
noncomputable def weight (v : ℝ) : ℝ := 1 + Real.sqrt v
noncomputable def h (v : ℝ) : ℝ := Real.exp (4 * v)
noncomputable def term (t : ℝ) (n : ℕ) : ℝ := Real.exp (s n - 1 - s n ^ 2 / t)

theorem coefficient_bound (n : ℕ) :
    coefficient n ≤ Real.exp (frequency n / weight (frequency n)) := by
  have hn : 0 ≤ s n :=
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num)
  have hpos : 0 < 1 + s n := by linarith
  unfold coefficient frequency weight
  rw [Real.sqrt_sq hn, Real.exp_le_exp, le_div_iff₀ hpos]
  nlinarith

theorem s_tendsto : Tendsto s atTop atTop := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  exact (Real.tendsto_log_atTop.comp hcast).atTop_div_const (by norm_num)

theorem term_summable (t : ℝ) (ht : 0 < t) : Summable (term t) := by
  have hpow : Summable (fun n : ℕ => ((((n : ℝ) + 1) ^ 2)⁻¹)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr
        ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide))
  apply hpow.of_norm_bounded_eventually_nat
  filter_upwards [s_tendsto.eventually_ge_atTop (9*t)] with n hn
  have hmul : 9 * s n * t ≤ s n ^ 2 := by
    have hs : 0 ≤ s n := by nlinarith
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hn)]
  have hdiv : 9 * s n ≤ s n ^ 2 / t := (le_div_iff₀ ht).mpr hmul
  rw [term, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (s n - 1 - s n ^ 2 / t) ≤ Real.exp (-(2 * (4 * s n))) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = ((((n : ℝ) + 1) ^ 2)⁻¹) := by
      have hs : 4 * s n = Real.log ((n : ℝ) + 1) := by unfold s; ring
      rw [hs, Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]

theorem term_upper (t : ℝ) (ht : 0 < t) (n : ℕ) :
    term t n ≤ Real.exp (t / 4 - 1) := by
  apply Real.exp_le_exp.mpr
  have heq : t / 4 - 1 - (s n - 1 - s n ^ 2 / t) = (s n - t / 2)^2 / t := by
    field_simp
    ring
  linarith [div_nonneg (sq_nonneg (s n - t / 2)) ht.le]

private theorem term_lower (t : ℝ) (ht : 1 ≤ t) (n : ℕ)
    (hl : 5*t/2 ≤ s n) (hu : s n ≤ 5*t/2 + 1) :
    Real.exp (-(15/4)*t - 7) ≤ term t n := by
  have ht0 : 0 < t := by linarith
  have hs : 0 ≤ s n := by linarith
  have hu0 : 0 ≤ 5*t/2+1 := by linarith
  have hsq : s n ^ 2 ≤ (5*t/2+1)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 5*t/2+1+s n by linarith)]
  have hb : s n ^ 2 / t ≤ (25/4)*t+6 := by
    apply (div_le_iff₀ ht0).mpr
    nlinarith
  apply Real.exp_le_exp.mpr
  linarith

theorem total_lower (t : ℝ) (ht : 1 ≤ t) :
    Real.exp ((25/4)*t - 7) ≤ ∑' n, term t n := by
  let A := Real.exp (10*t)
  let k := Nat.ceil A
  let block := Finset.Ico k (2*k)
  have hA : 1 ≤ A := Real.one_le_exp (by linarith)
  have hk0 : A ≤ (k : ℝ) := Nat.le_ceil A
  have hk1 : (k : ℝ) ≤ A + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ A)).le
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have hk2 : 2*(k : ℝ) ≤ Real.exp (10*t+4) := by
    rw [Real.exp_add]
    change 2*(k : ℝ) ≤ A * Real.exp 4
    nlinarith [mul_nonneg (show 0 ≤ A by positivity) (sub_nonneg.mpr h4)]
  have hb (n : ℕ) (hn : n ∈ block) : Real.exp (-(15/4)*t - 7) ≤ term t n := by
    have hn' := Finset.mem_Ico.mp hn
    have hcastLo : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show k ≤ n+1 by omega)
    have hcastHi : (n : ℝ) + 1 ≤ 2*(k : ℝ) := by exact_mod_cast (show n+1 ≤ 2*k by omega)
    have hlogLo := Real.log_le_log (Real.exp_pos (10*t)) (hk0.trans hcastLo)
    have hlogHi := Real.log_le_log (by positivity : 0 < (n : ℝ)+1) (hcastHi.trans hk2)
    change Real.log (Real.exp (10*t)) ≤ _ at hlogLo
    rw [Real.log_exp] at hlogLo hlogHi
    apply term_lower t ht n <;> unfold s <;> linarith
  have hcard : block.card = k := by
    dsimp [block]
    rw [Nat.card_Ico]
    omega
  have ht0 : 0 < t := by linarith
  calc
    Real.exp ((25/4)*t - 7) = A * Real.exp (-(15/4)*t - 7) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (k : ℝ) * Real.exp (-(15/4)*t - 7) :=
      mul_le_mul_of_nonneg_right hk0 (Real.exp_pos _).le
    _ = ∑ _n ∈ block, Real.exp (-(15/4)*t - 7) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ n ∈ block, term t n := Finset.sum_le_sum hb
    _ ≤ ∑' n, term t n := Summable.sum_le_tsum block
      (fun n _ => (Real.exp_pos _).le) (term_summable t ht0)

noncomputable def count (v : ℝ) : ℕ := Nat.floor (Real.exp (4 * Real.sqrt v))

/-- The counted indices are exactly the initial interval of this length. -/
theorem frequency_counted (v : ℝ) (hv : 0 ≤ v) (n : ℕ) :
    frequency n ≤ v ↔ n < count v := by
  have hn0 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs0 : 0 ≤ s n := div_nonneg (Real.log_nonneg hn0) (by norm_num)
  have hr0 := Real.sqrt_nonneg v
  have hsq := Real.sq_sqrt hv
  have hfreq : frequency n ≤ v ↔ s n ≤ Real.sqrt v := by
    change s n ^ 2 ≤ v ↔ _
    constructor
    · intro hh
      by_contra! hbad
      nlinarith [mul_pos (sub_pos.mpr hbad) (show 0 < s n + Real.sqrt v by linarith)]
    · intro hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ s n + Real.sqrt v by linarith)]
  rw [hfreq]
  have hlog : s n ≤ Real.sqrt v ↔ Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt v := by
    unfold s
    constructor <;> intro hh <;> linarith
  rw [hlog, Real.log_le_iff_le_exp (by positivity)]
  change ((n : ℝ) + 1 ≤ _) ↔ n + 1 ≤ Nat.floor _
  rw [Nat.le_floor_iff (Real.exp_pos _).le, Nat.cast_add, Nat.cast_one]

noncomputable def proposedRatio (v : ℝ) : ℝ := Real.log (count v : ℝ) / (4 * weight v)

private theorem proposedRatio_bounds (v : ℝ) (hv : 1 ≤ v) :
    0 ≤ 1 - proposedRatio v ∧ 1 - proposedRatio v ≤ 2 / weight v := by
  let y := Real.sqrt v
  let E := Real.exp (4*y)
  have hy : 1 ≤ y := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv
  have hEpos : 0 < E := Real.exp_pos _
  have hE : 2 ≤ E := by
    have hh := Real.add_one_le_exp (4*y)
    linarith
  have hf1 : (count v : ℝ) ≤ E := Nat.floor_le hEpos.le
  have hf2 : E < (count v : ℝ) + 1 := Nat.lt_floor_add_one E
  have hf3 : 0 < (count v : ℝ) := by linarith
  have he4 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have hdown : Real.exp (4*(y-1)) ≤ E/2 := by
    rw [show 4*(y-1) = 4*y-4 by ring, Real.exp_sub]
    exact div_le_div_of_nonneg_left hEpos.le (by norm_num) he4
  have hlow := Real.log_le_log (Real.exp_pos (4*(y-1)))
    (hdown.trans (by linarith : E/2 ≤ (count v : ℝ)))
  have hhigh := Real.log_le_log hf3 hf1
  rw [Real.log_exp] at hlow
  change Real.log (count v : ℝ) ≤ Real.log (Real.exp (4*y)) at hhigh
  rw [Real.log_exp] at hhigh
  have hw : 0 < weight v := by unfold weight; positivity
  have hun : proposedRatio v ≤ 1 := by
    unfold proposedRatio
    apply (div_le_iff₀ (by positivity : 0 < 4 * weight v)).mpr
    change Real.log (count v : ℝ) ≤ 1 * (4 * (1+y))
    linarith
  refine ⟨sub_nonneg.mpr hun, ?_⟩
  have hres : 1-proposedRatio v = (4*weight v-Real.log (count v : ℝ))/(4*weight v) := by
    unfold proposedRatio
    field_simp
  rw [hres]
  apply (div_le_iff₀ (by positivity : 0 < 4 * weight v)).mpr
  have hr : (2/weight v) * (4 * weight v) = 8 := by
    field_simp
    ring
  rw [hr]
  change 4 * (1+y) - Real.log (count v : ℝ) ≤ 8
  linarith

theorem proposed_ratio_tendsto_one : Tendsto proposedRatio atTop (nhds 1) := by
  have hw : Tendsto weight atTop atTop := by
    convert (Real.tendsto_sqrt_atTop.atTop_add (tendsto_const_nhds (x := 1))) using 1
    funext v
    simp [weight, add_comm]
  have h2 : Tendsto (fun v => (2 : ℝ) / weight v) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hw
  have he : ∀ᶠ v : ℝ in atTop, 1 ≤ v := eventually_ge_atTop 1
  have hgap := squeeze_zero' (he.mono fun v hv => (proposedRatio_bounds v hv).1)
    (he.mono fun v hv => (proposedRatio_bounds v hv).2) h2
  simpa using hgap.const_sub (1 : ℝ)

theorem condition5 (l₁ l₂ : ℕ → ℝ) (hnon : ∀ n, 0 ≤ l₁ n)
    (h₂ : Tendsto l₂ atTop atTop) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) < l₁ n + h (l₂ n * weight (frequency n)) := by
  filter_upwards [h₂.eventually_ge_atTop 1] with n hn
  have hs0 : 0 ≤ s n :=
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num)
  have hlarge : (n : ℝ) + 1 ≤ h (l₂ n * weight (frequency n)) := by
    unfold h frequency weight
    rw [Real.sqrt_sq hs0, ← Real.exp_log (by positivity : 0 < (n : ℝ) + 1)]
    apply Real.exp_le_exp.mpr
    have hs1 : Real.log ((n : ℝ) + 1) = 4 * s n := by unfold s; ring
    rw [hs1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 1 + s n by linarith)]
  linarith [hnon n]

private noncomputable def logRatio (n : ℕ) : ℝ := Real.log (n : ℝ) / Real.log ((n : ℝ)+1)

private theorem logRatio_tendsto : Tendsto logRatio atTop (nhds 1) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hlog := Real.tendsto_log_atTop.comp hcast
  have htop : Tendsto (fun n : ℕ => (1 : ℝ) / Real.log ((n : ℝ)+1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hbounds : ∀ᶠ n : ℕ in atTop,
      0 ≤ 1 - logRatio n ∧ 1 - logRatio n ≤ 1 / Real.log ((n : ℝ)+1) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ) := by linarith
    have hlpos : 0 < Real.log ((n : ℝ)+1) := Real.log_pos (by linarith)
    have hl := Real.log_le_log hpos (show (n : ℝ) ≤ (n : ℝ)+1 by linarith)
    have hu := Real.log_le_log (by positivity : 0 < (n : ℝ)+1)
      (show (n : ℝ)+1 ≤ 2*(n : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hpos.ne'] at hu
    have htwo : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by
      linarith [Real.add_one_le_exp 1])
    have heq : 1-logRatio n = (Real.log ((n : ℝ)+1)-Real.log (n : ℝ)) /
        Real.log ((n : ℝ)+1) := by unfold logRatio; field_simp
    rw [heq]
    exact ⟨div_nonneg (sub_nonneg.mpr hl) hlpos.le,
      (div_le_div_iff_of_pos_right hlpos).mpr (by linarith)⟩
  have hgap := squeeze_zero' (hbounds.mono fun _ hn => hn.1)
    (hbounds.mono fun _ hn => hn.2) htop
  simpa using hgap.const_sub (1 : ℝ)

/-- The limit q in the article's growth condition (7). -/
theorem frequency_density_limit :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / frequency n * weight (frequency n))
      atTop (nhds 4) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / s n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop s_tendsto
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hlim : Tendsto (fun n => 4 * logRatio n * (1 + 1 / s n)) atTop (nhds 4) := by
    simpa using ((tendsto_const_nhds (x := (4 : ℝ))).mul logRatio_tendsto).mul hs
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log ((n : ℝ)+1) := Real.log_pos (by linarith)
  have h_s : 0 < s n := div_pos hlog (by norm_num)
  unfold frequency weight logRatio
  rw [Real.sqrt_sq h_s.le]
  unfold s
  field_simp
  ring

noncomputable def summand (z : ℂ) (n : ℕ) : ℂ :=
  (coefficient n : ℂ) * Complex.exp (z * (frequency n : ℂ))

noncomputable def series (z : ℂ) : ℂ := ∑' n, summand z n

theorem norm_summand (z : ℂ) (hz : z.re < 0) (n : ℕ) :
    ‖summand z n‖ = term (-1/z.re) n := by
  unfold summand
  rw [norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (show 0 < coefficient n from Real.exp_pos _)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  unfold coefficient frequency term
  rw [← Real.exp_add]
  congr 1
  field_simp [ne_of_lt hz]
  ring

theorem absolute_convergence (z : ℂ) (hz : z.re < 0) :
    Summable (fun n => ‖summand z n‖) := by
  have ht : 0 < -1 / z.re := div_pos_of_neg_of_neg (by norm_num) hz
  simpa only [norm_summand z hz] using term_summable (-1 / z.re) ht

theorem real_axis_value (t : ℝ) :
    series (((-1/t : ℝ) : ℂ)) = ((∑' n, term t n : ℝ) : ℂ) := by
  rw [series, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [summand, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  unfold coefficient frequency term
  rw [← Real.exp_add]
  congr 1
  ring

noncomputable def maximalTerm (t : ℝ) : ℝ := sSup (Set.range (term t))

/-- The value on the real axis exceeds the predicted bound with c=5/4. -/
theorem defeats_conjectured_constant (t : ℝ) (ht : 6 < t) :
    maximalTerm t * h ((5/4)*t) < ‖series (((-1/t : ℝ) : ℂ))‖ := by
  have ht0 : t > 0 := by linarith
  have hu : maximalTerm t ≤ Real.exp (t/4-1) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    exact term_upper t ht0 n
  rw [real_axis_value t, Complex.norm_real, Real.norm_eq_abs]
  have hsum : 0 ≤ ∑' n, term t n := tsum_nonneg (fun n => (Real.exp_pos _).le)
  rw [abs_of_nonneg hsum]
  calc
    maximalTerm t * h ((5/4)*t) ≤ Real.exp (t/4-1) * h ((5/4)*t) :=
      mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
    _ = Real.exp ((21/4)*t-1) := by
      rw [h, ← Real.exp_add]
      congr 1
      ring
    _ < Real.exp ((25/4)*t-7) := Real.exp_lt_exp.mpr (by linarith)
    _ ≤ ∑' n, term t n := total_lower t (by linarith)

theorem frequency_zero : frequency 0 = 0 := by simp [frequency, s]

theorem frequency_strictMono : StrictMono frequency := by
  intro m n hmn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlt : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hlog := Real.strictMonoOn_log
    (Set.mem_Ioi.mpr (by positivity : 0 < (m : ℝ)+1))
    (Set.mem_Ioi.mpr (by positivity : 0 < (n : ℝ)+1))
    (show (m : ℝ) + 1 < (n : ℝ) + 1 by linarith)
  have hslt : s m < s n := by unfold s; linarith
  have hs0 : 0 ≤ s m := div_nonneg (Real.log_nonneg hm1) (by norm_num)
  have hs1 : 0 < s n + s m := by linarith
  unfold frequency
  nlinarith [mul_pos (sub_pos.mpr hslt) hs1]

theorem frequency_tendsto : Tendsto frequency atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [s_tendsto.eventually_ge_atTop (max a 1)] with n hn
  have h1 : 1 ≤ s n := (le_max_right a 1).trans hn
  have ha : a ≤ s n := (le_max_left a 1).trans hn
  unfold frequency
  nlinarith [mul_nonneg (show 0 ≤ s n by linarith) (show 0 ≤ s n - 1 by linarith)]

theorem coefficients_unbounded : Tendsto coefficient atTop atTop := by
  have hr : Tendsto (fun n => s n - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      s_tendsto.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  exact Real.tendsto_exp_atTop.comp hr

/-- No left neighborhood of zero satisfies the proposed eventual estimate. -/
theorem no_eventual_bound :
    ¬ ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      ‖series (((-1/t : ℝ) : ℂ))‖ < maximalTerm t * h ((5/4)*t) := by
  rintro ⟨T, hT⟩
  let t : ℝ := max T 7
  have ht : 6 < t := (by norm_num : (6 : ℝ) < 7).trans_le (le_max_right T 7)
  exact (not_lt_of_ge (defeats_conjectured_constant t ht).le) (hT t (le_max_left T 7))

theorem weight_ratio_strictMono :
    StrictMonoOn (fun v : ℝ => v / weight v) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  let x := Real.sqrt a
  let y := Real.sqrt b
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hxy : x < y := (Real.sqrt_lt_sqrt_iff ha0).mpr hab
  change a / (1 + x) < b / (1 + y)
  apply (div_lt_div_iff₀ (by linarith : 0 < 1+x) (by linarith : 0 < 1+y)).mpr
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha0
  have hy2 : y ^ 2 = b := Real.sq_sqrt hb0
  rw [← hx2, ← hy2]
  have heq : y^2*(1+x)-x^2*(1+y) = (y-x)*(y+x+x*y) := by ring
  have hpos : 0 < y+x+x*y := by nlinarith [mul_nonneg hx hy]
  linarith [mul_pos (sub_pos.mpr hxy) hpos]

theorem weight_ratio_tendsto : Tendsto (fun v : ℝ => v / weight v) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (a+1),
    eventually_ge_atTop (0 : ℝ)] with v hv h0
  have hsq := Real.sq_sqrt h0
  have hs := Real.sqrt_nonneg v
  have ht : Real.sqrt v - 1 ≤ v / weight v := by
    apply (le_div_iff₀ (by unfold weight; positivity)).mpr
    unfold weight
    nlinarith
  exact (by linarith : a ≤ Real.sqrt v - 1).trans ht

end DirichletSharp
