import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ARXM30151

noncomputable section

open Real Set Filter
open scoped Interval

/-- The scalar curvature bounds on the gradient. -/
def Sector (μ L : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → μ * (y - x) ≤ g y - g x ∧ g y - g x ≤ L * (y - x)

def Admissible (μ L : ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Sector μ L (deriv f)

def HeavyBall (γ β : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ t, x (t + 2) = x (t + 1) - γ * deriv f (x (t + 1)) +
    β * (x (t + 1) - x t)

private def cone (μ L x g t : ℝ) : ℝ :=
  min (g + μ * (t - x)) (g + L * (t - x))

private theorem cone_left {μ L : ℝ} (h : μ ≤ L) {x g t : ℝ} (ht : t ≤ x) :
    cone μ L x g t = g + L * (t - x) := by
  apply min_eq_right
  exact add_le_add_right (mul_le_mul_of_nonpos_right h (sub_nonpos.mpr ht)) g

private theorem cone_right {μ L : ℝ} (h : μ ≤ L) {x g t : ℝ} (ht : x ≤ t) :
    cone μ L x g t = g + μ * (t - x) := by
  apply min_eq_left
  exact add_le_add_right (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht)) g

private theorem cone_sector {μ L : ℝ} (hm : μ ≤ L) (a b : ℝ) :
    Sector μ L (cone μ L a b) := by
  intro x y h
  by_cases hy : y ≤ a
  · rw [cone_left hm (h.trans hy), cone_left hm hy]
    have := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)
    constructor <;> linarith
  by_cases hx : a ≤ x
  · rw [cone_right hm hx, cone_right hm (hx.trans h)]
    have := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)
    constructor <;> linarith
  rw [cone_left hm (le_of_not_ge hx), cone_right hm (le_of_not_ge hy)]
  have hx' := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (le_of_not_ge hx))
  have hy' := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (le_of_not_ge hy))
  constructor <;> linarith

private theorem sector_lipschitz {μ L : ℝ} {g : ℝ → ℝ} (hμ : 0 ≤ μ) (hm : μ ≤ L)
    (hg : Sector μ L g) : LipschitzWith ⟨L, hμ.trans hm⟩ g := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (g x) (g y) ≤ L * dist x y
  simp only [Real.dist_eq]
  have aux (a b : ℝ) (hab : a ≤ b) :
      |g b - g a| ≤ L * |b - a| := by
    have h := hg a b hab
    rw [abs_of_nonneg (le_trans (mul_nonneg hμ (sub_nonneg.mpr hab)) h.1),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h.2
  rcases le_total y x with h | h
  · exact aux y x h
  · rw [abs_sub_comm (g x), abs_sub_comm x]
    exact aux x y h

private theorem tangent_of_monotone_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hm : Monotone (deriv f)) (x y : ℝ) : f x + deriv f x * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    have hmul := mul_le_mul_of_nonneg_right (hm hc.1.le) (sub_nonneg.mpr h.le)
    have he' := (eq_div_iff (sub_ne_zero.mpr h.ne.symm)).mp he
    linarith
  · simp
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    have hmul := mul_le_mul_of_nonneg_right (hm hc.2.le) (sub_nonneg.mpr h.le)
    have he' := (eq_div_iff (sub_ne_zero.mpr h.ne.symm)).mp he
    linarith

private theorem quadratic_derivative (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c / 2 * t ^ 2) (c * x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul (c / 2) using 1 <;> simp <;> ring

/-- The standard first-order strong convexity and smoothness inequalities. -/
theorem admissible_first_order {μ L : ℝ} {f : ℝ → ℝ} (hf : Admissible μ L f) (x y : ℝ) :
    μ / 2 * (y - x) ^ 2 ≤ f y - f x - deriv f x * (y - x) ∧
      f y - f x - deriv f x * (y - x) ≤ L / 2 * (y - x) ^ 2 := by
  let lo (t : ℝ) := f t - μ / 2 * t ^ 2
  let hi (t : ℝ) := L / 2 * t ^ 2 - f t
  have hlo (t : ℝ) : HasDerivAt lo (deriv f t - μ * t) t :=
    ((hf.1 t).hasDerivAt).sub (quadratic_derivative μ t)
  have hhi (t : ℝ) : HasDerivAt hi (L * t - deriv f t) t :=
    (quadratic_derivative L t).sub ((hf.1 t).hasDerivAt)
  have ml : Monotone (deriv lo) := by
    intro a b hab
    rw [(hlo a).deriv, (hlo b).deriv]
    linarith [(hf.2 a b hab).1]
  have mh : Monotone (deriv hi) := by
    intro a b hab
    rw [(hhi a).deriv, (hhi b).deriv]
    linarith [(hf.2 a b hab).2]
  have hl := tangent_of_monotone_deriv (fun t => (hlo t).differentiableAt) ml x y
  have hh := tangent_of_monotone_deriv (fun t => (hhi t).differentiableAt) mh x y
  rw [(hlo x).deriv] at hl
  rw [(hhi x).deriv] at hh
  dsimp [lo] at hl
  dsimp [hi] at hh
  constructor <;> nlinarith

private theorem admissible_minimum {μ L : ℝ} {f : ℝ → ℝ} (hμ : 0 < μ) (hm : μ ≤ L)
    (hf : Admissible μ L f) : ∃ x, ∀ y, f x ≤ f y := by
  let t := (|deriv f 0| + 1) / μ
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp : μ * t = |deriv f 0| + 1 := by dsimp [t]; field_simp
  have hneg : deriv f (-t) ≤ 0 := by
    have h := (hf.2 (-t) 0 (by linarith)).1
    rw [zero_sub, neg_neg, hp] at h
    linarith [le_abs_self (deriv f 0)]
  have hpos : 0 ≤ deriv f t := by
    have h := (hf.2 0 t ht).1
    rw [sub_zero, hp] at h
    linarith [neg_abs_le (deriv f 0)]
  have hc := (sector_lipschitz hμ.le hm hf.2).continuous
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -t ≤ t by linarith) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (deriv f (-t)) (deriv f t) from ⟨hneg, hpos⟩)
  refine ⟨x, fun y => ?_⟩
  have h := (admissible_first_order hf x y).1
  rw [hx, zero_mul, sub_zero] at h
  exact sub_nonneg.mp ((mul_nonneg (by positivity) (sq_nonneg (y - x))).trans h)

private theorem interpolate {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ L : ℝ} (hμ : 0 ≤ μ) (hm : μ ≤ L) (p v : ι → ℝ)
    (hdata : ∀ i j, p i ≤ p j →
      μ * (p j - p i) ≤ v j - v i ∧ v j - v i ≤ L * (p j - p i)) :
    ∃ f, Admissible μ L f ∧ ∀ i, deriv f (p i) = v i := by
  classical
  let s (t : ℝ) := Finset.univ.image (fun i => cone μ L (p i) (v i) t)
  have hs (t : ℝ) : (s t).Nonempty := Finset.univ_nonempty.image _
  let g (t : ℝ) := (s t).max' (hs t)
  have hmem (t : ℝ) : ∃ i, cone μ L (p i) (v i) t = g t := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem (s t) (hs t))
    exact ⟨i, hi⟩
  have hle (i : ι) (t : ℝ) : cone μ L (p i) (v i) t ≤ g t :=
    Finset.le_max' (s t) (cone μ L (p i) (v i) t)
      (Finset.mem_image_of_mem (fun j => cone μ L (p j) (v j) t) (Finset.mem_univ i))
  have hg : Sector μ L g := by
    intro x y hxy
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨j, hj⟩ := hmem y
    constructor
    · have h1 := (cone_sector hm (p i) (v i) x y hxy).1
      have h2 := hle i y
      linarith
    · have h1 := (cone_sector hm (p j) (v j) x y hxy).2
      have h2 := hle j x
      linarith
  have hc : Continuous g := (sector_lipschitz hμ hm hg).continuous
  let f (t : ℝ) := ∫ x in (0 : ℝ)..t, g x
  have hf (t : ℝ) : HasDerivAt f (g t) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd : deriv f = g := funext fun t => (hf t).deriv
  refine ⟨f, ⟨fun t => (hf t).differentiableAt, hd ▸ hg⟩, ?_⟩
  intro j
  rw [hd]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hmem (p j)
    rw [← hi]
    rcases le_total (p j) (p i) with h | h
    · rw [cone_left hm h]
      linarith [(hdata j i h).2]
    · rw [cone_right hm h]
      linarith [(hdata i j h).1]
  · have h := hle j (p j)
    simpa [cone] using h

private def angle (K : ℕ) (n : ℕ) : ℝ := (2 * n + 1 / 2) * (π / K)
private def position (K n : ℕ) : ℝ := cos (angle K n)
private def velocity (K n : ℕ) : ℝ := sin (angle K n)
private def θ (K : ℕ) : ℝ := 2 * π / K

private theorem angle_succ (K n : ℕ) : angle K (n + 1) = angle K n + θ K := by
  simp [angle, θ, Nat.cast_add]
  ring

private theorem angle_period {K : ℕ} (hK : 0 < K) (n : ℕ) :
    angle K (n + K) = angle K n + 2 * π := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
  simp only [angle, Nat.cast_add]
  field_simp
  ring

private theorem pos_period {K : ℕ} (hK : 0 < K) : Function.Periodic (position K) K :=
  fun n => by simp [position, angle_period hK n]

private theorem vel_period {K : ℕ} (hK : 0 < K) : Function.Periodic (velocity K) K :=
  fun n => by simp [velocity, angle_period hK n]

private theorem phase_bound {K : ℕ} (hK : 4 ≤ K) (i j : ℕ) :
    sin (π / (2 * K)) ≤ |sin ((angle K i + angle K j) / 2)| := by
  let d := 2 * K
  let n := 2 * (i + j) + 1
  let r := n % d
  let q := n / d
  have hd : 0 < d := by dsimp [d]; omega
  have hr_lt : r < d := Nat.mod_lt n hd
  have hr_pos : 0 < r := by
    have hodd : r % 2 = 1 := by
      change (n % (2 * K)) % 2 = 1
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 K)]
      dsimp [n]
      omega
    omega
  have hn : r + d * q = n := Nat.mod_add_div n d
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hnr : (r : ℝ) + (2 * K : ℝ) * q = n := by
    exact_mod_cast hn
  have hangle : (angle K i + angle K j) / 2 =
      (r : ℝ) * (π / (2 * K)) + q * π := by
    have hn' : (n : ℝ) = 2 * ((i : ℝ) + j) + 1 := by simp [n]
    calc
      _ = (2 * ((i : ℝ) + j) + 1) * (π / (2 * K)) := by
        unfold angle
        field_simp
        ring
      _ = (n : ℝ) * (π / (2 * K)) := by rw [hn']
      _ = _ := by rw [← hnr]; field_simp
  rw [hangle, sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let a := π / (2 * K : ℝ)
  change sin a ≤ |sin ((r : ℝ) * a)|
  have ha : 0 < a := div_pos pi_pos (by positivity)
  have hprod : (2 * K : ℝ) * a = π := by dsimp [a]; field_simp
  have rlo : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
  have rhi : (r : ℝ) ≤ 2 * K - 1 := by
    have hh : r + 1 ≤ 2 * K := hr_lt
    have hh' : (r : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hh
    linarith
  have hlo : a ≤ (r : ℝ) * a := by nlinarith
  have hhi : (r : ℝ) * a ≤ π - a := by nlinarith
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  by_cases hh : (r : ℝ) * a ≤ π / 2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hh hlo
  · rw [← sin_pi_sub ((r : ℝ) * a)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith) (by linarith)

private theorem chord_bound {K : ℕ} (hK : 4 ≤ K) (i j : ℕ) :
    |sin (θ K) * (velocity K j - velocity K i)| ≤
      4 * |position K j - position K i| := by
  let a := π / (2 * K : ℝ)
  let m := (angle K j + angle K i) / 2
  let v := (angle K j - angle K i) / 2
  have hp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have ha : 0 < a := div_pos pi_pos (by positivity)
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have ha' : a ≤ π := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).2 (by nlinarith [pi_pos])
  have hs : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.le ha'
  have habs (u : ℝ) : |sin (2 * u)| ≤ 2 * |sin u| := by
    rw [sin_two_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |sin u| * |cos u| ≤ 2 * |sin u| * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one u) (by positivity)
      _ = _ := by ring
  have hθ : θ K = 2 * (2 * a) := by simp [θ, a]; ring
  have hsin : |sin (θ K)| ≤ 4 * sin a := by
    rw [hθ]
    have h₁ := habs (2 * a)
    have h₂ := habs a
    rw [abs_of_nonneg hs] at h₂
    linarith
  have hm : sin a ≤ |sin m| := phase_bound hK j i
  unfold position velocity
  rw [sin_sub_sin, cos_sub_cos]
  change |sin (θ K) * (2 * sin v * cos m)| ≤ 4 * |(-2) * sin m * sin v|
  simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    |sin (θ K)| * (2 * |sin v| * |cos m|) ≤
        (4 * |sin m|) * (2 * |sin v| * 1) :=
      mul_le_mul (hsin.trans (mul_le_mul_of_nonneg_left hm (by norm_num)))
        (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

private def α (β : ℝ) (K : ℕ) : ℝ := (1 + β) * (1 - cos (θ K))

private theorem pick_period {β H : ℝ} (hb : 0 < 1 + β)
    (hH : 0 < H) (hu : H < 2 * (1 + β)) :
    ∃ K : ℕ, 4 ≤ K ∧ H / 8 < α β K ∧ α β K ≤ H / 2 := by
  let K (n : ℕ) := 4 * 2 ^ n
  let a (n : ℕ) := α β (K n)
  have hk (n : ℕ) : 4 ≤ K n := by
    dsimp [K]
    have : 0 < 2 ^ n := by positivity
    omega
  have ha0 : a 0 = 1 + β := by
    have hθ0 : θ (K 0) = π / 2 := by norm_num [θ, K]; ring
    simp [a, α, hθ0]
  have hstep (n : ℕ) : a n / 4 ≤ a (n + 1) ∧ a (n + 1) ≤ a n / 2 := by
    have hk2 : K (n + 1) = 2 * K n := by simp [K, pow_succ]; ring
    have hk' : (4 : ℝ) ≤ K n := by exact_mod_cast hk n
    have hp : (0 : ℝ) < K n := by linarith
    have hθ : θ (K n) = 2 * θ (K (n + 1)) := by
      rw [hk2, θ, θ]
      push_cast
      field_simp
    have hθlo : 0 ≤ θ (K (n + 1)) := by
      unfold θ
      positivity
    have hθhi : θ (K (n + 1)) ≤ π / 2 := by
      have hk'' : (4 : ℝ) ≤ K (n + 1) := by exact_mod_cast hk (n + 1)
      unfold θ
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < K (n + 1))).2
      nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hk'')]
    have hc₁ := cos_nonneg_of_mem_Icc (show θ (K (n + 1)) ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [pi_pos], hθhi⟩)
    have hc₂ := cos_le_one (θ (K (n + 1)))
    have han : 0 ≤ a (n + 1) := mul_nonneg hb.le (sub_nonneg.mpr hc₂)
    have hid : a n = 2 * (1 + cos (θ (K (n + 1)))) * a (n + 1) := by
      simp only [a, α]
      conv_lhs => rw [hθ, cos_two_mul]
      ring
    constructor <;> nlinarith [mul_nonneg hc₁ han, mul_nonneg (sub_nonneg.mpr hc₂) han]
  have hbound (n : ℕ) : a n ≤ (1 + β) * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [ha0]
    | succ n ih =>
      rw [pow_succ]
      linarith [(hstep n).2]
  have hex : ∃ n, a n ≤ H / 2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hH) hb)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, (hbound n).trans (lt_of_lt_of_eq
      (mul_lt_mul_of_pos_left hn hb) (by field_simp)).le⟩
  have hn : a (Nat.find hex) ≤ H / 2 := Nat.find_spec hex
  have hnz : Nat.find hex ≠ 0 := fun he => by rw [he, ha0] at hn; linarith
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hnz
  have hprev := Nat.find_min hex (show n < Nat.find hex by omega)
  rw [he] at hn
  exact ⟨K (n + 1), hk _, by linarith [(hstep n).1], hn⟩

private theorem projected_cycle {μ L γ β : ℝ} (hμ : 0 < μ) (hm : μ ≤ L)
    (hγ : 0 < γ) (hb : 0 < 1 + β) (hb' : β < 1)
    (hlarge : 64 * (1 - β) ≤ γ * L) (hstable : γ * L < 2 * (1 + β))
    (hsmall : μ ≤ L / 16) :
    ∃ (f : ℝ → ℝ) (x : ℕ → ℝ) (K : ℕ), Admissible μ L f ∧ HeavyBall γ β f x ∧
      4 ≤ K ∧ Function.Periodic x K ∧ x 0 ≠ x 1 := by
  have hL := hμ.trans_le hm
  obtain ⟨K, hK, ha, ha'⟩ := pick_period hb (mul_pos hγ hL) hstable
  have hk : 0 < K := by omega
  let g (i : ℕ) := (α β K * position K i + (1 - β) * sin (θ K) * velocity K i) / γ
  have hg_period : Function.Periodic g K := fun n => by
    simp only [g, pos_period hk n, vel_period hk n]
  have hdata (i j : Fin K) (hij : position K i ≤ position K j) :
      μ * (position K j - position K i) ≤ g j - g i ∧
        g j - g i ≤ L * (position K j - position K i) := by
    let d := position K j - position K i
    let e := sin (θ K) * (velocity K j - velocity K i)
    have hd : 0 ≤ d := sub_nonneg.mpr hij
    have he := chord_bound hK i j
    change |e| ≤ 4 * |d| at he
    rw [abs_of_nonneg hd, abs_le] at he
    have hlo : γ * μ ≤ α β K - 4 * (1 - β) := by
      have := mul_le_mul_of_nonneg_left hsmall hγ.le
      linarith
    have hhi : α β K + 4 * (1 - β) ≤ γ * L := by linarith
    have hgdiff : g j - g i = (α β K * d + (1 - β) * e) / γ := by
      simp only [g, d, e, ← sub_div]
      congr 1
      ring
    rw [hgdiff]
    constructor
    · apply (le_div_iff₀ hγ).2
      have h1 := mul_le_mul_of_nonneg_right hlo hd
      have h2 := mul_le_mul_of_nonneg_left he.1 (sub_nonneg.mpr hb'.le)
      linarith
    · apply (div_le_iff₀ hγ).2
      have h1 := mul_le_mul_of_nonneg_right hhi hd
      have h2 := mul_le_mul_of_nonneg_left he.2 (sub_nonneg.mpr hb'.le)
      linarith
  let _ : NeZero K := ⟨ne_of_gt hk⟩
  obtain ⟨f, hf, hinterp⟩ := interpolate hμ.le hm
    (fun i : Fin K => position K i) (fun i => g i) hdata
  have hgrad (n : ℕ) : deriv f (position K n) = g n := by
    have hi := hinterp ⟨n % K, Nat.mod_lt n hk⟩
    change deriv f (position K (n % K)) = g (n % K) at hi
    rw [(pos_period hk).map_mod_nat, hg_period.map_mod_nat] at hi
    exact hi
  refine ⟨f, position K, K, hf, ?_, hK, pos_period hk, ?_⟩
  · intro n
    rw [hgrad]
    have hprev : angle K n = angle K (n + 1) - θ K := by rw [angle_succ]; ring
    have hnext : angle K (n + 2) = angle K (n + 1) + θ K := angle_succ K (n + 1)
    simp only [g, position, velocity, α]
    rw [hnext, hprev, cos_add, cos_sub]
    field_simp
    ring
  · unfold position
    rw [angle_succ K 0]
    have h₁ : 0 < angle K 0 := by simp [angle]; positivity
    have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have h₂ : 0 < θ K := by unfold θ; positivity
    have h₃ : angle K 0 + θ K ≤ π := by
      simp only [angle, Nat.cast_zero, mul_zero, zero_add, θ]
      have hKpos : (0 : ℝ) < K := by linarith
      rw [show 1 / 2 * (π / K) + 2 * π / K = (5 * π / 2) / K by ring]
      apply (div_le_iff₀ hKpos).2
      linarith [mul_le_mul_of_nonneg_left hK' pi_pos.le, pi_pos]
    exact ne_of_gt (strictAntiOn_cos ⟨h₁.le, by linarith⟩
      ⟨by linarith, h₃⟩ (by linarith))

/-- A scalar quadratic (f(x)=\lambda x^2/2) has the indicated characteristic root. -/
def QuadraticWitness (μ L γ β R : ℝ) : Prop :=
  ∃ curvature : ℝ, μ ≤ curvature ∧ curvature ≤ L ∧ ∃ z : ℂ,
    R ≤ ‖z‖ ∧ z ^ 2 - ((1 + β - γ * curvature : ℝ) : ℂ) * z + (β : ℂ) = 0

private theorem root_product_bound {A b R : ℝ} (hb : R ^ 2 ≤ |b|) :
    ∃ z : ℂ, R ≤ ‖z‖ ∧ z ^ 2 - (A : ℂ) * z + (b : ℂ) = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((A : ℂ)^2 - 4 * (b : ℂ))
    (n := 2) (by decide)
  let u : ℂ := ((A : ℂ) + d) / 2
  let v : ℂ := ((A : ℂ) - d) / 2
  have hu : u ^ 2 - (A : ℂ) * u + (b : ℂ) = 0 := by
    dsimp [u]
    linear_combination hd / 4
  have hv : v ^ 2 - (A : ℂ) * v + (b : ℂ) = 0 := by
    dsimp [v]
    linear_combination hd / 4
  have huv : u * v = (b : ℂ) := by
    dsimp [u, v]
    linear_combination -hd / 4
  by_cases h : R ≤ ‖u‖
  · exact ⟨u, h, hu⟩
  by_cases h' : R ≤ ‖v‖
  · exact ⟨v, h', hv⟩
  have hnorm : ‖u‖ * ‖v‖ = |b| := by
    rw [← norm_mul, huv, Complex.norm_real, Real.norm_eq_abs]
  have hR' : 0 < R := (norm_nonneg v).trans_lt (lt_of_not_ge h')
  have hp : ‖u‖ * ‖v‖ < R * R :=
    (mul_le_mul_of_nonneg_left (le_of_not_ge h') (norm_nonneg u)).trans_lt
      (mul_lt_mul_of_pos_right (lt_of_not_ge h) hR')
  exfalso
  nlinarith

private theorem real_root_ge {A b R : ℝ} (hp : R ^ 2 - A * R + b ≤ 0) :
    ∃ z : ℝ, R ≤ z ∧ z ^ 2 - A * z + b = 0 := by
  let B := |A| + |b| + |R| + 2
  let p (z : ℝ) := z ^ 2 - A * z + b
  have hB : R ≤ B := by dsimp [B]; linarith [le_abs_self R, abs_nonneg A, abs_nonneg b]
  have hB' : 0 ≤ p B := by
    have h₁ : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg A, abs_nonneg b, abs_nonneg R]
    have h₂ : |b| ≤ B - A := by dsimp [B]; linarith [le_abs_self A, abs_nonneg R]
    have hn : 0 ≤ B - A := (abs_nonneg b).trans h₂
    dsimp [p]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hn, neg_abs_le b]
  have hc : Continuous p := by unfold p; fun_prop
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc hB hc.continuousOn
    (show (0 : ℝ) ∈ Icc (p R) (p B) from ⟨hp, hB'⟩)
  exact ⟨z, hz.1, hzero⟩

private theorem positive_test {μ L γ β curvature r R : ℝ} (hl : μ ≤ curvature) (hu : curvature ≤ L)
    (hR : R ≤ r) (hr : 0 ≤ r) (h : r ^ 2 - (1 + β - γ * curvature) * r + β ≤ 0) :
    QuadraticWitness μ L γ β R := by
  obtain ⟨z, hz, he⟩ := real_root_ge h
  refine ⟨curvature, hl, hu, (z : ℂ), ?_, by exact_mod_cast he⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr.trans hz)]
  exact hR.trans hz

private theorem negative_test {μ L γ β R : ℝ} (hm : μ ≤ L) (hR : R ≤ 1)
    (h : 2 * (1 + β) ≤ γ * L) : QuadraticWitness μ L γ β R := by
  let A := 1 + β - γ * L
  have ht : (1 : ℝ) ^ 2 - (-A) * 1 + β ≤ 0 := by dsimp [A]; linarith
  obtain ⟨z, hz, he⟩ := real_root_ge ht
  have he' : (-z) ^ 2 - A * (-z) + β = 0 := by simpa only [neg_sq, mul_neg, sub_neg_eq_add, sub_eq_add_neg, neg_mul] using he
  refine ⟨L, hm, le_rfl, ((-z : ℝ) : ℂ), ?_, by exact_mod_cast he'⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (zero_le_one.trans hz)]
  exact hR.trans hz

private theorem small_step {μ L γ β R : ℝ} (hμ : 0 < μ) (hm : μ ≤ L)
    (hR : R = 1 - 256 * (μ / L)) (hpos : 0 ≤ R)
    (hstep : γ * L ≤ 64 * (1 - β)) : QuadraticWitness μ L γ β R := by
  let q := μ / L
  have hL := hμ.trans_le hm
  have hq : 0 < q := div_pos hμ hL
  have hR' : R = 1 - 256 * q := hR
  have hu : R ≤ 1 := by linarith
  by_cases hδ : 1 - β ≤ 256 * q
  · have hb : R ^ 2 ≤ |β| := by
      have hsq := mul_le_mul_of_nonneg_left hu hpos
      linarith [le_abs_self β]
    obtain ⟨z, hz, he⟩ := root_product_bound (A := 1 + β - γ * μ) hb
    exact ⟨μ, le_rfl, hm, z, hz, he⟩
  · let s := 128 * q
    let r := 1 - s
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hr : 0 ≤ r := by dsimp [r, s]; linarith
    have hr' : r ≤ 1 := by dsimp [r]; linarith
    have hRr : R ≤ r := by dsimp [r, s]; linarith
    have hle : γ * μ ≤ (s / 2) * (1 - β) := by
      have heq : L * q = μ := by dsimp [q]; field_simp
      have h := mul_le_mul_of_nonneg_right hstep hq.le
      dsimp [s]
      calc
        γ * μ = (γ * L) * q := by rw [← heq]; ring
        _ ≤ (128 * q / 2) * (1 - β) := by linarith
    have hterm : (1 - β) / 2 ≤ 1 - β - s := by dsimp [s]; linarith
    have h1 := mul_le_mul_of_nonneg_right hle hr
    have h2 := mul_le_mul_of_nonneg_left hr' (show 0 ≤ (s / 2) * (1 - β) from
      mul_nonneg (div_nonneg hs (by norm_num)) (by linarith))
    have h3 := mul_le_mul_of_nonneg_left hterm hs
    apply positive_test le_rfl hm hRr hr
    calc
      r ^ 2 - (1 + β - γ * μ) * r + β =
          γ * μ * r - s * (1 - β - s) := by dsimp [r]; ring
      _ ≤ 0 := by linarith

/-- For every real tuning, either a scalar quadratic has a slow characteristic
    root or a scalar admissible objective has a nonconstant periodic orbit. -/
theorem nonacceleration {μ L : ℝ} (hμ : 0 < μ) (hsmall : μ ≤ L / 512) (γ β : ℝ) :
    QuadraticWitness μ L γ β (1 - 256 * (μ / L)) ∨
      ∃ (f : ℝ → ℝ) (x : ℕ → ℝ) (K : ℕ), Admissible μ L f ∧ HeavyBall γ β f x ∧
        4 ≤ K ∧ Function.Periodic x K ∧ x 0 ≠ x 1 := by
  have hL : 0 < L := by linarith
  have hm : μ ≤ L := by linarith
  let R := 1 - 256 * (μ / L)
  have hq : 0 < μ / L := div_pos hμ hL
  have hq' : μ / L ≤ 1 / 512 := (div_le_iff₀ hL).2 (by linarith)
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hR' : R ≤ 1 := by dsimp [R]; linarith
  by_cases hβ : 1 ≤ |β|
  · left
    obtain ⟨z, hz, he⟩ := root_product_bound (A := 1 + β - γ * μ)
      (show R ^ 2 ≤ |β| by nlinarith [mul_le_mul_of_nonneg_left hR' hR])
    exact ⟨μ, le_rfl, hm, z, hz, he⟩
  have hb := abs_lt.mp (lt_of_not_ge hβ)
  by_cases hγ : γ ≤ 0
  · left
    exact positive_test le_rfl hm hR' zero_le_one (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hγ hμ.le])
  by_cases hu : 2 * (1 + β) ≤ γ * L
  · exact Or.inl (negative_test hm hR' hu)
  by_cases hs : γ * L ≤ 64 * (1 - β)
  · exact Or.inl (small_step hμ hm rfl hR hs)
  · exact Or.inr (projected_cycle hμ hm (lt_of_not_ge hγ) (by linarith [hb.1])
      hb.2 (le_of_lt (lt_of_not_ge hs)) (lt_of_not_ge hu) (by linarith))

/-- A geometric bound with an orbit-dependent prefactor. -/
def HasRate (r target : ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |x n - target| ≤ C * r ^ n

private theorem periodic_no_rate {r target : ℝ} {x : ℕ → ℝ} {K : ℕ}
    (hr : 0 ≤ r) (hr' : r < 1) (hK : 0 < K)
    (hper : Function.Periodic x K) (hne : x 0 ≠ x 1) :
    ¬ HasRate r target x := by
  rintro ⟨C, hC, hc⟩
  have hz (i : ℕ) : x i = target := by
    have hfix (n : ℕ) : x (i + n * K) = x i := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
    have hbound (n : ℕ) : |x i - target| ≤ C * r ^ n := by
      have kn : n ≤ i + n * K := by
        have hn := Nat.mul_le_mul_left n (show 1 ≤ K from hK)
        omega
      have h := hc (i + n * K)
      rw [hfix] at h
      have hp : r ^ (i + n * K) ≤ r ^ n := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le kn
        rw [hk, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hr _) (pow_le_one₀ hr hr'.le)
      exact h.trans (mul_le_mul_of_nonneg_left hp hC)
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C
    have hnonpos : |x i - target| ≤ 0 := by
      simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hnonpos)
  exact hne ((hz 0).trans (hz 1).symm)

private theorem quadratic_no_rate {μ L γ β R r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) (hR : r < R)
    (hw : QuadraticWitness μ L γ β R) :
    ∃ (f : ℝ → ℝ) (x : ℕ → ℝ), Admissible μ L f ∧ HeavyBall γ β f x ∧
      (∀ y, f 0 ≤ f y) ∧ ¬ HasRate r 0 x := by
  obtain ⟨curvature, hcμ, hcL, z, hzR, hz⟩ := hw
  let f (x : ℝ) := curvature / 2 * x ^ 2
  have hderiv (x : ℝ) : HasDerivAt f (curvature * x) x := quadratic_derivative curvature x
  have hf : Admissible μ L f := by
    refine ⟨fun x => (hderiv x).differentiableAt, ?_⟩
    intro x y hxy
    rw [(hderiv x).deriv, (hderiv y).deriv, ← mul_sub]
    exact ⟨mul_le_mul_of_nonneg_right hcμ (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_right hcL (sub_nonneg.mpr hxy)⟩
  have hmin (y : ℝ) : f 0 ≤ f y := by
    have hc : 0 ≤ curvature := hμ.le.trans hcμ
    simpa [f] using (mul_nonneg (div_nonneg hc (by norm_num)) (sq_nonneg y))
  have hrec (n : ℕ) : z ^ (n + 2) =
      ((1 + β - γ * curvature : ℝ) : ℂ) * z ^ (n + 1) - (β : ℂ) * z ^ n := by
    rw [pow_add z n 2, pow_succ z n]
    linear_combination z ^ n * hz
  let u (n : ℕ) := (z ^ n).re
  let v (n : ℕ) := (z ^ n).im
  have hu : HeavyBall γ β f u := by
    intro n
    rw [(hderiv _).deriv]
    have h := congrArg Complex.re (hrec n)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h
    dsimp [u]
    linarith [h]
  have hv : HeavyBall γ β f v := by
    intro n
    rw [(hderiv _).deriv]
    have h := congrArg Complex.im (hrec n)
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at h
    dsimp [v]
    linarith [h]
  by_cases hu' : HasRate r 0 u
  · refine ⟨f, v, hf, hv, hmin, ?_⟩
    obtain ⟨C, hC, hcu⟩ := hu'
    rintro ⟨D, hD, hcv⟩
    have hnorm : 0 < ‖z‖ := hr.trans_lt (hR.trans_le hzR)
    have hb (n : ℕ) : 1 ≤ (C + D) * (r / ‖z‖) ^ n := by
      have h := (Complex.norm_le_abs_re_add_abs_im (z ^ n)).trans
        (add_le_add (hcu n) (hcv n) |> fun h => by simpa [u, v] using h)
      rw [norm_pow, ← add_mul] at h
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hnorm n), one_mul]
      exact h
    have hratio : r / ‖z‖ < 1 := (div_lt_one hnorm).2 (hR.trans_le hzR)
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hnorm.le) hratio).const_mul (C + D)
    have hfalse : (1 : ℝ) ≤ 0 := by
      simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hb
    norm_num at hfalse
  · exact ⟨f, u, hf, hu, hmin, hu'⟩

/-- Actual real iterates defeat every geometric factor below the stated barrier. -/
theorem no_geometric_acceleration {μ L r : ℝ} (hμ : 0 < μ) (hsmall : μ ≤ L / 512)
    (γ β : ℝ) (hr : 0 ≤ r) (hr' : r < 1 - 256 * (μ / L)) :
    ∃ (f : ℝ → ℝ) (x : ℕ → ℝ) (target : ℝ),
      Admissible μ L f ∧ HeavyBall γ β f x ∧ (∀ y, f target ≤ f y) ∧
        ¬ HasRate r target x := by
  rcases nonacceleration hμ hsmall γ β with hw | ⟨f, x, K, hf, hx, hK, hp, hn⟩
  · obtain ⟨f, x, hf, hx, hm, hn⟩ := quadratic_no_rate hμ hr hr' hw
    exact ⟨f, x, 0, hf, hx, hm, hn⟩
  · obtain ⟨target, hm⟩ := admissible_minimum hμ (by linarith) hf
    have hL : 0 < L := by linarith
    have hq := div_pos hμ hL
    exact ⟨f, x, target, hf, hx, hm, periodic_no_rate hr (by linarith) (by omega) hp hn⟩

end
end ARXM30151
