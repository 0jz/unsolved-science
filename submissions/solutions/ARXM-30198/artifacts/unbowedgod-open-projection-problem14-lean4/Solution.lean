import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Open projection (Petrunin, arXiv:2510.11908v2, Problem 14)

Coordinates have the finite product topology, which is the usual Euclidean topology.
-/

open Set Filter Topology
open scoped Topology

namespace OpenProjection

set_option maxHeartbeats 900000

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

def dot (v w : Plane) : ℝ := v.1 * w.1 + v.2 * w.2

def sq (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

def radius (v : Plane) : ℝ := Real.sqrt (sq v)

def scale (a : ℝ) (v : Plane) : Plane := (a * v.1, a * v.2)

def normSq (p : Space) : ℝ := sq p.1 + p.2 ^ 2

abbrev Sphere2 := {p : Space // normSq p = 1}

abbrev Ball4 := {p : Plane × Plane // sq p.1 + sq p.2 ≤ 1}

@[fun_prop] theorem continuous_dot : Continuous (fun p : Plane × Plane => dot p.1 p.2) := by
  unfold dot
  fun_prop

@[fun_prop] theorem continuous_sq : Continuous sq := by unfold sq; fun_prop

@[fun_prop] theorem continuous_radius : Continuous radius := by unfold radius; fun_prop

@[fun_prop] theorem continuous_scale : Continuous (fun p : ℝ × Plane => scale p.1 p.2) := by
  unfold scale
  fun_prop

@[fun_prop] theorem continuous_normSq : Continuous normSq := by unfold normSq; fun_prop

theorem planeSq_nonneg (v : Plane) : 0 ≤ sq v := by unfold sq; positivity

@[simp] theorem radius_nonneg (v : Plane) : 0 ≤ radius v := Real.sqrt_nonneg _

@[simp] theorem radius_sq (v : Plane) : radius v ^ 2 = sq v := Real.sq_sqrt (planeSq_nonneg _)

@[simp] theorem sq_zero : sq (0 : Plane) = 0 := by norm_num [sq]

@[simp] theorem radius_zero : radius (0 : Plane) = 0 := by simp [radius]

theorem eq_zero_of_sq_eq_zero {v : Plane} (h : sq v = 0) : v = 0 := by
  rcases v with ⟨x,y⟩
  change x ^ 2 + y ^ 2 = 0 at h
  apply Prod.ext
  · change x = 0
    nlinarith [sq_nonneg y]
  · change y = 0
    nlinarith [sq_nonneg x]

theorem eq_zero_of_radius_eq_zero {v : Plane} (h : radius v = 0) : v = 0 := by
  apply eq_zero_of_sq_eq_zero
  rw [← radius_sq, h]
  norm_num

@[simp] theorem sq_scale (a : ℝ) (v : Plane) : sq (scale a v) = a ^ 2 * sq v := by
  unfold sq scale
  ring

@[simp] theorem scale_scale (a b : ℝ) (v : Plane) :
    scale a (scale b v) = scale (a * b) v := by
  apply Prod.ext <;> simp [scale, mul_assoc]

@[simp] theorem scale_one (v : Plane) : scale 1 v = v := by
  apply Prod.ext <;> simp [scale]

@[simp] theorem scale_zero (v : Plane) : scale 0 v = 0 := by
  apply Prod.ext <;> simp [scale]

@[simp] theorem scale_vec_zero (a : ℝ) : scale a (0 : Plane) = 0 := by
  apply Prod.ext <;> simp [scale]

theorem scale_injective {a : ℝ} (ha : a ≠ 0) : Function.Injective (scale a) := by
  intro v w h
  have he := congrArg (scale a⁻¹) h
  simpa [ha] using he

theorem radius_scale {a : ℝ} (ha : 0 ≤ a) (v : Plane) :
    radius (scale a v) = a * radius v := by
  unfold radius
  rw [sq_scale, Real.sqrt_mul (by positivity), Real.sqrt_sq ha]

theorem radius_eq_of_unit (v : Plane) (hv : sq v = 1) : radius v = 1 := by
  simp [radius, hv]

theorem polar_plane {z : Plane} (hz : 0 < radius z) :
    ∃ v : Plane, sq v = 1 ∧ z = scale (radius z) v := by
  refine ⟨scale (radius z)⁻¹ z, ?_, ?_⟩
  · rw [sq_scale, ← radius_sq z]
    field_simp
  · simp [hz.ne']

def capRadius (t : ℝ) : ℝ := (1 - t) * (t + 1/4)

def lower (t : ℝ) : ℝ := t - capRadius t

def upper (t : ℝ) : ℝ := t + capRadius t

@[fun_prop] theorem continuous_capRadius : Continuous capRadius := by unfold capRadius; fun_prop
@[fun_prop] theorem continuous_lower : Continuous lower := by unfold lower; fun_prop
@[fun_prop] theorem continuous_upper : Continuous upper := by unfold upper; fun_prop

theorem cap_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ capRadius t := by
  unfold capRadius
  positivity

theorem cap_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 < capRadius t := by
  unfold capRadius
  positivity

theorem cap_lt_one (t : ℝ) : capRadius t < 1 := by
  unfold capRadius
  nlinarith [sq_nonneg (t - 3/8)]

theorem lower_increases {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : lower a < lower b := by
  have h : 0 < (b-a) * (b+a+1/4) := mul_pos (sub_pos.mpr hab) (by linarith)
  unfold lower capRadius
  nlinarith

theorem upper_increases {a b : ℝ} (hb : b ≤ 7/8) (hab : a < b) : upper a < upper b := by
  have h : 0 < (b-a) * (7/4-b-a) := mul_pos (sub_pos.mpr hab) (by linarith)
  unfold upper capRadius
  nlinarith

theorem upper_sub_one (t : ℝ) : upper t - 1 = (1-t) * (t-3/4) := by
  unfold upper capRadius
  ring

theorem radial_approximation {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hl : lower t ≤ s) (hu : s ≤ upper t) :
    t ∈ closure {a : ℝ | 0 ≤ a ∧ a < 1 ∧ lower a < s ∧ s < upper a} := by
  by_cases ht : t = 1
  · subst t
    have hs : s = 1 := le_antisymm hs1 (by simpa [lower, capRadius] using hl)
    apply closure_mono (s := Ioo (3/4) (1 : ℝ)) ?_
    · rw [closure_Ioo (by norm_num : (3/4 : ℝ) ≠ 1)]
      norm_num
    · intro a ha
      have hL := lower_increases (a := a) (b := 1) (by have := ha.1; linarith) ha.2
      have hU : 0 < upper a - 1 := by rw [upper_sub_one]; exact mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr ha.1)
      subst s
      exact ⟨by have := ha.1; linarith, ha.2, by simpa [lower, capRadius] using hL, by linarith⟩
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht
  have hwidth : lower t < upper t := by
    have := cap_pos ht0 ht_lt
    unfold lower upper
    linarith
  rcases hl.eq_or_lt with hl_eq | hl_lt
  · have ht_pos : 0 < t := by
      by_contra! hn
      have htz : t = 0 := le_antisymm hn ht0
      rw [htz] at hl_eq
      norm_num [lower, capRadius] at hl_eq
      linarith
    have hu_lt : s < upper t := hl_eq ▸ hwidth
    rw [mem_closure_iff_nhds]
    intro V hV
    have hV' : V ∩ {a | s < upper a} ∈ 𝓝 t :=
      inter_mem hV ((isOpen_lt continuous_const continuous_upper).mem_nhds hu_lt)
    have htc : t ∈ closure (Ioo 0 t) := by
      rw [closure_Ioo ht_pos.ne]
      exact ⟨ht0, le_rfl⟩
    obtain ⟨a, ⟨haV, haU⟩, ha0, hat⟩ := mem_closure_iff_nhds.mp htc _ hV'
    refine ⟨a, haV, ha0.le, hat.trans ht_lt, ?_, haU⟩
    exact (lower_increases ha0.le hat).trans_le hl
  · rcases hu.eq_or_lt with hu_eq | hu_lt
    · have ht_bound : t ≤ 3/4 := by
        by_contra! h
        have hU : 0 < upper t - 1 := by
          rw [upper_sub_one]
          exact mul_pos (sub_pos.mpr ht_lt) (sub_pos.mpr h)
        linarith
      have htb : t < 7/8 := by linarith
      rw [mem_closure_iff_nhds]
      intro V hV
      have hV' : V ∩ {a | lower a < s} ∈ 𝓝 t :=
        inter_mem hV ((isOpen_lt continuous_lower continuous_const).mem_nhds hl_lt)
      have htc : t ∈ closure (Ioo t (7/8 : ℝ)) := by
        rw [closure_Ioo htb.ne]
        exact ⟨le_rfl, htb.le⟩
      obtain ⟨a, ⟨haV, haL⟩, hat, hab⟩ := mem_closure_iff_nhds.mp htc _ hV'
      refine ⟨a, haV, ht0.trans hat.le, by linarith, haL, ?_⟩
      exact hu.trans_lt (upper_increases hab.le hat)
    · exact subset_closure ⟨ht0, ht_lt, hl_lt, hu_lt⟩

-- Rotation about the origin, with its coefficients continuous at z = 0.
def sineCoeff (t : ℝ) : ℝ := Real.pi * Real.sinc (Real.pi * t)

def cosineCoeff (t : ℝ) : ℝ :=
  -(Real.pi ^ 2 / 2) * Real.sinc (Real.pi * t / 2) ^ 2

theorem sineCoeff_mul (t : ℝ) : sineCoeff t * t = Real.sin (Real.pi * t) := by
  by_cases h : t = 0
  · simp [h]
  · unfold sineCoeff
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h)]
    field_simp

theorem cosineCoeff_mul (t : ℝ) :
    cosineCoeff t * t ^ 2 = Real.cos (Real.pi * t) - 1 := by
  by_cases h : t = 0
  · simp [h]
  · have harg : Real.pi * t / 2 ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero h) (by norm_num)
    calc
      cosineCoeff t * t ^ 2 = -2 * Real.sin (Real.pi * t / 2) ^ 2 := by
        unfold cosineCoeff
        rw [Real.sinc_of_ne_zero harg]
        field_simp
      _ = Real.cos (Real.pi * t) - 1 := by
        have he : 2 * (Real.pi * t / 2) = Real.pi * t := by ring
        rw [← he, Real.cos_two_mul_eq_one_sub]
        ring_nf

@[fun_prop] theorem continuous_sineCoeff : Continuous sineCoeff := by unfold sineCoeff; fun_prop
@[fun_prop] theorem continuous_cosineCoeff : Continuous cosineCoeff := by unfold cosineCoeff; fun_prop

def rotate (z : Plane) (p : Space) : Space :=
  let t := radius z
  (p.1 + scale (cosineCoeff t * dot z p.1 + sineCoeff t * p.2) z,
    Real.cos (Real.pi * t) * p.2 - sineCoeff t * dot z p.1)

@[fun_prop] theorem continuous_rotate :
    Continuous (fun zp : Plane × Space => rotate zp.1 zp.2) := by
  unfold rotate
  fun_prop

theorem dot_scale_left (a : ℝ) (v w : Plane) : dot (scale a v) w = a * dot v w := by
  unfold dot scale
  ring

theorem dot_add_scale (v x : Plane) (a : ℝ) :
    dot v (x + scale a v) = dot v x + a * sq v := by
  simp [dot, sq, scale]
  ring

theorem sq_add_scale (v x : Plane) (a : ℝ) :
    sq (x + scale a v) = sq x + 2 * a * dot v x + a ^ 2 * sq v := by
  simp [dot, sq, scale]
  ring

theorem neg_as_scale (v : Plane) : -v = scale (-1) v := by
  apply Prod.ext <;> simp [scale]

@[simp] theorem sq_neg (v : Plane) : sq (-v) = sq v := by
  simp [sq]

@[simp] theorem neg_scale (a : ℝ) (v : Plane) : -(scale a v) = scale a (-v) := by
  apply Prod.ext <;> simp [scale]

@[simp] theorem radius_neg (v : Plane) : radius (-v) = radius v := by
  simp [radius]

def turn (v : Plane) (c s : ℝ) (p : Space) : Space :=
  (p.1 + scale ((c - 1) * dot v p.1 + s * p.2) v, c * p.2 - s * dot v p.1)

theorem rotate_on_ray {t : ℝ} {v : Plane} (ht : 0 ≤ t) (hv : sq v = 1) (p : Space) :
    rotate (scale t v) p = turn v (Real.cos (Real.pi*t)) (Real.sin (Real.pi*t)) p := by
  unfold rotate turn
  dsimp only
  rw [radius_scale ht, radius_eq_of_unit v hv, mul_one, dot_scale_left, scale_scale]
  have hsin := sineCoeff_mul t
  have hcos := cosineCoeff_mul t
  have hcoeff : (cosineCoeff t * (t * dot v p.1) + sineCoeff t * p.2) * t =
      (Real.cos (Real.pi*t) - 1) * dot v p.1 + Real.sin (Real.pi*t) * p.2 := by
    linear_combination (dot v p.1) * hcos + p.2 * hsin
  rw [hcoeff]
  apply Prod.ext
  · rfl
  · change Real.cos (Real.pi*t) * p.2 - sineCoeff t * (t * dot v p.1) =
      Real.cos (Real.pi*t) * p.2 - Real.sin (Real.pi*t) * dot v p.1
    linear_combination -(dot v p.1) * hsin

theorem turn_neg (v : Plane) (c s : ℝ) (p : Space) :
    turn (-v) c s p = turn v c (-s) p := by
  rw [neg_as_scale v]
  simp only [turn, dot_scale_left, scale_scale]
  apply Prod.ext
  · change p.1 + scale (_ * -1) v = p.1 + scale _ v
    congr 1
    ring_nf
  · ring

theorem turn_normSq {v : Plane} (hv : sq v = 1) {c s : ℝ} (hcs : c^2+s^2=1)
    (p : Space) : normSq (turn v c s p) = normSq p := by
  unfold turn normSq
  dsimp only
  rw [sq_add_scale, hv]
  linear_combination (dot v p.1 ^ 2 + p.2 ^ 2) * hcs

theorem turn_inverse {v : Plane} (hv : sq v = 1) {c s : ℝ} (hcs : c^2+s^2=1)
    (p : Space) : turn v c (-s) (turn v c s p) = p := by
  unfold turn
  dsimp only
  rw [dot_add_scale, hv]
  apply Prod.ext
  · apply Prod.ext
    · simp [scale]
      linear_combination (dot v p.1 * v.1) * hcs
    · simp [scale]
      linear_combination (dot v p.1 * v.2) * hcs
  · linear_combination p.2 * hcs

@[simp] theorem rotate_zero (p : Space) : rotate 0 p = p := by
  apply Prod.ext <;> simp [rotate, dot]

theorem rotate_normSq (z : Plane) (p : Space) : normSq (rotate z p) = normSq p := by
  rcases (radius_nonneg z).eq_or_lt with hz | hz
  · simp [eq_zero_of_radius_eq_zero hz.symm]
  · obtain ⟨v, hv, he⟩ := polar_plane hz
    nth_rw 1 [he]
    rw [rotate_on_ray hz.le hv]
    exact turn_normSq hv (Real.cos_sq_add_sin_sq _) p

theorem rotate_inverse (z : Plane) (p : Space) : rotate (-z) (rotate z p) = p := by
  rcases (radius_nonneg z).eq_or_lt with hz | hz
  · simp [eq_zero_of_radius_eq_zero hz.symm]
  · obtain ⟨v, hv, he⟩ := polar_plane hz
    nth_rw 2 [he]
    nth_rw 1 [he]
    rw [neg_scale, rotate_on_ray hz.le hv, rotate_on_ray hz.le (by simpa using hv),
      turn_neg]
    exact turn_inverse hv (Real.cos_sq_add_sin_sq _) p

def score (p : Space) (z : Plane) : ℝ := (rotate (-z) p).2

def cutoff (z : Plane) : ℝ := Real.cos (Real.pi * capRadius (radius z))

@[fun_prop] theorem continuous_score : Continuous (fun pz : Space × Plane => score pz.1 pz.2) := by
  unfold score
  fun_prop

@[fun_prop] theorem continuous_cutoff : Continuous cutoff := by unfold cutoff; fun_prop

theorem score_on_ray {t : ℝ} {v : Plane} (ht : 0 ≤ t) (hv : sq v = 1) (p : Space) :
    score p (scale t v) = Real.cos (Real.pi*t)*p.2 + Real.sin (Real.pi*t)*dot v p.1 := by
  unfold score
  rw [neg_scale, rotate_on_ray ht (by simpa using hv), turn_neg]
  simp [turn]

theorem dot_scale_right (a : ℝ) (v w : Plane) : dot v (scale a w) = a * dot v w := by
  unfold dot scale
  ring

theorem cos_angle_lt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    Real.cos (Real.pi * b) < Real.cos (Real.pi * a) :=
  Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (by simpa using mul_le_mul_of_nonneg_left hb Real.pi_pos.le)
    (mul_lt_mul_of_pos_left hab Real.pi_pos)

theorem cos_angle_lt_iff {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.cos (Real.pi*b) < Real.cos (Real.pi*a) ↔ a < b := by
  refine ⟨fun h => ?_, cos_angle_lt ha0 hb1⟩
  rcases lt_trichotomy a b with hab | he | hba
  · exact hab
  · simp [he] at h
  · exact False.elim (lt_asymm h (cos_angle_lt hb0 ha1 hba))

theorem cos_angle_le_iff {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.cos (Real.pi*b) ≤ Real.cos (Real.pi*a) ↔ a ≤ b := by
  simpa only [not_lt] using (not_congr (cos_angle_lt_iff hb0 hb1 ha0 ha1))

theorem sin_angle_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < Real.sin (Real.pi*s) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by simpa using mul_lt_mul_of_pos_left h1 Real.pi_pos)

theorem polar_sphere (p : Space) (hp : normSq p = 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∃ u : Plane, sq u = 1 ∧
      p = (scale (Real.sin (Real.pi*s)) u, Real.cos (Real.pi*s)) := by
  let s := Real.arccos p.2 / Real.pi
  have ha : |p.2| ≤ 1 := by
    have hsq : p.2^2 ≤ 1^2 := by
      unfold normSq at hp
      linarith [planeSq_nonneg p.1]
    simpa using sq_le_sq.mp hsq
  have harg : Real.pi * s = Real.arccos p.2 := by
    dsimp [s]
    field_simp
  have hc : Real.cos (Real.pi*s) = p.2 := by
    rw [harg]
    exact Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2
  let q := Real.sin (Real.pi*s)
  have hxy : sq p.1 = q ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi*s)
    rw [hc] at h
    unfold normSq at hp
    linarith
  refine ⟨s, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_iff₀ Real.pi_pos).2 (by simpa using Real.arccos_le_pi p.2), ?_⟩
  by_cases hq : q = 0
  · refine ⟨(1,0), by norm_num [sq], Prod.ext ?_ hc.symm⟩
    change p.1 = scale q (1,0)
    rw [hq, scale_zero]
    apply eq_zero_of_sq_eq_zero
    simp [hxy, hq]
  · refine ⟨scale q⁻¹ p.1, ?_, Prod.ext ?_ hc.symm⟩
    · rw [sq_scale, hxy]
      field_simp
    · change p.1 = scale q (scale q⁻¹ p.1)
      simp [hq]

def fromPole (u : Plane) : Space :=
  (scale (sineCoeff (radius u)) u, Real.cos (Real.pi * radius u))

@[fun_prop] theorem continuous_fromPole : Continuous fromPole := by unfold fromPole; fun_prop

theorem fromPole_normSq (u : Plane) : normSq (fromPole u) = 1 := by
  unfold fromPole normSq
  dsimp only
  rw [sq_scale, ← radius_sq]
  calc
    _ = (sineCoeff (radius u) * radius u)^2 + Real.cos (Real.pi * radius u)^2 := by ring
    _ = 1 := by rw [sineCoeff_mul, Real.sin_sq_add_cos_sq]

theorem fromPole_on_ray {s : ℝ} {u : Plane} (hs : 0 ≤ s) (hu : sq u = 1) :
    fromPole (scale s u) = (scale (Real.sin (Real.pi*s)) u, Real.cos (Real.pi*s)) := by
  simp [fromPole, radius_scale hs, radius_eq_of_unit u hu, sineCoeff_mul]

theorem fromPole_inj {u v : Plane} (hu : radius u < 1) (hv : radius v < 1)
    (he : fromPole u = fromPole v) : u = v := by
  have hc := congrArg Prod.snd he
  change Real.cos (Real.pi * radius u) = Real.cos (Real.pi * radius v) at hc
  have hr : radius u = radius v := by
    apply le_antisymm
    · exact (cos_angle_le_iff (radius_nonneg u) hu.le (radius_nonneg v) hv.le).mp hc.ge
    · exact (cos_angle_le_iff (radius_nonneg v) hv.le (radius_nonneg u) hu.le).mp hc.le
  have hk : 0 < sineCoeff (radius u) := by
    unfold sineCoeff
    apply mul_pos Real.pi_pos
    apply Real.sinc_pos
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le (radius_nonneg u))]
    simpa using mul_lt_mul_of_pos_left hu Real.pi_pos
  have hx := congrArg Prod.fst he
  change scale (sineCoeff (radius u)) u = scale (sineCoeff (radius v)) v at hx
  rw [← hr] at hx
  exact scale_injective hk.ne' hx

-- All strict cap points on an aligned ray are described by an open interval.
theorem aligned_score {p : Space} {s t : ℝ} {v u : Plane}
    (ht : 0 ≤ t) (hv : sq v = 1)
    (hp : p = (scale (Real.sin (Real.pi*s)) u, Real.cos (Real.pi*s)))
    (ha : Real.sin (Real.pi*s) = 0 ∨ dot v u = 1) :
    score p (scale t v) = Real.cos (Real.pi*|s-t|) := by
  have hmul : Real.sin (Real.pi*s) * dot v u = Real.sin (Real.pi*s) := by
    rcases ha with ha | ha <;> simp [ha]
  rw [score_on_ray ht hv, hp]
  dsimp only
  have harg : Real.pi * |s-t| = |Real.pi*(s-t)| := by
    rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
  rw [dot_scale_right, hmul, harg, Real.cos_abs,
    show Real.pi*(s-t) = Real.pi*s - Real.pi*t by ring, Real.cos_sub]
  ring

theorem strict_aligned {p : Space} {s t : ℝ} {v u : Plane}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hv : sq v = 1)
    (hp : p = (scale (Real.sin (Real.pi*s)) u, Real.cos (Real.pi*s)))
    (ha : Real.sin (Real.pi*s) = 0 ∨ dot v u = 1) :
    cutoff (scale t v) < score p (scale t v) ↔ lower t < s ∧ s < upper t := by
  rw [aligned_score ht0 hv hp ha]
  unfold cutoff
  rw [radius_scale ht0, radius_eq_of_unit v hv, mul_one,
    cos_angle_lt_iff (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
      (cap_nonneg ht0 ht1) (cap_lt_one _).le, abs_lt]
  unfold lower upper
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem weak_aligned {p : Space} {s t : ℝ} {v u : Plane}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hv : sq v = 1)
    (hp : p = (scale (Real.sin (Real.pi*s)) u, Real.cos (Real.pi*s)))
    (ha : Real.sin (Real.pi*s) = 0 ∨ dot v u = 1) :
    cutoff (scale t v) ≤ score p (scale t v) ↔ lower t ≤ s ∧ s ≤ upper t := by
  rw [aligned_score ht0 hv hp ha]
  unfold cutoff
  rw [radius_scale ht0, radius_eq_of_unit v hv, mul_one,
    cos_angle_le_iff (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
      (cap_nonneg ht0 ht1) (cap_lt_one _).le, abs_le]
  unfold lower upper
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

def quarterTurn (v : Plane) : Plane := (-v.2, v.1)

def spin (e : ℝ) (v : Plane) : Plane :=
  scale ((1-e^2)/(1+e^2)) v + scale ((2*e)/(1+e^2)) (quarterTurn v)

theorem continuous_spin (v : Plane) : Continuous (fun e : ℝ => spin e v) := by
  have hd (e : ℝ) : 1+e^2 ≠ 0 := by positivity
  unfold spin
  fun_prop

@[simp] theorem spin_zero (v : Plane) : spin 0 v = v := by
  simp [spin]

theorem spin_unit {v : Plane} (hv : sq v = 1) (e : ℝ) : sq (spin e v) = 1 := by
  have hd : 1+e^2 ≠ 0 := by positivity
  unfold spin
  simp only [sq, scale, quarterTurn, Prod.fst_add, Prod.snd_add]
  field_simp [hd]
  unfold sq at hv
  linear_combination (1+e^2)^2 * hv

theorem spin_dot (u v : Plane) (e : ℝ) :
    dot (spin e v) u - dot v u =
      (2*e*(dot (quarterTurn v) u-e*dot v u))/(1+e^2) := by
  have hd : 1+e^2 ≠ 0 := by positivity
  unfold spin
  simp only [dot, scale, quarterTurn, Prod.fst_add, Prod.snd_add]
  field_simp [hd]
  ring

theorem dots_sq (u v : Plane) :
    dot v u ^ 2 + dot (quarterTurn v) u ^ 2 = sq v * sq u := by
  unfold dot quarterTurn sq
  ring

theorem spin_improves {u v : Plane} (hu : sq u = 1) (hv : sq v = 1) (ha : dot v u ≠ 1)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    dot v u < dot (spin (if dot (quarterTurn v) u = 0 then d
        else d * dot (quarterTurn v) u) v) u := by
  have h := dots_sq u v
  rw [hu, hv, mul_one] at h
  generalize hA : dot v u = a at h ha ⊢
  generalize hB : dot (quarterTurn v) u = b at h ⊢
  have hle : a ≤ 1 := le_of_sq_le_sq (by nlinarith : a^2 ≤ (1 : ℝ)^2) zero_le_one
  apply sub_pos.mp
  rw [← hA, spin_dot, hB, hA]
  by_cases hb : b = 0
  · have hneg : a = -1 := by
      rw [hb] at h
      have he : (a-1)*(a+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp he with h1 | h2
      · exact False.elim (ha (by linarith))
      · linarith
    simp only [hb, hneg, ite_true]
    apply div_pos _ (by positivity)
    nlinarith [sq_pos_of_pos hd0]
  · simp only [hb, ite_false]
    apply div_pos _ (by positivity)
    have hpa : 0 < 1-d*a := by
      have hda := mul_le_mul_of_nonneg_left hle hd0.le
      linarith
    have he : 2*(d*b)*(b-(d*b)*a) = 2*d*b^2*(1-d*a) := by ring
    rw [he]
    positivity

def strictSlice (p : Space) : Set Plane :=
  {z | radius z < 1 ∧ cutoff z < score p z}

theorem aligned_closure {p : Space} {s t : ℝ} {v u : Plane}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hv : sq v = 1)
    (hp : p = (scale (Real.sin (Real.pi*s)) u, Real.cos (Real.pi*s)))
    (ha : Real.sin (Real.pi*s) = 0 ∨ dot v u = 1)
    (hcap : cutoff (scale t v) ≤ score p (scale t v)) :
    scale t v ∈ closure (strictSlice p) := by
  obtain ⟨hl, hu⟩ := (weak_aligned ht0 ht1 hs0 hs1 hv hp ha).mp hcap
  have hradial := radial_approximation hs0 hs1 ht0 ht1 hl hu
  have hcont : Continuous (fun a : ℝ => scale a v) := by unfold scale; fun_prop
  apply closure_mono _ (mem_closure_image hcont.continuousAt hradial)
  rintro z ⟨a, ⟨ha0, ha1, haL, haU⟩, rfl⟩
  refine ⟨?_, (strict_aligned ha0 ha1.le hs0 hs1 hv hp ha).mpr ⟨haL, haU⟩⟩
  rwa [radius_scale ha0, radius_eq_of_unit v hv, mul_one]

theorem angular_closure {p : Space} {s t : ℝ} {v u : Plane}
    (ht0 : 0 < t) (ht1 : t < 1) (hs : 0 < Real.sin (Real.pi*s))
    (hv : sq v = 1) (hu : sq u = 1)
    (hp : p = (scale (Real.sin (Real.pi*s)) u, Real.cos (Real.pi*s)))
    (ha : dot v u ≠ 1) (hcap : cutoff (scale t v) ≤ score p (scale t v)) :
    scale t v ∈ closure (strictSlice p) := by
  let b := dot (quarterTurn v) u
  let f := fun d : ℝ => scale t (spin (if b = 0 then d else d*b) v)
  have hc : Continuous f := by
    have hb : Continuous (fun d : ℝ => if b = 0 then d else d*b) := by
      by_cases h : b = 0 <;> simp only [h, ite_true, ite_false] <;> fun_prop
    have hf : Continuous (fun a : Plane => scale t a) := by unfold scale; fun_prop
    exact hf.comp ((continuous_spin v).comp hb)
  have h0 : f 0 = scale t v := by by_cases h : b = 0 <;> simp [f,h]
  have hclose : 0 ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    norm_num
  rw [← h0]
  apply closure_mono _ (mem_closure_image hc.continuousAt hclose)
  rintro z ⟨d, hd, rfl⟩
  let v' := spin (if b = 0 then d else d*b) v
  have hv' : sq v' = 1 := spin_unit hv _
  have hr : radius (scale t v') = t := by rw [radius_scale ht0.le, radius_eq_of_unit v' hv', mul_one]
  have hr0 : radius (scale t v) = t := by rw [radius_scale ht0.le, radius_eq_of_unit v hv, mul_one]
  have hi : dot v u < dot v' u := spin_improves hu hv ha hd.1 hd.2
  have hpv : dot v p.1 < dot v' p.1 := by
    rw [hp]
    dsimp only
    rw [dot_scale_right, dot_scale_right]
    exact mul_lt_mul_of_pos_left hi hs
  have hscore : score p (scale t v) < score p (scale t v') := by
    rw [score_on_ray ht0.le hv, score_on_ray ht0.le hv']
    exact add_lt_add_right (mul_lt_mul_of_pos_left hpv (sin_angle_pos ht0 ht1)) _
  have hcut : cutoff (scale t v') = cutoff (scale t v) := by simp only [cutoff, hr, hr0]
  change radius (scale t v') < 1 ∧ cutoff (scale t v') < score p (scale t v')
  exact ⟨by rwa [hr], by rw [hcut]; exact hcap.trans_lt hscore⟩

-- Every point of a weak slice can be approximated at the same sphere point.
theorem cap_approximation {p : Space} {z : Plane} (hp : normSq p = 1)
    (hz : radius z ≤ 1) (hcap : cutoff z ≤ score p z) :
    z ∈ closure (strictSlice p) := by
  obtain ⟨s, hs0, hs1, u, hu, hpol⟩ := polar_sphere p hp
  by_cases hzero : radius z = 0
  · have he : z = scale 0 u := by simp [eq_zero_of_radius_eq_zero hzero]
    rw [he] at hcap ⊢
    have huu : dot u u = 1 := by simpa [dot, sq, pow_two] using hu
    exact aligned_closure le_rfl zero_le_one hs0 hs1 hu hpol (Or.inr huu) hcap
  have ht0 : 0 < radius z := lt_of_le_of_ne (radius_nonneg z) (Ne.symm hzero)
  obtain ⟨v, hv, hzv⟩ := polar_plane ht0
  let t := radius z
  change z = scale t v at hzv
  have ht1 : t ≤ 1 := hz
  have hc : cutoff (scale t v) ≤ score p (scale t v) := by rwa [← hzv]
  rw [hzv]
  by_cases hal : dot v u = 1
  · exact aligned_closure ht0.le ht1 hs0 hs1 hv hpol (Or.inr hal) hc
  by_cases hone : t = 1
  · have hpz : 1 ≤ -Real.cos (Real.pi*s) := by
      have ht0' : 0 ≤ t := ht0.le
      have hcut : cutoff (scale t v) = 1 := by
        rw [cutoff, radius_scale ht0', radius_eq_of_unit v hv, mul_one, hone]
        norm_num [capRadius]
      have h := hc
      rw [hcut, score_on_ray ht0' hv, hone, hpol] at h
      simpa using h
    have hs : s = 1 := by
      by_contra! h
      have hlt := cos_angle_lt hs0 (b := 1) le_rfl (lt_of_le_of_ne hs1 h)
      simp at hlt
      linarith
    exact aligned_closure ht0.le ht1 hs0 hs1 hv hpol (Or.inl (by simp [hs])) hc
  by_cases hs : Real.sin (Real.pi*s) = 0
  · exact aligned_closure ht0.le ht1 hs0 hs1 hv hpol (Or.inl hs) hc
  · have hs_sin : 0 < Real.sin (Real.pi*s) := by
      apply lt_of_le_of_ne _ (Ne.symm hs)
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by simpa using mul_le_mul_of_nonneg_left hs1 Real.pi_pos.le)
    exact angular_closure ht0 (lt_of_le_of_ne ht1 hone) hs_sin hv hu hpol hal hc

def widthScale (t : ℝ) : ℝ := (t + 1/4) * Real.sqrt ((1-t)/(1+t))

theorem widthScale_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < widthScale t := by
  unfold widthScale
  apply mul_pos (by linarith)
  exact Real.sqrt_pos.2 (div_pos (sub_pos.2 ht1) (by linarith))

theorem widthScale_nonneg {t : ℝ} (ht0 : 0 ≤ t) : 0 ≤ widthScale t := by
  unfold widthScale
  exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)

@[simp] theorem widthScale_one : widthScale 1 = 0 := by norm_num [widthScale]

theorem widthScale_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    widthScale t ^ 2 * (1-t^2) = capRadius t ^ 2 := by
  have hd : 0 < 1+t := by linarith
  have hf := div_nonneg (sub_nonneg.mpr ht1) hd.le
  unfold widthScale capRadius
  rw [mul_pow, Real.sq_sqrt hf]
  field_simp
  ring

@[fun_prop] theorem continuous_widthScale_radius : Continuous (fun z => widthScale (radius z)) := by
  have h (z : Plane) : 1 + radius z ≠ 0 := by linarith [radius_nonneg z]
  unfold widthScale
  fun_prop

def region : Set (Sphere2 × Plane) :=
  {q | radius q.2 ≤ 1 ∧ cutoff q.2 ≤ score q.1.val q.2}

def ballVector (q : Ball4) : Plane :=
  scale (widthScale (radius q.val.2)) q.val.1

@[fun_prop] theorem continuous_ballVector : Continuous ballVector := by
  unfold ballVector
  exact continuous_scale.comp
    ((continuous_widthScale_radius.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      (continuous_fst.comp continuous_subtype_val))

def embed (q : Ball4) : Sphere2 × Plane :=
  (⟨rotate q.val.2 (fromPole (ballVector q)), by rw [rotate_normSq, fromPole_normSq]⟩, q.val.2)

@[fun_prop] theorem continuous_embed : Continuous embed := by
  unfold embed
  fun_prop

theorem ball_radius_le (q : Ball4) : radius q.val.2 ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [radius_sq]
  have h := q.property
  change sq q.val.1 + sq q.val.2 ≤ 1 at h
  linarith [planeSq_nonneg q.val.1]

theorem ballVector_le (q : Ball4) : radius (ballVector q) ≤ capRadius (radius q.val.2) := by
  have ht0 := radius_nonneg q.val.2
  have ht1 := ball_radius_le q
  have h := q.property
  change sq q.val.1 + sq q.val.2 ≤ 1 at h
  apply le_of_sq_le_sq _ (cap_nonneg ht0 ht1)
  unfold ballVector
  rw [radius_sq, sq_scale, ← widthScale_sq ht0 ht1]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [radius_sq]
  linarith

theorem embed_mem (q : Ball4) : embed q ∈ region := by
  refine ⟨ball_radius_le q, ?_⟩
  change cutoff q.val.2 ≤ score (rotate q.val.2 (fromPole (ballVector q))) q.val.2
  unfold score
  rw [rotate_inverse]
  change Real.cos (Real.pi * capRadius (radius q.val.2)) ≤
    Real.cos (Real.pi * radius (ballVector q))
  apply (cos_angle_le_iff (radius_nonneg _) _ (cap_nonneg (radius_nonneg _) (ball_radius_le q))
    (cap_lt_one _).le).2 (ballVector_le q)
  exact (ballVector_le q).trans (cap_lt_one _).le

theorem embed_injective : Function.Injective embed := by
  rintro ⟨⟨w,z⟩, hwz⟩ ⟨⟨w',z'⟩, hwz'⟩ he
  have hz : z = z' := congrArg Prod.snd he
  subst z'
  have h := congrArg (fun q : Sphere2 × Plane => rotate (-z) q.1.val) he
  change rotate (-z) (rotate z (fromPole (scale (widthScale (radius z)) w))) =
    rotate (-z) (rotate z (fromPole (scale (widthScale (radius z)) w'))) at h
  rw [rotate_inverse, rotate_inverse] at h
  apply Subtype.ext
  change (w,z) = (w',z)
  suffices w = w' by rw [this]
  have ht1 := ball_radius_le ⟨(w,z),hwz⟩
  change radius z ≤ 1 at ht1
  rcases ht1.eq_or_lt with ht | ht
  · have hsq : sq z = 1 := by rw [← radius_sq, ht]; norm_num
    change sq w + sq z ≤ 1 at hwz
    change sq w' + sq z ≤ 1 at hwz'
    have hw : w = 0 := eq_zero_of_sq_eq_zero (by linarith [planeSq_nonneg w])
    have hw' : w' = 0 := eq_zero_of_sq_eq_zero (by linarith [planeSq_nonneg w'])
    exact hw.trans hw'.symm
  · apply scale_injective (widthScale_pos (radius_nonneg z) ht).ne'
    apply fromPole_inj _ _ h
    · exact (ballVector_le ⟨(w,z),hwz⟩).trans_lt (cap_lt_one _)
    · exact (ballVector_le ⟨(w',z),hwz'⟩).trans_lt (cap_lt_one _)

theorem embed_covers {q : Sphere2 × Plane} (hq : q ∈ region) :
    ∃ x : Ball4, embed x = q := by
  rcases q with ⟨p,z⟩
  obtain ⟨ht1,hcap⟩ := hq
  change radius z ≤ 1 at ht1
  let t := radius z
  let a := rotate (-z) p.val
  have ht0 : 0 ≤ t := radius_nonneg z
  have ha : normSq a = 1 := by exact (rotate_normSq _ _).trans p.property
  obtain ⟨s,hs0,hs1,v,hv,hpolar⟩ := polar_sphere a ha
  have hback : rotate z a = p.val := by simpa [a] using rotate_inverse (-z) p.val
  have hs_cap : s ≤ capRadius t := by
    apply (cos_angle_le_iff hs0 hs1 (cap_nonneg ht0 ht1) (cap_lt_one _).le).mp
    have h : Real.cos (Real.pi * capRadius t) ≤ a.2 := hcap
    simpa [hpolar] using h
  have hfrom : fromPole (scale s v) = a := (fromPole_on_ray hs0 hv).trans hpolar.symm
  by_cases h1 : t = 1
  · have hs : s = 0 := by
      have h := hs_cap
      norm_num [h1, capRadius] at h
      exact le_antisymm h hs0
    have hz : sq z = 1 := by
      rw [← radius_sq]
      change t ^ 2 = 1
      simp [h1]
    refine ⟨⟨(0,z), by change sq 0 + sq z ≤ 1; simp [hz]⟩, Prod.ext ?_ rfl⟩
    apply Subtype.ext
    change rotate z (fromPole (scale (widthScale t) 0)) = p.val
    simpa [hs] using congrArg (rotate z) hfrom |>.trans hback
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 h1
  have hl : 0 < widthScale t := widthScale_pos ht0 ht_lt
  let w := scale (s / widthScale t) v
  have hscaled : scale (widthScale t) w = scale s v := by
    dsimp [w]
    rw [scale_scale, show widthScale t * (s / widthScale t) = s by field_simp]
  have hsq : widthScale t ^ 2 * sq w = s ^ 2 := by
    rw [← sq_scale, hscaled, sq_scale, hv, mul_one]
  have hw : sq w ≤ 1 - t^2 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hl)).mp
    rw [hsq, widthScale_sq ht0 ht1]
    exact pow_le_pow_left₀ hs0 hs_cap 2
  refine ⟨⟨(w,z), ?_⟩, Prod.ext ?_ rfl⟩
  · change sq w + sq z ≤ 1
    rw [← radius_sq z]
    change sq w + t ^ 2 ≤ 1
    linarith
  · apply Subtype.ext
    change rotate z (fromPole (scale (widthScale t) w)) = p.val
    rw [hscaled, hfrom, hback]

instance : CompactSpace Ball4 := by
  change CompactSpace ↥{p : Plane × Plane | sq p.1 + sq p.2 ≤ 1}
  apply isCompact_iff_compactSpace.mp
  have hbox : IsCompact ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  apply hbox.of_isClosed_subset
  · apply isClosed_le _ continuous_const
    fun_prop
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ habcd
    change a^2+b^2+(c^2+d^2) ≤ 1 at habcd
    have bound (x : ℝ) (hx : x^2 ≤ 1) : x ∈ Icc (-1 : ℝ) 1 := by
      exact abs_le.mp (abs_le_of_sq_le_sq (by simpa using hx) zero_le_one)
    exact ⟨⟨bound a (by nlinarith), bound b (by nlinarith)⟩,
      ⟨bound c (by nlinarith), bound d (by nlinarith)⟩⟩

theorem region_projection_open : IsOpenMap (fun q : region => q.val.1) := by
  intro U hU
  obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨⟨⟨p',z⟩,⟨hz,hcap⟩⟩, hmem, rfl⟩
  rw [← hEq] at hmem
  have hO_mem : (p',z) ∈ O := hmem
  obtain ⟨A,B,hA,hB,hp,hzB,hAB⟩ := isOpen_prod_iff.mp hO p' z hO_mem
  have hcl := cap_approximation p'.property hz hcap
  obtain ⟨z',hz'B,hz'1,hz'cap⟩ := mem_closure_iff_nhds.mp hcl B (hB.mem_nhds hzB)
  have hscore : Continuous (fun x : Sphere2 => score x.val z') := by fun_prop
  have hStrict : IsOpen {x : Sphere2 | cutoff z' < score x.val z'} :=
    isOpen_lt continuous_const hscore
  apply mem_of_superset ((hA.inter hStrict).mem_nhds ⟨hp,hz'cap⟩)
  intro y hy
  have hregion : (y,z') ∈ region := ⟨hz'1.le, hy.2.le⟩
  refine ⟨⟨(y,z'), hregion⟩, ?_, rfl⟩
  rw [← hEq]
  exact hAB ⟨hy.1,hz'B⟩

/-- Problem 14: an embedding of the closed four-ball with open sphere projection. -/
theorem exists_open_projection :
    ∃ f : Ball4 → Sphere2 × Plane, IsEmbedding f ∧ IsOpenMap (Prod.fst ∘ f) := by
  refine ⟨embed, (continuous_embed.isClosedEmbedding embed_injective).isEmbedding, ?_⟩
  let g : Ball4 → region := fun x => ⟨embed x,embed_mem x⟩
  have hcont : Continuous g := continuous_embed.subtype_mk _
  have hbij : Function.Bijective g := by
    constructor
    · intro a b h
      exact embed_injective (congrArg Subtype.val h)
    · intro q
      obtain ⟨x,hx⟩ := embed_covers q.property
      exact ⟨x,Subtype.ext hx⟩
  let h : Ball4 ≃ₜ region := hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij)
  exact region_projection_open.comp h.isOpenMap

end

end OpenProjection
