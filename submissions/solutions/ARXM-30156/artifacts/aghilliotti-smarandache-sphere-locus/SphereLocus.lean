import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

namespace SmarandacheSphere

/-- Coordinates with the common circle centered at the origin in the plane z = 0. -/
structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def normSq (u : Point) : ℝ := u.x ^ 2 + u.y ^ 2 + u.z ^ 2

def distSq (p : Point) (c : ℝ) : ℝ := p.x ^ 2 + p.y ^ 2 + (p.z - c) ^ 2

def toward (a u : Point) (c : ℝ) : ℝ := -a.x * u.x - a.y * u.y + (c - a.z) * u.z

def along (a u : Point) (t : ℝ) : Point :=
  ⟨a.x + t * u.x, a.y + t * u.y, a.z + t * u.z⟩

def delta (a m : Point) : Point := ⟨m.x - a.x, m.y - a.y, m.z - a.z⟩

noncomputable def mix (k a b : ℝ) : ℝ := (a + k * b) / (1 + k)

def onCircle (r : ℝ) (a : Point) : Prop :=
  a.z = 0 ∧ a.x ^ 2 + a.y ^ 2 = r ^ 2

def onSphere (r c : ℝ) (p : Point) : Prop := distSq p c = r ^ 2 + c ^ 2

/-- The residual root after removing the line/sphere intersection parameter t = 0.
    A value of zero represents tangency. -/
noncomputable def second (a u : Point) (c : ℝ) : ℝ := 2 * toward a u c / normSq u

/-- The second endpoints must differ. A tangent may supply a repeated root
    at the starting point only when allowTangent is true. -/
def realized (allowTangent : Bool) (r c₁ c₂ k : ℝ) (m : Point) : Prop :=
  ∃ a u : Point, onCircle r a ∧ normSq u ≠ 0 ∧
    second a u c₁ ≠ second a u c₂ ∧
    (allowTangent = true ∨ (second a u c₁ ≠ 0 ∧ second a u c₂ ≠ 0)) ∧
    m = along a u (mix k (second a u c₁) (second a u c₂))

/-- The condition excludes precisely the axial poles where every available
    line is tangent to one of the original spheres. -/
def permitted (r c₁ c₂ : ℝ) (m : Point) : Prop :=
  m.z = 0 ∨ m.x ≠ 0 ∨ m.y ≠ 0 ∨
    (r ^ 2 + c₁ * m.z ≠ 0 ∧ r ^ 2 + c₂ * m.z ≠ 0)

theorem division_ratio {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    |mix k a b - a| = k * |b - mix k a b| := by
  have hk' : 1 + k ≠ 0 := by linarith
  have h : mix k a b - a = k * (b - mix k a b) := by
    unfold mix
    field_simp [hk']
    ring
  rw [h, abs_mul, abs_of_pos hk]

theorem sphere_intersection_factor (a u : Point) (c t : ℝ) :
    distSq (along a u t) c - distSq a c =
      t * (t * normSq u - 2 * toward a u c) := by
  unfold distSq along normSq toward
  ring

private theorem circle_on_sphere {r c : ℝ} {a : Point} (ha : onCircle r a) :
    onSphere r c a := by
  rcases ha with ⟨hz, hxy⟩
  unfold onSphere distSq
  rw [hz, hxy]
  ring

private theorem second_on_sphere {r c : ℝ} {a u : Point} (ha : onCircle r a)
    (hu : normSq u ≠ 0) : onSphere r c (along a u (second a u c)) := by
  have he : second a u c * normSq u = 2 * toward a u c := by
    exact div_mul_cancel₀ _ hu
  have h := sphere_intersection_factor a u c (second a u c)
  rw [he, sub_self, mul_zero, (circle_on_sphere (c := c) ha : distSq a c = _)] at h
  exact sub_eq_zero.mp h

private theorem second_mix (a u : Point) {k c₁ c₂ : ℝ} (hk : 0 < k)
    (hu : normSq u ≠ 0) :
    mix k (second a u c₁) (second a u c₂) = second a u (mix k c₁ c₂) := by
  have hk' : 1 + k ≠ 0 := by linarith
  unfold mix second toward
  field_simp [hu, hk']
  ring

private theorem second_ne {a u : Point} {c₁ c₂ : ℝ} (hu : normSq u ≠ 0)
    (hz : u.z ≠ 0) (hc : c₁ ≠ c₂) : second a u c₁ ≠ second a u c₂ := by
  intro h
  have h' := (div_eq_div_iff hu hu).mp h
  have he : 2 * toward a u c₁ = 2 * toward a u c₂ :=
    mul_right_cancel₀ hu h'
  have hh : (c₁ - c₂) * u.z = 0 := by
    unfold toward at he
    nlinarith
  exact hz ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hc))

private theorem delta_norm_ne {a m : Point} (ha : a.z = 0) (hm : m.z ≠ 0) :
    normSq (delta a m) ≠ 0 := by
  unfold normSq delta
  dsimp
  rw [ha, sub_zero]
  have : 0 < m.z ^ 2 := sq_pos_of_ne_zero hm
  nlinarith [sq_nonneg (m.x - a.x), sq_nonneg (m.y - a.y)]

private theorem along_delta (a m : Point) : along a (delta a m) 1 = m := by
  cases a
  cases m
  simp [along, delta]

private theorem second_delta {r c : ℝ} {a m : Point}
    (ha : onCircle r a) (hm : onSphere r c m) (hu : normSq (delta a m) ≠ 0) :
    second a (delta a m) c = 1 := by
  have he := sphere_intersection_factor a (delta a m) c 1
  rw [along_delta, (circle_on_sphere (c := c) ha : distSq a c = _),
    (hm : distSq m c = _), sub_self, one_mul, one_mul] at he
  apply (div_eq_iff hu).mpr
  linarith

private theorem toward_delta {r c : ℝ} {a m : Point} (ha : onCircle r a) :
    toward a (delta a m) c = r ^ 2 + c * m.z - (a.x * m.x + a.y * m.y) := by
  rcases ha with ⟨hz, hxy⟩
  simp only [toward, delta, hz, sub_zero]
  nlinarith

private theorem avoids_two (a b s : ℝ) (hs : 0 < s) :
    ∃ t : ℝ, (t = s ∨ t = -s ∨ t = 0) ∧ t ≠ a ∧ t ≠ b := by
  by_cases h₁ : s ≠ a ∧ s ≠ b
  · exact ⟨s, Or.inl rfl, h₁⟩
  by_cases h₂ : -s ≠ a ∧ -s ≠ b
  · exact ⟨-s, Or.inr (Or.inl rfl), h₂⟩
  have ha : s = a ∨ s = b := by
    by_cases e : s = a
    · exact Or.inl e
    · exact Or.inr (by by_contra eb; exact h₁ ⟨e, eb⟩)
  have hb : -s = a ∨ -s = b := by
    by_cases e : -s = a
    · exact Or.inl e
    · exact Or.inr (by by_contra eb; exact h₂ ⟨e, eb⟩)
  refine ⟨0, Or.inr (Or.inr rfl), ?_, ?_⟩ <;>
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> linarith

private theorem circle_avoiding {r : ℝ} (hr : 0 < r) (m : Point)
    (hm : m.x ≠ 0 ∨ m.y ≠ 0) (a b : ℝ) :
    ∃ p : Point, onCircle r p ∧ p.x * m.x + p.y * m.y ≠ a ∧
      p.x * m.x + p.y * m.y ≠ b := by
  let s := Real.sqrt (m.x ^ 2 + m.y ^ 2)
  have hsarg : 0 < m.x ^ 2 + m.y ^ 2 := by
    rcases hm with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have hs : 0 < s := Real.sqrt_pos.2 hsarg
  have hsq : s ^ 2 = m.x ^ 2 + m.y ^ 2 := Real.sq_sqrt hsarg.le
  obtain ⟨t, ht, ha, hb⟩ := avoids_two a b (r * s) (mul_pos hr hs)
  have finish (p : Point) (hp : onCircle r p) (hd : p.x * m.x + p.y * m.y = t) :
      ∃ p : Point, onCircle r p ∧ p.x * m.x + p.y * m.y ≠ a ∧
        p.x * m.x + p.y * m.y ≠ b := ⟨p, hp, hd ▸ ha, hd ▸ hb⟩
  rcases ht with ht | ht | ht
  · apply finish ⟨r * m.x / s, r * m.y / s, 0⟩
    · refine ⟨rfl, ?_⟩
      dsimp
      field_simp [hs.ne']
      linear_combination -hsq
    · dsimp
      rw [ht]
      field_simp [hs.ne']
      linear_combination -hsq
  · apply finish ⟨-r * m.x / s, -r * m.y / s, 0⟩
    · refine ⟨rfl, ?_⟩
      dsimp
      field_simp [hs.ne']
      linear_combination -hsq
    · dsimp
      rw [ht]
      field_simp [hs.ne']
      linear_combination hsq
  · apply finish ⟨-r * m.y / s, r * m.x / s, 0⟩
    · refine ⟨rfl, ?_⟩
      dsimp
      field_simp [hs.ne']
      linear_combination -hsq
    · dsimp
      rw [ht]
      ring

/-- Exact locus in both conventions, including strict secants at all points of the circle. -/
theorem locus_iff (allowTangent : Bool) {r c₁ c₂ k : ℝ}
    (hr : 0 < r) (hc : c₁ ≠ c₂) (hk : 0 < k) (m : Point) :
    realized allowTangent r c₁ c₂ k m ↔
      onSphere r (mix k c₁ c₂) m ∧ (allowTangent = true ∨ permitted r c₁ c₂ m) := by
  constructor
  · rintro ⟨a, u, ha, hu, _, ht, hm⟩
    have hm' : m = along a u (second a u (mix k c₁ c₂)) := by
      simpa only [second_mix a u hk hu] using hm
    refine ⟨hm' ▸ second_on_sphere ha hu, ?_⟩
    rcases ht with h | ⟨ht₁, ht₂⟩
    · exact Or.inl h
    right
    by_cases hz : m.z = 0
    · exact Or.inl hz
    by_cases hx : m.x ≠ 0
    · exact Or.inr (Or.inl hx)
    by_cases hy : m.y ≠ 0
    · exact Or.inr (Or.inr (Or.inl hy))
    push Not at hx hy
    set t := second a u (mix k c₁ c₂) with ht
    have hdelta : delta a m = ⟨t * u.x, t * u.y, t * u.z⟩ := by
      rw [hm']
      cases a
      cases u
      simp [delta, along]
    have htne : t ≠ 0 := by
      intro he
      apply hz
      rw [hm']
      simp [along, he, ha.1]
    have hnonzero (c : ℝ) (hsecond : second a u c ≠ 0) : r ^ 2 + c * m.z ≠ 0 := by
      have hd := toward_delta (c := c) (m := m) ha
      rw [hx, hy, mul_zero, mul_zero, add_zero, sub_zero, hdelta] at hd
      have he : toward a ⟨t * u.x, t * u.y, t * u.z⟩ c = t * toward a u c := by
        unfold toward
        dsimp
        ring
      rw [he] at hd
      intro hzero
      have hprod : t * toward a u c = 0 := hd.trans hzero
      have htw : toward a u c = 0 := (mul_eq_zero.mp hprod).resolve_left htne
      exact hsecond (by simp [second, htw])
    exact Or.inr (Or.inr (Or.inr ⟨hnonzero c₁ ht₁, hnonzero c₂ ht₂⟩))
  · rintro ⟨hm, hadmit⟩
    let c := mix k c₁ c₂
    by_cases hz : m.z = 0
    · have ha : onCircle r m := by
        refine ⟨hz, ?_⟩
        unfold onSphere distSq at hm
        rw [hz] at hm
        linarith
      let u : Point := ⟨c * m.x, c * m.y, r ^ 2⟩
      have huz : u.z ≠ 0 := pow_ne_zero 2 hr.ne'
      have hu : normSq u ≠ 0 := by
        unfold normSq
        have := sq_pos_of_ne_zero huz
        nlinarith [sq_nonneg u.x, sq_nonneg u.y]
      have htw (d : ℝ) : toward m u d = (d - c) * r ^ 2 := by
        simp only [toward, u, hz, sub_zero]
        linear_combination -c * ha.2
      have hc_i : c₁ ≠ c ∧ c₂ ≠ c := by
        have hk' : 1 + k ≠ 0 := by linarith
        constructor
        · intro h
          unfold c mix at h
          rw [eq_div_iff hk'] at h
          have hp : k * (c₁ - c₂) = 0 := by nlinarith
          exact hc (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hk.ne'))
        · intro h
          unfold c mix at h
          rw [eq_div_iff hk'] at h
          apply hc
          nlinarith
      have hts (d : ℝ) (hd : d ≠ c) : second m u d ≠ 0 := by
        simp only [second, htw]
        exact div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (sub_ne_zero.mpr hd) huz)) hu
      refine ⟨m, u, ha, hu, second_ne hu huz hc, Or.inr ⟨hts c₁ hc_i.1, hts c₂ hc_i.2⟩, ?_⟩
      rw [second_mix m u hk hu]
      change m = along m u (second m u c)
      simp [second, htw, along]
    · have construct (a : Point) (ha : onCircle r a)
        (hsec : allowTangent = true ∨
          toward a (delta a m) c₁ ≠ 0 ∧ toward a (delta a m) c₂ ≠ 0) :
        realized allowTangent r c₁ c₂ k m := by
        have hu := delta_norm_ne ha.1 hz
        have huz : (delta a m).z ≠ 0 := by simpa [delta, ha.1] using hz
        refine ⟨a, delta a m, ha, hu, second_ne hu huz hc, ?_, ?_⟩
        · rcases hsec with he | ⟨h₁, h₂⟩
          · exact Or.inl he
          right
          exact ⟨div_ne_zero (mul_ne_zero (by norm_num) h₁) hu,
            div_ne_zero (mul_ne_zero (by norm_num) h₂) hu⟩
        · rw [second_mix a (delta a m) hk hu, second_delta ha hm hu, along_delta]
      have from_nonaxial (h : m.x ≠ 0 ∨ m.y ≠ 0) :
          realized allowTangent r c₁ c₂ k m := by
        obtain ⟨p, hp, h₁, h₂⟩ :=
          circle_avoiding hr m h (r ^ 2 + c₁ * m.z) (r ^ 2 + c₂ * m.z)
        refine construct p hp (Or.inr ⟨?_, ?_⟩) <;> rw [toward_delta hp]
        · exact sub_ne_zero.mpr (Ne.symm h₁)
        · exact sub_ne_zero.mpr (Ne.symm h₂)
      let a : Point := ⟨r, 0, 0⟩
      have ha : onCircle r a := ⟨rfl, by simp [a]⟩
      rcases hadmit with ht | he
      · exact construct a ha (Or.inl ht)
      rcases he with hzero | hx | hy | hp
      · exact (hz hzero).elim
      · exact from_nonaxial (Or.inl hx)
      · exact from_nonaxial (Or.inr hy)
      · by_cases hx : m.x = 0
        · apply construct a ha
          right
          simpa [toward_delta ha, a, hx] using hp
        · exact from_nonaxial (Or.inl hx)

/-- With centers at z = ±1, both poles of the unit locus sphere are excluded
    under strict secants and reached if a tangent supplies a double root. -/
theorem symmetric_poles :
    ¬realized false 1 (-1) 1 1 ⟨0, 0, 1⟩ ∧
    ¬realized false 1 (-1) 1 1 ⟨0, 0, -1⟩ ∧
    realized true 1 (-1) 1 1 ⟨0, 0, 1⟩ ∧
    realized true 1 (-1) 1 1 ⟨0, 0, -1⟩ := by
  simp only [locus_iff _ (r := 1) (c₁ := -1) (c₂ := 1) (k := 1)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num [permitted, onSphere, distSq, mix]

end SmarandacheSphere
