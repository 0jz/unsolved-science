import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In coordinates based at a common point, the equation of each ellipse is
a positive definite quadratic form plus a linear form. The second intersections
and the internal division point are defined on a line by their actual equations. -/

namespace EllipseLocus

abbrev Point := ℝ × ℝ

structure Conic where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  lx : ℝ
  ly : ℝ

def scale (t : ℝ) (u : Point) : Point := (t * u.1, t * u.2)

def quad (e : Conic) (u : Point) : ℝ :=
  e.xx * u.1 ^ 2 + e.xy * u.1 * u.2 + e.yy * u.2 ^ 2

def lin (e : Conic) (u : Point) : ℝ := e.lx * u.1 + e.ly * u.2

def onConic (e : Conic) (u : Point) : Prop := quad e u + lin e u = 0

def positive (e : Conic) : Prop := ∀ u : Point, u ≠ (0, 0) → 0 < quad e u

def strictSecant (e f : Conic) (k : ℝ) (u : Point) (s : ℝ) : Prop :=
  u ≠ (0, 0) ∧ ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    onConic e (scale a u) ∧ onConic f (scale b u) ∧ (1 + k) * s = a + k * b

theorem line_roots (e : Conic) (u : Point) (a : ℝ) :
    onConic e (scale a u) ↔ a = 0 ∨ a * quad e u + lin e u = 0 := by
  unfold onConic
  have h : quad e (scale a u) + lin e (scale a u) =
      a * (a * quad e u + lin e u) := by unfold quad lin scale; dsimp; ring
  rw [h, mul_eq_zero]

def cubic (e f : Conic) (k : ℝ) (u : Point) : ℝ :=
  lin e u * quad f u + k * lin f u * quad e u

def admissible (e f : Conic) (u : Point) : Prop :=
  lin e u ≠ 0 ∧ lin f u ≠ 0 ∧ lin e u * quad f u ≠ lin f u * quad e u

theorem parameter_iff (e f : Conic) (he : positive e) (hf : positive f)
    (k : ℝ) (u : Point) (hu : u ≠ (0, 0)) (s : ℝ) :
    strictSecant e f k u s ↔ admissible e f u ∧
    (1 + k) * s * quad e u * quad f u + cubic e f k u = 0 := by
  have hq := ne_of_gt (he u hu)
  have hr := ne_of_gt (hf u hu)
  let a := -lin e u / quad e u
  let b := -lin f u / quad f u
  have rootE (t : ℝ) (ht : t ≠ 0) : onConic e (scale t u) ↔ t = a := by
    rw [line_roots, or_iff_right ht, eq_div_iff hq]
    constructor <;> intro h <;> linarith
  have rootF (t : ℝ) (ht : t ≠ 0) : onConic f (scale t u) ↔ t = b := by
    rw [line_roots, or_iff_right ht, eq_div_iff hr]
    constructor <;> intro h <;> linarith
  have ha : a ≠ 0 ↔ lin e u ≠ 0 := by simp [a, hq]
  have hb : b ≠ 0 ↔ lin f u ≠ 0 := by simp [b, hr]
  have hab : a ≠ b ↔ lin e u * quad f u ≠ lin f u * quad e u := by
    simp [a, b, div_eq_div_iff hq hr]
  have weight : (1 + k) * s = a + k * b ↔
      (1 + k) * s * quad e u * quad f u + cubic e f k u = 0 := by
    dsimp [a, b, cubic]
    field_simp [hq, hr]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨_, t, v, ht, hv, htv, het, hfv, hsum⟩
    have et := (rootE t ht).mp het
    have fv := (rootF v hv).mp hfv
    subst t
    subst v
    exact ⟨⟨ha.mp ht, hb.mp hv, hab.mp htv⟩, weight.mp hsum⟩
  · rintro ⟨⟨hl, hm, hd⟩, hsum⟩
    have ht := ha.mpr hl
    have hv := hb.mpr hm
    exact ⟨hu, a, b, ht, hv, hab.mpr hd, (rootE a ht).mpr rfl,
      (rootF b hv).mpr rfl, weight.mpr hsum⟩

/-- With a nonzero target x as direction, the target has parameter one. -/
theorem nonbase_iff (e f : Conic) (he : positive e) (hf : positive f)
    (k : ℝ) (x : Point) (hx : x ≠ (0, 0)) :
    strictSecant e f k x 1 ↔ admissible e f x ∧
    (1 + k) * quad e x * quad f x + cubic e f k x = 0 := by
  simpa using parameter_iff e f he hf k x hx 1

/-- The origin may have many secants, so its membership is tested separately. -/
theorem base_iff (e f : Conic) (he : positive e) (hf : positive f) (k : ℝ) :
    (∃ u, strictSecant e f k u 0) ↔
    ∃ u, u ≠ (0, 0) ∧ admissible e f u ∧ cubic e f k u = 0 := by
  constructor
  · rintro ⟨u, hs⟩
    have h := (parameter_iff e f he hf k u hs.1 0).mp hs
    exact ⟨u, hs.1, h.1, by simpa using h.2⟩
  · rintro ⟨u, hu, ha, hc⟩
    exact ⟨u, (parameter_iff e f he hf k u hu 0).mpr ⟨ha, by simpa using hc⟩⟩

end EllipseLocus
