import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace EllipseConcurrence

structure Point where
  x : ℝ
  y : ℝ

structure Line where
  p : ℝ
  q : ℝ
  r : ℝ

def eval (l : Line) (u : Point) : ℝ := l.p*u.x+l.q*u.y+l.r

def mapPoint (a b ox oy : ℝ) (u : Point) : Point := ⟨ox+a*u.x, oy+b*u.y⟩

noncomputable def invPoint (a b ox oy : ℝ) (u : Point) : Point := ⟨(u.x-ox)/a, (u.y-oy)/b⟩

def mapLine (a b ox oy : ℝ) (l : Line) : Line :=
  ⟨b*l.p, a*l.q, a*b*l.r-b*l.p*ox-a*l.q*oy⟩

theorem incidence_certificate (a b ox oy : ℝ) (l : Line) (u : Point) :
    eval (mapLine a b ox oy l) (mapPoint a b ox oy u) = a*b*eval l u := by
  unfold eval mapLine mapPoint
  ring

theorem map_inverse (a b ox oy : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (u : Point) :
    mapPoint a b ox oy (invPoint a b ox oy u) = u := by
  cases u
  simp only [mapPoint, invPoint, Point.mk.injEq]
  constructor <;> field_simp [ha, hb] <;> ring

theorem inverse_map (a b ox oy : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (u : Point) :
    invPoint a b ox oy (mapPoint a b ox oy u) = u := by
  cases u
  simp only [mapPoint, invPoint, Point.mk.injEq]
  constructor <;> field_simp [ha, hb] <;> ring

theorem incidence_iff (a b ox oy : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (l : Line) (u : Point) :
    eval (mapLine a b ox oy l) (mapPoint a b ox oy u) = 0 ↔ eval l u = 0 := by
  rw [incidence_certificate]
  exact mul_eq_zero.trans (or_iff_right (mul_ne_zero ha hb))

def Concurrent {I : Type*} (ls : I → Line) : Prop := ∃ u : Point, ∀ i, eval (ls i) u = 0

theorem concurrence_iff {I : Type*} (ls : I → Line) (a b ox oy : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Concurrent (fun i => mapLine a b ox oy (ls i)) ↔ Concurrent ls := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨invPoint a b ox oy u, ?_⟩
    intro i
    apply (incidence_iff a b ox oy ha hb (ls i) _).1
    rw [map_inverse a b ox oy ha hb]
    exact hu i
  · rintro ⟨u, hu⟩
    refine ⟨mapPoint a b ox oy u, ?_⟩
    intro i
    exact (incidence_iff a b ox oy ha hb (ls i) u).2 (hu i)

theorem tangent_certificate (a b ox oy u v x y : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    b*u*x+a*v*y-a*b-b*u*ox-a*v*oy =
      a*b*(u*((x-ox)/a)+v*((y-oy)/b)-1) := by
  field_simp [ha, hb]
  ring

end EllipseConcurrence
