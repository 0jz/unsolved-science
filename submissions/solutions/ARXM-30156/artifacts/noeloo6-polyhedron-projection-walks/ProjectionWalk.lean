import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ProjectionWalk

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def distSq (a b : Point) : ℝ :=
  (a.x - b.x)^2 + (a.y - b.y)^2 + (a.z - b.z)^2

/-- The residual from the foot to the source is perpendicular to the step. -/
def normalAlong (m foot a b : Point) : ℝ :=
  (m.x - foot.x) * (b.x - a.x) + (m.y - foot.y) * (b.y - a.y) +
    (m.z - foot.z) * (b.z - a.z)

theorem step_identity (m foot a b : Point) (h : normalAlong m foot a b = 0) :
    distSq foot a - distSq foot b = distSq m a - distSq m b := by
  unfold distSq normalAlong at *
  linear_combination -2 * h

/-- The two face feet agree on the difference along their shared edge. -/
theorem shared_edge (m h k a b : Point)
    (hh : normalAlong m h a b = 0) (hk : normalAlong m k a b = 0) :
    distSq h a - distSq h b = distSq k a - distSq k b :=
  (step_identity m h a b hh).trans (step_identity m k a b hk).symm

structure Step where
  foot : Point
  dest : Point

def valid (m : Point) (a : Point) : List Step → Prop
  | [] => True
  | step :: tail => normalAlong m step.foot a step.dest = 0 ∧ valid m step.dest tail

def finish (a : Point) : List Step → Point
  | [] => a
  | step :: tail => finish step.dest tail

def total (a : Point) : List Step → ℝ
  | [] => 0
  | step :: tail =>
    (distSq step.foot a - distSq step.foot step.dest) + total step.dest tail

theorem path_identity (m a : Point) (steps : List Step) (h : valid m a steps) :
    total a steps = distSq m a - distSq m (finish a steps) := by
  induction steps generalizing a with
  | nil => simp [total, finish]
  | cons step tail ih =>
    obtain ⟨head_ok, tail_ok⟩ := h
    simp only [total, finish]
    rw [step_identity m step.foot a step.dest head_ok, ih step.dest tail_ok]
    ring

theorem closed_identity (m a : Point) (steps : List Step)
    (h : valid m a steps) (hc : finish a steps = a) : total a steps = 0 := by
  rw [path_identity m a steps h, hc, sub_self]

end ProjectionWalk
