import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace VariableGaps

/-- Binary addresses stored newest digit first, so prepending descends one level. -/
abbrev Word := List Bool

def width (B : ℕ → ℝ) (m : Word → ℝ) (w : Word) : ℝ := B w.length + m w

/-- A split fits the prescribed gap exactly iff its two residual masses add up. -/
theorem split_iff (B g : ℕ → ℝ) (m : Word → ℝ) (w : Word)
    (h : B w.length = g (w.length+1) + 2*B (w.length+1)) :
    width B m w = width B m (false::w) + g (w.length+1) + width B m (true::w) ↔
      m w = m (false::w) + m (true::w) := by
  simp only [width, List.length_cons]
  constructor <;> intro hx <;> linarith

theorem centered_iff (B : ℕ → ℝ) (m : Word → ℝ) (w : Word) :
    width B m (false::w) = width B m (true::w) ↔ m (false::w) = m (true::w) := by
  simp [width]

/-- If all future gaps exhaust the root, every feasible residual assignment is
identically zero, even if off-centre placement was permitted at each step. -/
theorem zero_mass_rigidity (m : Word → ℝ) (hn : ∀ w, 0 ≤ m w)
    (hs : ∀ w, m w = m (false::w) + m (true::w)) (hr : m [] = 0) :
    ∀ w, m w = 0 := by
  intro w
  induction w with
  | nil => exact hr
  | cons digit w ih =>
    have h := hs w
    have hl := hn (false::w)
    have hr' := hn (true::w)
    cases digit <;> linarith

end VariableGaps
