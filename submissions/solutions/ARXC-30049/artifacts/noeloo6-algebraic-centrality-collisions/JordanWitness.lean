import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace AlgebraicCentrality

def transfer : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, -1, 0; 1, 0, -1, 1; 0, 1, 0, 0; 0, 0, 1, 0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
theorem moments :
    transfer 0 0 = transfer 1 1 ∧
    (transfer^2) 0 0 - (transfer^2) 1 1 = 1 ∧
    (transfer^3) 0 0 - (transfer^3) 1 1 = -1 ∧
    transfer^4 = 0 := by decide

/-- Coefficients inherited by the rooted closed walks in the line digraph. -/
theorem heat_difference (t : ℝ) :
    4 * t^3 / 6 - 16 * t^4 / 24 = (2/3) * t^3 * (1-t) := by ring

theorem equality_at_one : (2/3 : ℝ) * 1^3 * (1-1) = 0 := by ring

end AlgebraicCentrality
