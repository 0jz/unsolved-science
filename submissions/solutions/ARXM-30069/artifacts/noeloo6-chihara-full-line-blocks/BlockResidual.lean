import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Local residual certificate for the block Jacobi construction. Conjugating
the Jacobi matrix by alternating signs makes its off-diagonal entries negative.
A constant vector on [1,L] is then an exact interior solution. -/

namespace JacobiBlock

def pulse (L i : ℤ) : ℝ := if 1 ≤ i ∧ i ≤ L then 1 else 0

def action (a t : ℝ) (L i : ℤ) : ℝ :=
  -a * pulse L (i - 1) + (2*a+t) * pulse L i - a * pulse L (i + 1)

/-- Four boundary residues, including the two just outside the support. -/
theorem residual (a t : ℝ) (L i : ℤ) (hL : 2 ≤ L) :
    action a t L i - t * pulse L i =
    (if i = 0 ∨ i = L + 1 then -a else if i = 1 ∨ i = L then a else 0) := by
  unfold action pulse
  split_ifs <;> first | (exfalso; omega) | ring

/-- Squared relative residual, after substituting amplitude m² and length m⁶. -/
theorem error_ratio (m : ℝ) (hm : m ≠ 0) :
    ((-(m^2))^2 + (m^2)^2 + (m^2)^2 + (-(m^2))^2) / m^6 = 4 / m^2 := by
  field_simp
  <;> ring

end JacobiBlock
