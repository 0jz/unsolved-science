/-
  Unsolved Science · Lean 4 example (Lean core only, no Mathlib).
  Checked by tools/lean_check.py and .github/workflows/lean-verify.yml on every push and PR:
  exit 0, no sorry/admit/axiom, only propext / Classical.choice / Quot.sound.
-/
namespace UnsolvedScience.Examples

/-- Sum of the first `n` odd numbers. -/
def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

/-- The sum of the first `n` odd numbers is `n²`. -/
theorem oddSum_eq_sq (n : Nat) : oddSum n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [oddSum, ih, Nat.succ_mul, Nat.mul_succ]
    omega

/-- A classical fact, to show `Classical.choice` is an allowed axiom. -/
theorem em_example (p : Prop) : p ∨ ¬p := Classical.em p

end UnsolvedScience.Examples
