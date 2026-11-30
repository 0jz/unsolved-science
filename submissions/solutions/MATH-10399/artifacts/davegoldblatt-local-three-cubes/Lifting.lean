import Mathlib

namespace ThreeCubeCongruences

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem image_mod_nine : ∀ k : ZMod 9,
    (∃ x y z : ZMod 9, x^3 + y^3 + z^3 = k) ↔ k ≠ 4 ∧ k ≠ 5 := by decide

theorem ordinary_step (x m t : ℤ) :
    (x+m*t)^3 = x^3 + m*(3*x^2*t) + m^2*(3*x*t^2+m*t^3) := by ring

theorem ramified_step (x h t : ℤ) :
    (x+3*h*t)^3 = x^3 + 9*h*x^2*t + 27*h*(x*h*t^2+h^2*t^3) := by ring

end ThreeCubeCongruences
