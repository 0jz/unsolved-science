import Mathlib

namespace PillaiDomain
theorem positive_gap (t : ℕ) : (t^3+1)^1 = t^3+1 := by simp
theorem zero_gap (t : ℕ) : (t^2)^2 = t^4 := by ring
theorem unbounded_positive_gap (bound : ℕ) :
    ∃ x y : ℕ, bound < y ∧ y≥2 ∧ x^1 = y^3+1 := by
  exact ⟨(bound+2)^3+1,bound+2,by omega,by omega,positive_gap _⟩
theorem unbounded_zero_gap (bound : ℕ) :
    ∃ x y : ℕ, bound < y ∧ y≥2 ∧ x^2 = y^4 := by
  exact ⟨(bound+2)^2,bound+2,by omega,by omega,zero_gap _⟩
end PillaiDomain
