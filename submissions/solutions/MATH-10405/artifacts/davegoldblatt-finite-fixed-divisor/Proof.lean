import Mathlib

namespace FixedDivisorCheck
def quadratic (n : ℤ) := n*(n+1)+2
theorem fixed_two (n : ℤ) : (2:ℤ) ∣ quadratic n :=
  dvd_add (Int.two_dvd_mul_add_one n) (dvd_refl _)
theorem greatest (g : ℤ) : (∀ n : ℤ, g ∣ quadratic n) ↔ g ∣ 2 := by
  constructor
  · intro h
    simpa [quadratic] using h 0
  · exact fun h n => h.trans (fixed_two n)
end FixedDivisorCheck
