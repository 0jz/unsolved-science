import Mathlib

namespace MarkovDescent
def other (a b c : ℤ) := 3*a*b-c
theorem mutation_involutive (a b c : ℤ) : other a b (other a b c) = c := by unfold other; ring
theorem product (a b c : ℤ) (h : a^2+b^2+c^2 = 3*a*b*c) :
    c*other a b c = a^2+b^2 := by unfold other; linear_combination -h
theorem test_at_middle (a b c : ℤ) (h : a^2+b^2+c^2 = 3*a*b*c) :
    (b-c)*(b-other a b c) = a^2+(2-3*a)*b^2 := by unfold other; linear_combination -h
theorem descends (a b c : ℤ) (h : a^2+b^2+c^2 = 3*a*b*c) (hb : b ≤ c)
    (hn : a^2+(2-3*a)*b^2 < 0) : other a b c < b := by
  by_contra! hh
  have hp := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb) (sub_nonpos.mpr hh)
  rw [test_at_middle a b c h] at hp
  omega
end MarkovDescent
