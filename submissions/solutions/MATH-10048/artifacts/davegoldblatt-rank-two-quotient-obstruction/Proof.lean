import Mathlib

namespace LeinsterQuotient
theorem excess (p k : ℕ) (hk : 0 < k) :
    2*(p^2*k) < (1+(p+1)*p+p^2)*k := by
  have h := Nat.mul_pos (Nat.succ_pos p) hk
  nlinarith
end LeinsterQuotient
