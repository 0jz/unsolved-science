import Mathlib

namespace DyadicLucas
def step (x : ℤ) := x ^ 2 - 2
theorem preserved {m x y : ℤ} (h : x ≡ y [ZMOD m]) : step x ≡ step y [ZMOD m] :=
  (h.pow 2).sub_right 2
theorem initial (m : ℤ) : step m ≡ -2 [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-m, by unfold step; ring⟩
theorem later (m : ℤ) (k : ℕ) : step^[k+2] m ≡ 2 [ZMOD m] := by
  induction k with
  | zero =>
    change step (step m) ≡ 2 [ZMOD m]
    simpa [step] using preserved (initial m)
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega, Function.iterate_succ_apply']
    simpa [step] using preserved ih
end DyadicLucas
