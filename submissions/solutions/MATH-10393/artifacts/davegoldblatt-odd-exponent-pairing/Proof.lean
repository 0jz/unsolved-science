import Mathlib

namespace OddPowerPairing
theorem cancellation (m j : ℤ) (k : ℕ) (hk : Odd k) :
    (m-j)^k+j^k ≡ 0 [ZMOD m] := by
  have hm : m-j ≡ -j [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  have h := (hm.pow k).add_right (j^k)
  simpa [hk.neg_pow] using h
end OddPowerPairing
