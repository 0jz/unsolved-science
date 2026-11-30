import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace TorusSpectrum

/-- In the period-11 Fourier basis, shifting by one acts by powers of 18. -/
def coordinateContribution (i : Fin 11) : ZMod 199 :=
  (18 : ZMod 199) ^ i.val + (18 : ZMod 199) ^ ((11 - i.val) % 11)

set_option maxRecDepth 4096 in
theorem modulus_prime : Nat.Prime 199 := by decide

theorem root_order_certificate :
    (18 : ZMod 199) ^ (11 : ℕ) = 1 ∧ (18 : ZMod 199) ≠ 1 := by
  decide

private def compressed (i : Fin 11) : Fin 6 :=
  ⟨min i.val (11 - i.val), by omega⟩

private theorem compression (i : Fin 11) :
    coordinateContribution i = coordinateContribution ((compressed i).castLE (by decide)) := by
  fin_cases i <;> decide

private theorem compressed_modes (a b c d : Fin 6) :
    (3 : ZMod 199) +
      coordinateContribution (a.castLE (by decide)) +
      coordinateContribution (b.castLE (by decide)) +
      coordinateContribution (c.castLE (by decide)) +
      coordinateContribution (d.castLE (by decide)) ≠ 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- Every Fourier eigenvalue of the weighted nearest-neighbor operator is nonzero. -/
theorem spectrum_nonzero (a b c d : Fin 11) :
    (3 : ZMod 199) + coordinateContribution a + coordinateContribution b +
      coordinateContribution c + coordinateContribution d ≠ 0 := by
  simpa only [← compression] using compressed_modes
    (compressed a) (compressed b) (compressed c) (compressed d)

theorem constant_certificate :
    (11 : ZMod 199) * 145 = 3 ∧ (145 : ZMod 199) ≠ 0 ∧ (145 : ZMod 199) ≠ 1 := by
  decide

end TorusSpectrum
