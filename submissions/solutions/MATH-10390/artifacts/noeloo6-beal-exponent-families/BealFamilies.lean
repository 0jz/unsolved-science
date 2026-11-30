import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four

/-! Two infinite mixed-exponent families of the Beal equation, derived from
Mathlib's formal proofs of the cubic Fermat theorem and Fermat's descent
for fourth powers whose sum is a square. -/

namespace BealFamilies

/-- Divisibility permits the three exponents to have different quotients. -/
theorem no_solution (A B C : ℤ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (x y z : ℕ)
    (sig : (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∨ (4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z)) :
    A ^ x + B ^ y ≠ C ^ z := by
  rcases sig with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩ | ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩
  · have h := (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree)
      (A ^ i) (B ^ j) (C ^ k) (pow_ne_zero i hA) (pow_ne_zero j hB) (pow_ne_zero k hC)
    simpa only [← pow_mul, Nat.mul_comm i 3, Nat.mul_comm j 3, Nat.mul_comm k 3] using h
  · have h := not_fermat_42 (a := A ^ i) (b := B ^ j) (c := C ^ k)
      (pow_ne_zero i hA) (pow_ne_zero j hB)
    simpa only [← pow_mul, Nat.mul_comm i 4, Nat.mul_comm j 4, Nat.mul_comm k 2] using h

end BealFamilies
