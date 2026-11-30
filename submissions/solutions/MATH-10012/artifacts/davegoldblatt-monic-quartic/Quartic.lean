import Mathlib

open Polynomial

namespace CasasAlveroNormalization

noncomputable def witness : ℚ[X] := -(X^2)

theorem common_linear_factor : (X : ℚ[X]) ∣ witness ∧ (X : ℚ[X]) ∣ derivative witness := by
  constructor
  · refine ⟨-X, ?_⟩
    unfold witness
    ring
  · refine ⟨-2, ?_⟩
    simp [witness]
    ring

theorem no_polynomial_square (g : ℚ[X]) : witness ≠ g^2 := by
  intro h
  have e := congrArg (Polynomial.eval 1) h
  have bad : -(1 : ℚ) = (g.eval 1)^2 := by simpa [witness] using e
  nlinarith [sq_nonneg (g.eval 1)]

theorem centered_quartic {K : Type*} [Field K] [CharZero K] (a b r t : K)
    (hr : r^4 + a*r^2 + b*r = 0) (hr₁ : 4*r^3 + 2*a*r + b = 0)
    (ht : t^4 + a*t^2 + b*t = 0) (ht₂ : 6*t^2 + a = 0) : a=0 ∧ b=0 := by
  by_cases zero : r = 0
  · subst r
    have hb : b = 0 := by simpa using hr₁
    subst b
    have fac : t^2 * (t^2+a) = 0 := by linear_combination ht
    refine ⟨?_,rfl⟩
    rcases mul_eq_zero.mp fac with h | h
    · simpa [eq_zero_of_pow_eq_zero h] using ht₂
    · have h5 : 5*a = 0 := by linear_combination 6*h - ht₂
      exact (mul_eq_zero.mp h5).resolve_left (by norm_num)
  · have fac : r^2 * (3*r^2+a) = 0 := by linear_combination r*hr₁ - hr
    have ha := (mul_eq_zero.mp fac).resolve_left (pow_ne_zero 2 zero)
    have hb : b = 2*r^3 := by linear_combination hr₁ - 2*r*ha
    have split : t*(t-r)^2*(t+2*r) = 0 := by linear_combination ht - t^2*ha - t*hb
    exfalso
    rcases mul_eq_zero.mp split with h | h
    · rcases mul_eq_zero.mp h with h | h
      · subst t
        have d : 3*r^2 = 0 := by linear_combination ha - ht₂
        exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 zero)) d
      · have he : t = r := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
        subst t
        have d : 3*r^2 = 0 := by linear_combination ht₂ - ha
        exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 zero)) d
    · have he : t = -(2*r) := eq_neg_of_add_eq_zero_left h
      rw [he] at ht₂
      have d : 21*r^2 = 0 := by linear_combination ht₂ - ha
      exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 zero)) d

end CasasAlveroNormalization
