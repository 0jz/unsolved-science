import Mathlib

open Polynomial

namespace MeanValueSmallDegree

theorem quadratic (f : Polynomial ℂ) (hd : f.natDegree = 2) (z : ℂ) :
    ∃ c : ℂ, f.derivative.eval c = 0 ∧
      ‖f.eval z - f.eval c‖ ≤ (1 / 2 : ℝ) * ‖f.derivative.eval z‖ * ‖z - c‖ := by
  have h := f.as_sum_range_C_mul_X_pow
  rw [hd] at h
  simp [Finset.sum_range_succ] at h
  have ha : f.coeff 2 ≠ 0 := by
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (fun e => by simp [e] at hd)
  let c := -f.coeff 1 / (2 * f.coeff 2)
  have hc : 2 * f.coeff 2 * c = -f.coeff 1 := by
    dsimp [c]
    field_simp
  have D (x : ℂ) : f.derivative.eval x = f.coeff 1 + 2 * f.coeff 2 * x := by
    conv_lhs => rw [h]
    simp [derivative_add, derivative_pow]
    ring
  refine ⟨c, by rw [D, hc]; ring, ?_⟩
  have id : 2 * (f.eval z - f.eval c) = f.derivative.eval z * (z - c) := by
    rw [D]
    conv_lhs => rw [h]
    simp
    linear_combination (z - c) * (hc)
  have hn := congrArg norm id
  simp only [norm_mul, Complex.norm_ofNat] at hn
  linarith

private theorem cubicBound (a b k l z c e : ℂ)
    (hs : 3 * a * (c + e) = -2 * b) (hp : 3 * a * c * e = k)
    (hne : ‖z - c‖ ≤ ‖z - e‖) :
    ‖(l + k*z + b*z^2 + a*z^3) - (l + k*c + b*c^2 + a*c^3)‖ ≤
      (2/3 : ℝ) * ‖k + 2*b*z + 3*a*z^2‖ * ‖z-c‖ := by
  have D : k + 2*b*z + 3*a*z^2 = 3*a*(z-c)*(z-e) := by
    linear_combination z * hs - hp
  have I : 2 * ((l + k*z + b*z^2 + a*z^3) - (l + k*c + b*c^2 + a*c^3)) =
      a*(z-c)^2*(3*(z-e)-(z-c)) := by
    linear_combination (z^2-c^2)*hs - 2*(z-c)*hp
  have ht := norm_sub_le (3*(z-e)) (z-c)
  have hn := congrArg norm I
  rw [D]
  simp only [norm_mul, norm_pow, Complex.norm_ofNat] at ht hn ⊢
  have hb := mul_le_mul_of_nonneg_left (ht.trans (by linarith :
    3 * ‖z-e‖ + ‖z-c‖ ≤ 4 * ‖z-e‖)) (show 0 ≤ ‖a‖ * ‖z-c‖^2 by positivity)
  linarith

theorem cubic_sharp (f : Polynomial ℂ) (hd : f.natDegree = 3) (z : ℂ) :
    ∃ c : ℂ, f.derivative.eval c = 0 ∧
      ‖f.eval z - f.eval c‖ ≤ (2/3 : ℝ) * ‖f.derivative.eval z‖ * ‖z-c‖ := by
  let a := f.coeff 3
  let b := f.coeff 2
  let k := f.coeff 1
  have ha : a ≠ 0 := by
    dsimp [a]
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (fun e => by simp [e] at hd)
  have h := f.as_sum_range_C_mul_X_pow
  rw [hd] at h
  simp [Finset.sum_range_succ] at h
  have F (x : ℂ) : f.eval x = f.coeff 0 + k*x + b*x^2 + a*x^3 := by
    conv_lhs => rw [h]
    simp [a,b,k]
  have D (x : ℂ) : f.derivative.eval x = k + 2*b*x + 3*a*x^2 := by
    conv_lhs => rw [h]
    simp [derivative_add, derivative_pow, a,b,k]
    ring
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 3*a*k) zero_lt_two
  let c := (-b+s)/(3*a)
  let e := (-b-s)/(3*a)
  have hsum : 3*a*(c+e) = -2*b := by
    dsimp [c,e]
    field_simp
    ring
  have hprod : 3*a*c*e = k := by
    dsimp [c,e]
    field_simp
    linear_combination -hs
  have solve (u v : ℂ) (S : 3*a*(u+v) = -2*b) (P : 3*a*u*v = k)
      (H : ‖z-u‖ ≤ ‖z-v‖) :
      f.derivative.eval u = 0 ∧
      ‖f.eval z - f.eval u‖ ≤ (2/3 : ℝ) * ‖f.derivative.eval z‖ * ‖z-u‖ := by
    constructor
    · rw [D]
      linear_combination u*S - P
    · simpa only [F, D] using cubicBound a b k (f.coeff 0) z u v S P H
  rcases le_total ‖z-c‖ ‖z-e‖ with H | H
  · exact ⟨c, solve c e hsum hprod H⟩
  · exact ⟨e, solve e c (by simpa [add_comm] using hsum)
        (by simpa [mul_assoc, mul_comm, mul_left_comm] using hprod) H⟩

theorem cubic (f : Polynomial ℂ) (hd : f.natDegree = 3) (z : ℂ) :
    ∃ c : ℂ, f.derivative.eval c = 0 ∧
      ‖f.eval z - f.eval c‖ ≤ ‖f.derivative.eval z‖ * ‖z-c‖ := by
  obtain ⟨c, hc, h⟩ := cubic_sharp f hd z
  refine ⟨c, hc, h.trans ?_⟩
  nlinarith [mul_nonneg (norm_nonneg (f.derivative.eval z)) (norm_nonneg (z-c))]

end MeanValueSmallDegree
