import Mathlib

/-!
# Dittert conjecture, case n = 2

For a nonnegative real 2×2 matrix with entries summing to 2,
φ(A) = ∏ rᵢ + ∏ cⱼ − per(A) ≤ 2 − 2!/2² = 3/2, with equality only at A = J₂/2.
-/

namespace Dittert2

/-- Key identity: the n = 2 Dittert function is the 2nd elementary symmetric polynomial. -/
lemma phi_eq_e2 (a b c d : ℝ) :
    (a + b) * (c + d) + (a + c) * (b + d) - (a * d + b * c)
      = a * b + a * c + a * d + b * c + b * d + c * d := by ring

/-- Sum-of-squares certificate (valid when a+b+c+d = 2). -/
lemma sos (a b c d : ℝ) (hs : a + b + c + d = 2) :
    3 / 2 - ((a + b) * (c + d) + (a + c) * (b + d) - (a * d + b * c))
      = ((a - 1/2)^2 + (b - 1/2)^2 + (c - 1/2)^2 + (d - 1/2)^2) / 2 := by
  have hd : d = 2 - a - b - c := by linarith
  subst hd; ring

/-- (1) Dittert's inequality for n = 2 (scalar form). -/
theorem dittert_two (a b c d : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (_hd : 0 ≤ d)
    (hs : a + b + c + d = 2) :
    (a + b) * (c + d) + (a + c) * (b + d) - (a * d + b * c) ≤ 3 / 2 := by
  have := sos a b c d hs
  nlinarith [sq_nonneg (a - 1/2), sq_nonneg (b - 1/2), sq_nonneg (c - 1/2), sq_nonneg (d - 1/2)]

/-- (2) Equality case for n = 2. -/
theorem dittert_two_eq (a b c d : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (_hd : 0 ≤ d)
    (hs : a + b + c + d = 2)
    (heq : (a + b) * (c + d) + (a + c) * (b + d) - (a * d + b * c) = 3 / 2) :
    a = 1/2 ∧ b = 1/2 ∧ c = 1/2 ∧ d = 1/2 := by
  have h := sos a b c d hs
  rw [heq, sub_self] at h
  have h0 : (a - 1/2)^2 + (b - 1/2)^2 + (c - 1/2)^2 + (d - 1/2)^2 = 0 := by linarith
  have pa := sq_nonneg (a - 1/2); have pb := sq_nonneg (b - 1/2)
  have pc := sq_nonneg (c - 1/2); have pd := sq_nonneg (d - 1/2)
  have ea : (a - 1/2)^2 = 0 := by linarith
  have eb : (b - 1/2)^2 = 0 := by linarith
  have ec : (c - 1/2)^2 = 0 := by linarith
  have ed : (d - 1/2)^2 = 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ea; linarith
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp eb; linarith
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ec; linarith
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ed; linarith

/-- The permanent of a 2×2 matrix. -/
lemma permanent_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Fin.prod_univ_two, Equiv.swap_apply_of_ne_of_ne]
  ring

/-- (3) Dittert's inequality for n = 2, matrix form, using `Matrix.permanent`. -/
theorem dittert_two_matrix (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hs : ∑ i, ∑ j, A i j = 2) :
    (∏ i, ∑ j, A i j) + (∏ j, ∑ i, A i j) - A.permanent ≤ 2 - 2 / 4 := by
  rw [permanent_fin_two]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two] at hs ⊢
  have h := dittert_two (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    (hA 0 0) (hA 0 1) (hA 1 0) (hA 1 1) (by linarith)
  nlinarith [h]

/-- Equality case, matrix form. -/
theorem dittert_two_matrix_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hs : ∑ i, ∑ j, A i j = 2)
    (heq : (∏ i, ∑ j, A i j) + (∏ j, ∑ i, A i j) - A.permanent = 2 - 2 / 4) :
    ∀ i j, A i j = 1 / 2 := by
  rw [permanent_fin_two] at heq
  simp only [Fin.sum_univ_two, Fin.prod_univ_two] at hs heq
  obtain ⟨h1, h2, h3, h4⟩ := dittert_two_eq (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    (hA 0 0) (hA 0 1) (hA 1 0) (hA 1 1) (by linarith) (by linarith)
  intro i j
  fin_cases i <;> fin_cases j
  exacts [h1, h2, h3, h4]

end Dittert2
