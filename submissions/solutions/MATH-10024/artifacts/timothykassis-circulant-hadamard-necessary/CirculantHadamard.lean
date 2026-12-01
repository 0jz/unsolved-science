import Mathlib

open scoped BigOperators Matrix

namespace CirculantHadamard

/-- Summing one row of the Gram matrix gives the square of the generating sum. -/
theorem rowSum_sq {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℤ)
    (h : Matrix.circulant v * (Matrix.circulant v)ᵀ = (n : ℤ) • 1) :
    (∑ i, v i) ^ 2 = n := by
  letI : NeZero n := ⟨by omega⟩
  let a : Fin n := ⟨0, by omega⟩
  have row : ∑ k, v (a - k) = ∑ k, v k := (Equiv.subLeft a).sum_comp v
  have col (k : Fin n) : ∑ j, v (j - k) = ∑ j, v j := (Equiv.subRight k).sum_comp v
  have eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ∑ j, M a j) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.circulant_apply,
    Matrix.smul_apply, Matrix.one_apply, zsmul_eq_mul, mul_ite, mul_one, mul_zero] at eq
  rw [Finset.sum_comm] at eq
  simpa [← Finset.mul_sum, col, ← Finset.sum_mul, row, pow_two] using eq

/-- Two distinct orthogonal sign rows disagree in exactly half the columns. -/
theorem order_even {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ)
    (hs : ∀ i, v i = 1 ∨ v i = -1)
    (h : Matrix.circulant v * (Matrix.circulant v)ᵀ = (n : ℤ) • 1) :
    2 ∣ n := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have dot := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M a b) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.circulant_apply,
    Matrix.smul_apply, Matrix.one_apply, if_neg hab, smul_zero] at dot
  let d (k : Fin n) : ℤ := if v (a-k) = v (b-k) then 0 else 1
  have term (k : Fin n) : v (a-k) * v (b-k) = 1 - 2 * d k := by
    unfold d
    rcases hs (a-k) with e | e <;> rcases hs (b-k) with f | f <;> norm_num [e, f]
  simp_rw [term] at dot
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at dot
  simp at dot
  omega

theorem order_four_times_square {n : ℕ} (hn : 2 < n) (v : Fin n → ℤ)
    (hs : ∀ i, v i = 1 ∨ v i = -1)
    (h : Matrix.circulant v * (Matrix.circulant v)ᵀ = (n : ℤ) • 1) :
    ∃ u : ℕ, n = 4 * u ^ 2 := by
  let t := (∑ i, v i).natAbs
  have sq : t ^ 2 = n := by
    simpa [t, pow_two, Int.natAbs_mul] using congrArg Int.natAbs (rowSum_sq (by omega) v h)
  have he := order_even (by omega) v hs h
  have hm : (t * t) % 2 = 0 := by rw [← sq, pow_two] at he; omega
  rw [Nat.mul_mod] at hm
  have ht : t % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · exact e
    · simp [e] at hm
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero ht
  exact ⟨u, by rw [← sq, hu]; ring⟩

theorem four_dvd_order {n : ℕ} (hn : 2 < n) (v : Fin n → ℤ)
    (hs : ∀ i, v i = 1 ∨ v i = -1)
    (h : Matrix.circulant v * (Matrix.circulant v)ᵀ = (n : ℤ) • 1) :
    4 ∣ n := by
  obtain ⟨u, hu⟩ := order_four_times_square hn v hs h
  exact ⟨u ^ 2, hu⟩

theorem order_one_example :
    ∃ v : Fin 1 → ℤ, (∀ i, v i = 1 ∨ v i = -1) ∧
      Matrix.circulant v * (Matrix.circulant v)ᵀ = (1 : ℤ) • 1 := by
  exact ⟨![1], by decide⟩

theorem order_four_example :
    ∃ v : Fin 4 → ℤ, (∀ i, v i = 1 ∨ v i = -1) ∧
      Matrix.circulant v * (Matrix.circulant v)ᵀ = (4 : ℤ) • 1 := by
  exact ⟨![-1, 1, 1, 1], by decide⟩

end CirculantHadamard
