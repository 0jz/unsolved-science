import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

namespace MaxDet

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def SignMatrix {n : ℕ} (A : Square n) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

def ExactMaximum (n : ℕ) (d : ℤ) : Prop :=
  (∃ A : Square n, SignMatrix A ∧ A.det = d) ∧
  ∀ A : Square n, SignMatrix A → |A.det| ≤ d

/-- Apply arithmetic-geometric mean to the eigenvalues of the real Gram matrix. -/
theorem det_sq_bound {n : ℕ} (hn : 0 < n) (A : Square n) (h : SignMatrix A) :
    A.det ^ 2 ≤ (n : ℤ) ^ n := by
  let B := A.map (fun x => (x : ℝ))
  let G := B * B.conjTranspose
  have hg : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
  let e := hg.isHermitian.eigenvalues
  have hs (i j : Fin n) : B i j * B i j = 1 := by
    rcases h i j with p | p <;> simp [B, Matrix.map_apply, p]
  have ht : G.trace = (n : ℝ) * n := by
    simp [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, hs]
  have he : (∑ i, e i) = (n : ℝ) * n := by
    simpa [e] using hg.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ i, (e i / n - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, he]
    simp [hp.ne']
  have hprod : (∏ i, e i / n) ≤ 1 := calc
    _ ≤ ∏ i, Real.exp (e i / n - 1) := Finset.prod_le_prod₀
      (fun i _ => div_nonneg (hg.eigenvalues_nonneg i) hp.le)
      (fun i _ => by simpa using Real.add_one_le_exp (e i / n - 1))
    _ = 1 := by rw [← Real.exp_sum, hsum, Real.exp_zero]
  rw [Finset.prod_div_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hb := (div_le_iff₀ (pow_pos hp n)).mp hprod
  have hd : G.det = ∏ i, e i := by simpa [e] using hg.isHermitian.det_eq_prod_eigenvalues
  rw [← hd] at hb
  have hcast : (A.det : ℝ) = B.det := Int.cast_det A
  have hr : (A.det : ℝ)^2 ≤ (n : ℝ)^n := by
    simpa [hcast, G, Matrix.det_mul, sq, Matrix.det_conjTranspose] using hb
  exact_mod_cast hr

/-- Subtract the first row from every later row and factor two out of each. -/
theorem pow_two_dvd_det {k : ℕ} (A : Square (k+1)) (h : SignMatrix A) :
    (2 : ℤ)^k ∣ A.det := by
  let E : Square (k+1) := Matrix.of fun i j => if i = 0 then 0 else if j = 0 then 1 else 0
  let L : Square (k+1) := 1 - E
  have hl : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
    simp [L, E, hij.ne, hj]
  have hd : L.det = 1 := by
    rw [L.det_of_isLowerTriangular hl]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = 0 <;> simp [L, E, hi]
  let C : Square (k+1) := Matrix.of fun i j =>
    if i = 0 then A i j else (A i j - A 0 j) / 2
  let v : Fin (k+1) → ℤ := fun i => if i = 0 then 1 else 2
  have heq : L * A = Matrix.of (fun i j => v i * C i j) := by
    rw [show L = 1 - E from rfl, sub_mul, one_mul]
    ext i j
    by_cases hi : i = 0
    · simp [E, C, v, Matrix.mul_apply, hi]
    · simp [E, C, v, Matrix.mul_apply, hi, ite_mul]
      rcases h i j with p | p <;> rcases h 0 j with q | q <;> rw [p, q] <;> decide
  have hv : (∏ i, v i) = 2^k := by simp [Fin.prod_univ_succ, v]
  refine ⟨C.det, ?_⟩
  simpa only [Matrix.det_mul, hd, one_mul, Matrix.det_mul_column, hv] using congrArg Matrix.det heq



private theorem abs_lt_of_sq_lt {a b : ℤ} (hb : 0 ≤ b) (h : a^2 < b^2) : |a| < b := by
  by_contra! hle
  have := mul_self_le_mul_self hb hle
  rw [← sq, ← sq, sq_abs] at this
  omega

theorem exact_1 : ExactMaximum 1 1 := by
  constructor
  · refine ⟨!![1], ?_, ?_⟩
    · intro i j
      fin_cases i
      fin_cases j
      decide
    · eval_det
  · intro A h
    have hs := det_sq_bound (by decide : 0 < 1) A h
    have hb : |A.det| < 2 := abs_lt_of_sq_lt (by decide) (lt_of_le_of_lt hs (by decide))
    omega

theorem exact_2 : ExactMaximum 2 2 := by
  constructor
  · refine ⟨!![1, 1; -1, 1], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · eval_det
  · intro A h
    have hs := det_sq_bound (by decide : 0 < 2) A h
    have hb : |A.det| < 3 := abs_lt_of_sq_lt (by decide) (lt_of_le_of_lt hs (by decide))
    omega

theorem exact_3 : ExactMaximum 3 4 := by
  constructor
  · refine ⟨!![-1, 1, 1; 1, -1, 1; 1, 1, -1], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · eval_det
  · intro A h
    have hs := det_sq_bound (by decide : 0 < 3) A h
    have hb : |A.det| < 8 := abs_lt_of_sq_lt (by decide) (lt_of_le_of_lt hs (by decide))
    have hd := pow_two_dvd_det (k := 2) A h
    change 4 ∣ A.det at hd
    rw [abs_lt] at hb
    rw [abs_le]
    omega

theorem exact_4 : ExactMaximum 4 16 := by
  constructor
  · refine ⟨!![1, -1, -1, -1; 1, -1, 1, 1; 1, 1, -1, 1; 1, 1, 1, -1], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · eval_det
  · intro A h
    have hs := det_sq_bound (by decide : 0 < 4) A h
    have hb : |A.det| < 17 := abs_lt_of_sq_lt (by decide) (lt_of_le_of_lt hs (by decide))
    omega

theorem exact_5 : ExactMaximum 5 48 := by
  constructor
  · refine ⟨!![-1, 1, 1, 1, 1; 1, -1, 1, 1, 1; 1, 1, -1, 1, 1; 1, 1, 1, -1, 1; 1, 1, 1, 1, -1], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · eval_det
  · intro A h
    have hs := det_sq_bound (by decide : 0 < 5) A h
    have hb : |A.det| < 64 := abs_lt_of_sq_lt (by decide) (lt_of_le_of_lt hs (by decide))
    have hd := pow_two_dvd_det (k := 4) A h
    change 16 ∣ A.det at hd
    rw [abs_lt] at hb
    rw [abs_le]
    omega

end MaxDet
