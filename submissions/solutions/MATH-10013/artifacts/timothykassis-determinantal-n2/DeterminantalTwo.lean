import Mathlib

namespace DeterminantalTwo

open Matrix Unitary
open scoped ComplexConjugate

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private theorem det_conjugate (U : unitary Mat) (X : Mat) :
    (conjStarAlgAut ℂ Mat U X).det = X.det := by
  rw [conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul,
    ← Unitary.coe_star, coe_mul_star_self, det_one, one_mul]

private theorem reduced (a b : Fin 2 → ℂ) (U : unitary Mat) :
    (diagonal a + conjStarAlgAut ℂ Mat U (diagonal b)).det ∈
      segment ℝ ((a 0 + b 0) * (a 1 + b 1)) ((a 0 + b 1) * (a 1 + b 0)) := by
  let M : Mat := U
  let w (i j : Fin 2) := Complex.normSq (M i j)
  have row (i : Fin 2) : (w i 0 : ℂ) + w i 1 = 1 := by
    have h := congrArg (fun X : Mat => X i i) (coe_mul_star_self U)
    change (M * Mᴴ) i i = _ at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, w] using h
  have col (j : Fin 2) : (w 0 j : ℂ) + w 1 j = 1 := by
    have h := congrArg (fun X : Mat => X j j) (coe_star_mul_self U)
    change (Mᴴ * M) j j = _ at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.normSq_eq_conj_mul_self, w] using h
  let C := conjStarAlgAut ℂ Mat U (diagonal b)
  have diagC (i : Fin 2) : C i i = w i 0 * (b 0 : ℂ) + w i 1 * b 1 := by
    change ((M * diagonal b) * Mᴴ) i i = _
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_two, Matrix.mul_diagonal, conjTranspose_apply, w,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  have expand : (diagonal a + C).det =
      a 0 * a 1 + C.det + a 0 * C 1 1 + a 1 * C 0 0 := by
    simp [det_fin_two]
    ring
  have d : C.det = b 0 * b 1 := by
    dsimp only [C]
    rw [det_conjugate, det_diagonal, Fin.prod_univ_two]
  refine ⟨w 0 0, w 0 1, Complex.normSq_nonneg _, Complex.normSq_nonneg _, ?_, ?_⟩
  · exact_mod_cast row 0
  · change _ = (diagonal a + C).det
    rw [expand, d, diagC, diagC, Complex.real_smul, Complex.real_smul]
    linear_combination (a 0 * a 1 + b 0 * b 1) * (row 0) +
      a 0 * b 0 * ((row 0) - (col 0)) +
      a 0 * b 1 * ((col 0) - (row 1))

theorem det_add_mem_segment (A B : Mat) (a b : Fin 2 → ℂ) (U V : unitary Mat)
    (hA : A = conjStarAlgAut ℂ Mat U (diagonal a))
    (hB : B = conjStarAlgAut ℂ Mat V (diagonal b)) :
    (A + B).det ∈ segment ℝ ((a 0 + b 0) * (a 1 + b 1))
      ((a 0 + b 1) * (a 1 + b 0)) := by
  rw [← det_conjugate (star U), map_add, hA, hB, ← conjStarAlgAut_mul_apply,
    ← conjStarAlgAut_mul_apply]
  simpa using reduced a b (star U * V)

theorem hermitian_det_add_mem_segment (A B : Mat) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + B).det ∈ segment ℝ
      (((hA.eigenvalues 0 : ℂ) + hB.eigenvalues 0) * ((hA.eigenvalues 1 : ℂ) + hB.eigenvalues 1))
      (((hA.eigenvalues 0 : ℂ) + hB.eigenvalues 1) * ((hA.eigenvalues 1 : ℂ) + hB.eigenvalues 0)) :=
  det_add_mem_segment A B (RCLike.ofReal ∘ hA.eigenvalues) (RCLike.ofReal ∘ hB.eigenvalues)
    hA.eigenvectorUnitary hB.eigenvectorUnitary hA.spectral_theorem hB.spectral_theorem

end DeterminantalTwo
