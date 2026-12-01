import Mathlib

/-!
# Hadamard matrices: the classical necessary condition and the powers of two

Catalog entry MATH-10021 asks whether a Hadamard matrix of order `4 * k` exists for every `k ≥ 1`.
That conjecture is OPEN and is only *stated* here (`HadamardConjecture`); it is not proved.

Contents (all classical):
* `order_eq_one_or_two_or_four_dvd`: entries `±1` and `H * Hᵀ = n • 1` force `n = 1 ∨ n = 2 ∨ 4 ∣ n`
  (over `ℤ`, `ℚ`, or any commutative ring of characteristic zero);
* `existsHadamard_one/two/four`, `exists_doubling` (Sylvester), `existsHadamard_two_pow`;
* `isHadamardMat_iff_mathlib`: agreement with Mathlib's `Matrix.IsHadamard` over `ℤ`;
* loopholes: with `ℤ` replaced by `ℂ` or `ZMod 4`, the same sentence is easily true.
-/

namespace HadamardOrders

open Matrix

/-- `H` is a (real) Hadamard matrix: entries `±1` and `H Hᵀ = n I`. Only orthogonality of the rows
is assumed. -/
def IsHadamardMat {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (H : Matrix ι ι R) :
    Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (Fintype.card ι : R) • (1 : Matrix ι ι R)

/-- There is an integer Hadamard matrix of order `n`. -/
def ExistsHadamard (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamardMat H

/-- The open conjecture (a statement, not a theorem of this file). -/
def HadamardConjecture : Prop := ∀ k : ℕ, 0 < k → ExistsHadamard (4 * k)

/-! ### Necessary condition -/

/-- Literal form over `ℤ`, with no auxiliary definitions. -/
theorem order_eq_one_or_two_or_four_dvd_int {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hH : H * Hᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  by_cases hn : n < 3
  · interval_cases n <;> simp
  push Not at hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have orth : ∀ i j : Fin n, i ≠ j → ∑ k, H i k * H j k = 0 := by
    intro i j hij
    have h := congrFun (congrFun hH i) j
    simpa [Matrix.mul_apply, hij] using h
  have hab := orth a b (by simp [a, b])
  have hac := orth a c (by simp [a, c])
  have hbc := orth b c (by simp [b, c])
  have hsum : ∑ k, (H a k + H b k) * (H a k + H c k) = (n : ℤ) := by
    have e : ∀ k, (H a k + H b k) * (H a k + H c k) =
        1 + H a k * H b k + H a k * H c k + H b k * H c k := by
      intro k
      have : H a k * H a k = 1 := by rcases hpm a k with h | h <;> simp [h]
      linear_combination this
    simp_rw [e, Finset.sum_add_distrib, hab, hac, hbc]
    simp
  have hdvd : (4 : ℤ) ∣ n := by
    rw [← hsum]
    refine Finset.dvd_sum fun k _ => ?_
    rcases hpm a k with h1 | h1 <;> rcases hpm b k with h2 | h2 <;>
      rcases hpm c k with h3 | h3 <;> simp [h1, h2, h3]
  exact Or.inr (Or.inr (by exact_mod_cast hdvd))

/-- Same statement over any commutative ring of characteristic zero (e.g. `ℤ`, `ℚ`, `ℝ`). -/
theorem order_eq_one_or_two_or_four_dvd {R : Type*} [CommRing R] [CharZero R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R)
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hH : H * Hᵀ = (n : R) • (1 : Matrix (Fin n) (Fin n) R)) :
    n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  classical
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => if H i j = 1 then 1 else -1
  have hM : ∀ i j, ((M i j : ℤ) : R) = H i j := by
    intro i j
    by_cases h : H i j = 1
    · simp [M, h]
    · have h' := (hpm i j).resolve_left h
      simp only [M, ite_eq_right h, h']
      simp
  refine order_eq_one_or_two_or_four_dvd_int M (fun i j => ?_) ?_
  · by_cases h : H i j = 1 <;> simp [M, h]
  · ext i j
    have h := congrFun (congrFun hH i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    simp_rw [← hM] at h
    apply Int.cast_injective (α := R)
    push_cast
    exact h

/-- Over `ℚ`. -/
theorem order_eq_one_or_two_or_four_dvd_rat {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ)
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hH : H * Hᵀ = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) :
    n = 1 ∨ n = 2 ∨ 4 ∣ n :=
  order_eq_one_or_two_or_four_dvd H hpm hH

theorem ExistsHadamard.order {n : ℕ} (h : ExistsHadamard n) : n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  obtain ⟨H, hpm, hH⟩ := h
  exact order_eq_one_or_two_or_four_dvd_int H hpm (by simpa using hH)

/-! ### Existence -/

theorem existsHadamard_one : ExistsHadamard 1 :=
  ⟨!![1], by
    intro i j; fin_cases i <;> fin_cases j <;> simp, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]⟩

theorem existsHadamard_two : ExistsHadamard 2 :=
  ⟨!![1, 1; 1, -1], by
    intro i j; fin_cases i <;> fin_cases j <;> simp, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]⟩

theorem existsHadamard_four : ExistsHadamard 4 :=
  ⟨!![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1], by
    intro i j; fin_cases i <;> fin_cases j <;> simp, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]⟩

/-- Sylvester doubling: `[[H, H], [H, -H]]`, in any commutative ring. -/
theorem IsHadamardMat.doubling {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι R} (h : IsHadamardMat H) :
    IsHadamardMat (Matrix.fromBlocks H H H (-H)) := by
  obtain ⟨hpm, hH⟩ := h
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact hpm i j
    · exact hpm i j
    · exact hpm i j
    · rcases hpm i j with h | h <;> simp [h]
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul]
    simp [hH, ← add_smul]

/-- Reindexing preserves the property. -/
theorem IsHadamardMat.reindex {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {H : Matrix ι ι R} (h : IsHadamardMat H) :
    IsHadamardMat (Matrix.reindex e e H) := by
  obtain ⟨hpm, hH⟩ := h
  refine ⟨fun i j => hpm _ _, ?_⟩
  simp [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hH,
    Fintype.card_congr e, Matrix.submatrix_smul]

/-- A Hadamard matrix of order `n` gives one of order `2 * n`. -/
theorem exists_doubling {n : ℕ} (h : ExistsHadamard n) : ExistsHadamard (2 * n) := by
  obtain ⟨H, hH⟩ := h
  exact ⟨_, hH.doubling.reindex (finSumFinEquiv.trans (finCongr (two_mul n).symm))⟩

/-- Hadamard matrices exist at every power of two. -/
theorem existsHadamard_two_pow (m : ℕ) : ExistsHadamard (2 ^ m) := by
  induction m with
  | zero => exact existsHadamard_one
  | succ m ih => rw [pow_succ']; exact exists_doubling ih

/-- The instances `k = 2 ^ m` of the conjecture. -/
theorem hadamardConjecture_two_pow (m : ℕ) : ExistsHadamard (4 * 2 ^ m) := by
  have h := existsHadamard_two_pow (m + 2)
  rwa [pow_add, mul_comm] at h

/-! ### Comparison with Mathlib -/

/-- Over `ℤ` (order positive) the definition agrees with Mathlib's `Matrix.IsHadamard`. -/
theorem isHadamardMat_iff_mathlib {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℤ) :
    IsHadamardMat H ↔ H.IsHadamard := by
  have hreg : IsRegular ((Fintype.card (Fin n) : ℕ) : ℤ) :=
    IsRegular.of_ne_zero (by simp; omega)
  rw [Matrix.isHadamard_iff_mul_conjTranspose hreg]
  have ht : Hᴴ = Hᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [ht]
  simp only [IsHadamardMat, Unitary.mem_iff_eq_one_or_eq_neg_one]

/-! ### Loopholes: why the coefficient ring must be fixed -/

/-- Over `ZMod 4` the all-ones matrix of order `4 * k` satisfies the definition. -/
theorem loophole_zmod_four (k : ℕ) :
    ∃ H : Matrix (Fin (4 * k)) (Fin (4 * k)) (ZMod 4), IsHadamardMat H := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  refine ⟨Matrix.of fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
  ext i j
  simp [Matrix.mul_apply, h4]

/-- Mathlib's `Matrix.IsHadamard` over `ℂ` (complex Hadamard matrices) is satisfiable at *every*
positive order, by the Fourier matrix. -/
theorem loophole_complex {n : ℕ} (hn : 0 < n) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHadamard := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one hn.ne'
  have hss : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  refine ⟨Matrix.of fun i j => ζ ^ ((i : ℕ) * (j : ℕ)), ?_⟩
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j => ?_) ?_ ?_
  · rw [Unitary.mem_iff]
    simp only [Matrix.of_apply, star_pow, ← mul_pow]
    rw [mul_comm (star ζ), hss]; simp
  · ext i j
    have hz0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
    -- each entry is a geometric sum in `w = ζ ^ i * star ζ ^ j`
    have key : ∀ k : Fin n, ζ ^ ((i : ℕ) * (k : ℕ)) * star ζ ^ ((j : ℕ) * (k : ℕ)) =
        (ζ ^ (i : ℕ) * star ζ ^ (j : ℕ)) ^ (k : ℕ) := by
      intro k; rw [mul_pow, ← pow_mul, ← pow_mul]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_pow, key,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => (ζ ^ (i : ℕ) * star ζ ^ (j : ℕ)) ^ k) n]
    by_cases hij : i = j
    · subst hij; rw [← mul_pow, hss]; simp
    · rw [ite_eq_right hij, mul_zero]
      set w := ζ ^ (i : ℕ) * star ζ ^ (j : ℕ) with hw
      have hwn : w ^ n = 1 := by
        rw [hw, mul_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ), mul_comm (j : ℕ), pow_mul,
          pow_mul, ← star_pow, hζ.pow_eq_one]; simp
      have hw1 : w ≠ 1 := by
        intro h1
        apply hij
        have : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := by
          calc ζ ^ (i : ℕ) = ζ ^ (i : ℕ) * (ζ * star ζ) ^ (j : ℕ) := by rw [hss]; simp
            _ = w * ζ ^ (j : ℕ) := by rw [hw, mul_pow]; ring
            _ = ζ ^ (j : ℕ) := by rw [h1, one_mul]
        exact Fin.ext (hζ.pow_inj i.2 j.2 this)
      have := mul_neg_geom_sum w n
      rw [hwn, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hw1.symm)
  · exact IsRegular.of_ne_zero (by simp; omega)

end HadamardOrders
