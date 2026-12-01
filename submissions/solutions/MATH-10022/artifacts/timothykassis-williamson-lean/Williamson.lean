/-
  Unsolved Science · MATH-10022 ("Williamson conjecture")
  Machine-checked Lean 4 + Mathlib formalization:
  1. General Hadamard constructions (proved for all orders):
     - Williamson (1944): four symmetric, pairwise-commuting `±1`-matrices `A, B, C, D`
       of order `n` satisfying `A^2 + B^2 + C^2 + D^2 = 4n I` yield a Hadamard matrix
       of order `4n` (Mathlib's `Matrix.IsHadamard`) via the Williamson array.
       Specializes immediately to strict symmetric circulant Williamson matrices.
     - Goethals–Seidel (1970): dropping symmetry, any four circulant `±1`-matrices
       `A, B, C, D` of order `n` satisfying `A Aᵀ + B Bᵀ + C Cᵀ + D Dᵀ = 4n I` yield
       a Hadamard matrix of order `4n` via the Goethals–Seidel array.
  2. Structural necessary conditions & infinite-family obstructions (proved for general `n`):
     - Sum of squared row sums: `r_A^2 + r_B^2 + r_C^2 + r_D^2 = 4n` (for all `n ≥ 1`,
       holding for Goethals–Seidel and hence Williamson quadruples).
     - Mod-3 three-equal-block obstruction: for every `n ≡ 2 (mod 3)`, no Goethals–Seidel
       or Williamson quadruple has three blocks with equal squared row sums (in particular
       no `B = ±C = ±D`).
     - For odd `n`: each row sum of a symmetric circulant `±1`-matrix is odd and satisfies
       `r_X ≡ X_{0,0} * n (mod 4)`.
     - Williamson's 1944 pointwise parity theorem (for all odd `n`):
       `A_{0,k} * B_{0,k} * C_{0,k} * D_{0,k} = -(A_{0,0} * B_{0,0} * C_{0,0} * D_{0,0})`
       for every `k ≠ 0`, plus its signed row-sum mod-8 corollary
       `A_{0,0} r_A + B_{0,0} r_B + C_{0,0} r_C + D_{0,0} r_D ≡ 2n + 2 (mod 8)`.
     - Odd-order two-block nonexistence: for every odd `n ≥ 3`, no two `±1`-matrices
       satisfy `A Aᵀ + C Cᵀ = 2n I` (neither symmetry nor circulancy needed), and no
       strict Williamson quadruple has `B = ±A` and `D = ±C`.
  3. Kernel-checked reflection bridge (`decide`, zero `native_decide`) using half-shift
     autocorrelation symmetry for both `IsGoethalsSeidel` and `IsWilliamson`.
  4. Machine-checked concrete witnesses:
     - Explicit strict Williamson quadruples and resulting `Matrix.IsHadamard` matrices
       for EVERY odd order `n < 35` (`n = 1, 3, 5, ..., 33`, orders `4` through `132`),
       i.e. all 17 odd orders below Đoković's (1993) smallest counterexample `n = 35`.
     - Explicit non-symmetric Goethals–Seidel quadruple at `n = 35` yielding a verified
       `140 × 140` Hadamard matrix (witnessing the specification ambiguity at `n = 35`).
     - Explicit strict Williamson quadruple at `n = 37` (order `148`), immediately past `35`.
     - Sharpness contrast witnesses at `n = 1`, `n = 2` (even), and `n = 3`.
-/

import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace UnsolvedScience.Math10022

open Matrix BigOperators

/-! ### Section 1: Core definitions and the general Williamson construction -/

/-- A matrix over `ℤ` is a `±1`-matrix (sign matrix) if every entry is `1` or `-1`. -/
def IsSignMatrix {ι : Type*} (M : Matrix ι ι ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

lemma isSignMatrix_iff_mem_unitary {ι : Type*} (M : Matrix ι ι ℤ) :
    IsSignMatrix M ↔ ∀ i j, M i j ∈ unitary ℤ := by
  simp only [IsSignMatrix, Unitary.mem_iff_eq_one_or_eq_neg_one]

lemma isSignMatrix_iff_sq_eq_one {ι : Type*} (M : Matrix ι ι ℤ) :
    IsSignMatrix M ↔ ∀ i j, M i j ^ 2 = 1 := by
  constructor
  · intro h i j
    rcases h i j with h1 | h1 <;> simp [h1]
  · intro h i j
    have hsq : (M i j - 1) * (M i j + 1) = 0 := by
      have := h i j
      linarith [sq (M i j)]
    rcases mul_eq_zero.mp hsq with h1 | h2
    · left; omega
    · right; omega

/-- General (relaxed / non-circulant) *Williamson-type matrices* (Williamson 1944):
four `±1`-matrices `A, B, C, D` of order `|ι|` that are symmetric, pairwise commuting,
and satisfy `A^2 + B^2 + C^2 + D^2 = 4|ι| I`. -/
structure IsWilliamsonType {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℤ) : Prop where
  signA : IsSignMatrix A
  signB : IsSignMatrix B
  signC : IsSignMatrix C
  signD : IsSignMatrix D
  symmA : A.IsSymm
  symmB : B.IsSymm
  symmC : C.IsSymm
  symmD : D.IsSymm
  commAB : A * B = B * A
  commAC : A * C = C * A
  commAD : A * D = D * A
  commBC : B * C = C * B
  commBD : B * D = D * B
  commCD : C * D = D * C
  sum_sq : A * A + B * B + C * C + D * D = (4 * Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)

/-- The `4n × 4n` Williamson array built from four `n × n` blocks `A, B, C, D`:
```
[  A   B   C   D ]
[ -B   A  -D   C ]
[ -C   D   A  -B ]
[ -D  -C   B   A ]
```
indexed by `Fin 4 × ι`. -/
def williamsonArray {ι : Type*} (A B C D : Matrix ι ι ℤ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℤ :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ =>
    match r, c with
    | 0, 0 =>  A i j | 0, 1 =>  B i j | 0, 2 =>  C i j | 0, 3 =>  D i j
    | 1, 0 => -B i j | 1, 1 =>  A i j | 1, 2 => -D i j | 1, 3 =>  C i j
    | 2, 0 => -C i j | 2, 1 =>  D i j | 2, 2 =>  A i j | 2, 3 => -B i j
    | 3, 0 => -D i j | 3, 1 => -C i j | 3, 2 =>  B i j | 3, 3 =>  A i j

private lemma neg_mem_unitary_of_sign {x : ℤ} (hx : x = 1 ∨ x = -1) :
    (-x) ∈ unitary ℤ := by
  rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
  rcases hx with rfl | rfl <;> simp

private lemma mem_unitary_of_sign {x : ℤ} (hx : x = 1 ∨ x = -1) :
    x ∈ unitary ℤ := by
  rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
  exact hx

private lemma symm_mul_sum {ι : Type*} [Fintype ι] {X Y : Matrix ι ι ℤ}
    (hY : Y.IsSymm) (i j : ι) :
    ∑ x : ι, X i x * Y j x = (X * Y) i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : Y j x = Y x j := by
    have := congrFun (congrFun hY.eq x) j
    simpa [Matrix.transpose_apply] using this
  rw [this]

private lemma symm_transpose_mul_sum {ι : Type*} [Fintype ι] {X Y : Matrix ι ι ℤ}
    (hX : X.IsSymm) (i j : ι) :
    ∑ x : ι, X x i * Y x j = (X * Y) i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : X x i = X i x := by
    have := congrFun (congrFun hX.eq i) x
    simpa [Matrix.transpose_apply] using this
  rw [this]

/-- **Williamson's Construction Theorem (Williamson 1944)**:
For any finite index type `ι` and any Williamson-type quadruple `(A, B, C, D)`,
the `4|ι| × 4|ι|` Williamson array is a Hadamard matrix (`Matrix.IsHadamard`). -/
theorem IsWilliamsonType.williamsonArray_isHadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D : Matrix ι ι ℤ} (h : IsWilliamsonType A B C D) :
    (williamsonArray A B C D).IsHadamard := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, i⟩ ⟨c, j⟩
    fin_cases r <;> fin_cases c <;> simp only [williamsonArray, Matrix.of_apply]
    · exact mem_unitary_of_sign (h.signA i j)
    · exact mem_unitary_of_sign (h.signB i j)
    · exact mem_unitary_of_sign (h.signC i j)
    · exact mem_unitary_of_sign (h.signD i j)
    · exact neg_mem_unitary_of_sign (h.signB i j)
    · exact mem_unitary_of_sign (h.signA i j)
    · exact neg_mem_unitary_of_sign (h.signD i j)
    · exact mem_unitary_of_sign (h.signC i j)
    · exact neg_mem_unitary_of_sign (h.signC i j)
    · exact mem_unitary_of_sign (h.signD i j)
    · exact mem_unitary_of_sign (h.signA i j)
    · exact neg_mem_unitary_of_sign (h.signB i j)
    · exact neg_mem_unitary_of_sign (h.signD i j)
    · exact neg_mem_unitary_of_sign (h.signC i j)
    · exact mem_unitary_of_sign (h.signB i j)
    · exact mem_unitary_of_sign (h.signA i j)
  · ext ⟨r, i⟩ ⟨c, j⟩
    have hsum := congrFun (congrFun h.sum_sq i) j
    have hAB := congrFun (congrFun h.commAB i) j
    have hAC := congrFun (congrFun h.commAC i) j
    have hAD := congrFun (congrFun h.commAD i) j
    have hBC := congrFun (congrFun h.commBC i) j
    have hBD := congrFun (congrFun h.commBD i) j
    have hCD := congrFun (congrFun h.commCD i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      mul_ite, mul_one, mul_zero] at hsum
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Prod.mk.injEq, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    fin_cases r <;> fin_cases c <;>
      simp only [williamsonArray, Matrix.of_apply, neg_mul, mul_neg, neg_neg,
        Finset.sum_neg_distrib, symm_mul_sum h.symmA, symm_mul_sum h.symmB,
        symm_mul_sum h.symmC, symm_mul_sum h.symmD, Fin.mk.injEq] <;>
      simp <;> linarith
  · ext ⟨r, i⟩ ⟨c, j⟩
    have hsum := congrFun (congrFun h.sum_sq i) j
    have hAB := congrFun (congrFun h.commAB i) j
    have hAC := congrFun (congrFun h.commAC i) j
    have hAD := congrFun (congrFun h.commAD i) j
    have hBC := congrFun (congrFun h.commBC i) j
    have hBD := congrFun (congrFun h.commBD i) j
    have hCD := congrFun (congrFun h.commCD i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      mul_ite, mul_one, mul_zero] at hsum
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Prod.mk.injEq, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    fin_cases r <;> fin_cases c <;>
      simp only [williamsonArray, Matrix.of_apply, neg_mul, mul_neg, neg_neg,
        Finset.sum_neg_distrib, symm_transpose_mul_sum h.symmA, symm_transpose_mul_sum h.symmB,
        symm_transpose_mul_sum h.symmC, symm_transpose_mul_sum h.symmD, Fin.mk.injEq] <;>
      simp <;> linarith

/-- Strict symmetric circulant *Williamson matrices* of order `n ≥ 1`
(the standard definition of the Williamson conjecture: Williamson 1944, Đoković 1993,
Holzmann–Kharaghani–Tayfeh-Rezaie 2008, Bright–Kotsireas–Ganesh 2020). -/
structure IsWilliamson {n : ℕ} [NeZero n]
    (A B C D : Matrix (ZMod n) (ZMod n) ℤ) : Prop where
  signA : IsSignMatrix A
  signB : IsSignMatrix B
  signC : IsSignMatrix C
  signD : IsSignMatrix D
  symmA : A.IsSymm
  symmB : B.IsSymm
  symmC : C.IsSymm
  symmD : D.IsSymm
  circA : ∃ a : ZMod n → ℤ, A = Matrix.circulant a
  circB : ∃ b : ZMod n → ℤ, B = Matrix.circulant b
  circC : ∃ c : ZMod n → ℤ, C = Matrix.circulant c
  circD : ∃ d : ZMod n → ℤ, D = Matrix.circulant d
  sum_sq : A * A + B * B + C * C + D * D = (4 * n : ℤ) • (1 : Matrix (ZMod n) (ZMod n) ℤ)

/-- Every strict symmetric circulant Williamson quadruple is a Williamson-type quadruple. -/
theorem IsWilliamson.toWilliamsonType {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D) :
    IsWilliamsonType A B C D := by
  rcases h.circA with ⟨a, rfl⟩
  rcases h.circB with ⟨b, rfl⟩
  rcases h.circC with ⟨c, rfl⟩
  rcases h.circD with ⟨d, rfl⟩
  exact {
    signA := h.signA
    signB := h.signB
    signC := h.signC
    signD := h.signD
    symmA := h.symmA
    symmB := h.symmB
    symmC := h.symmC
    symmD := h.symmD
    commAB := Matrix.circulant_mul_comm a b
    commAC := Matrix.circulant_mul_comm a c
    commAD := Matrix.circulant_mul_comm a d
    commBC := Matrix.circulant_mul_comm b c
    commBD := Matrix.circulant_mul_comm b d
    commCD := Matrix.circulant_mul_comm c d
    sum_sq := by simpa [ZMod.card] using h.sum_sq
  }

/-- Strict Williamson matrices of order `n` produce a Hadamard matrix on `Fin 4 × ZMod n`. -/
theorem IsWilliamson.williamsonArray_isHadamard {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D) :
    (williamsonArray A B C D).IsHadamard :=
  h.toWilliamsonType.williamsonArray_isHadamard

/-- Explicit reindexing equivalence `Fin 4 × ZMod n ≃ Fin (4 * n)`. -/
def williamsonIndexEquiv (n : ℕ) [NeZero n] : Fin 4 × ZMod n ≃ Fin (4 * n) :=
  (Equiv.prodCongr (Equiv.refl (Fin 4)) (ZMod.finEquiv n).toEquiv.symm).trans finProdFinEquiv

/-- The concrete `4n × 4n` Hadamard matrix on `Fin (4 * n)` arising from a Williamson quadruple. -/
def williamsonHadamardFin {n : ℕ} [NeZero n]
    (A B C D : Matrix (ZMod n) (ZMod n) ℤ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ :=
  Matrix.reindex (williamsonIndexEquiv n) (williamsonIndexEquiv n) (williamsonArray A B C D)

/-- Strict Williamson matrices of order `n` yield a `Matrix.IsHadamard` matrix of order `4n`
on `Fin (4 * n)`. -/
theorem IsWilliamson.williamsonHadamardFin_isHadamard {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D) :
    (williamsonHadamardFin A B C D).IsHadamard :=
  h.williamsonArray_isHadamard.reindex (williamsonIndexEquiv n) (williamsonIndexEquiv n)

/-- Existence of strict Williamson matrices of order `n` implies existence of a
Hadamard matrix of order `4n`. -/
theorem IsWilliamson.exists_hadamard {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D) :
    ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ, H.IsHadamard :=
  ⟨williamsonHadamardFin A B C D, h.williamsonHadamardFin_isHadamard⟩

/-! #### Goethals–Seidel (1970) relaxation: dropping symmetry -/

/-- *Goethals–Seidel matrices* of order `n ≥ 1` (Goethals–Seidel 1970):
four circulant `±1`-matrices `A, B, C, D` (not required to be symmetric) satisfying
`A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = 4n I`. -/
structure IsGoethalsSeidel {n : ℕ} [NeZero n]
    (A B C D : Matrix (ZMod n) (ZMod n) ℤ) : Prop where
  signA : IsSignMatrix A
  signB : IsSignMatrix B
  signC : IsSignMatrix C
  signD : IsSignMatrix D
  circA : ∃ a : ZMod n → ℤ, A = Matrix.circulant a
  circB : ∃ b : ZMod n → ℤ, B = Matrix.circulant b
  circC : ∃ c : ZMod n → ℤ, C = Matrix.circulant c
  circD : ∃ d : ZMod n → ℤ, D = Matrix.circulant d
  sum_mul_transpose :
    A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * n : ℤ) • (1 : Matrix (ZMod n) (ZMod n) ℤ)

/-- Every strict Williamson quadruple is a Goethals–Seidel quadruple. -/
theorem IsWilliamson.toGoethalsSeidel {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D) :
    IsGoethalsSeidel A B C D where
  signA := h.signA
  signB := h.signB
  signC := h.signC
  signD := h.signD
  circA := h.circA
  circB := h.circB
  circC := h.circC
  circD := h.circD
  sum_mul_transpose := by
    rw [h.symmA.eq, h.symmB.eq, h.symmC.eq, h.symmD.eq]
    exact h.sum_sq

/-- The reversal (back-diagonal) involution matrix `R` on `ZMod n` with `R i j = 1` iff `i + j = 0`. -/
def revMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.of fun i j => if i + j = 0 then 1 else 0

private lemma mul_revMatrix_apply {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℤ)
    (i j : ZMod n) : (X * revMatrix n) i j = X i (-j) := by
  simp only [Matrix.mul_apply, revMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (-j)]
  · simp
  · intro k _ hk
    have hne : k + j ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (-j)) h

private lemma revMatrix_transpose (n : ℕ) [NeZero n] :
    (revMatrix n)ᵀ = revMatrix n := by
  ext i j
  simp [revMatrix, add_comm]

private lemma revMatrix_mul_self (n : ℕ) [NeZero n] :
    revMatrix n * revMatrix n = (1 : Matrix (ZMod n) (ZMod n) ℤ) := by
  ext i j
  rw [mul_revMatrix_apply]
  simp only [revMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : i + -j ≠ 0 := by
      intro h0
      exact h (sub_eq_zero.mp (by rwa [sub_eq_add_neg]))
    simp [h, hne]

private lemma circulant_mul_revMatrix_transpose {n : ℕ} [NeZero n] (v : ZMod n → ℤ) :
    (Matrix.circulant v * revMatrix n)ᵀ = Matrix.circulant v * revMatrix n := by
  ext i j
  simp only [Matrix.transpose_apply, mul_revMatrix_apply, Matrix.circulant_apply]
  congr 1
  abel

private lemma revMatrix_mul_circulant_transpose {n : ℕ} [NeZero n] (v : ZMod n → ℤ) :
    revMatrix n * (Matrix.circulant v)ᵀ = Matrix.circulant v * revMatrix n := by
  have h := circulant_mul_revMatrix_transpose v
  rw [Matrix.transpose_mul, revMatrix_transpose] at h
  exact h

private lemma circ_rev_mul_transpose {n : ℕ} [NeZero n] (v w : ZMod n → ℤ) :
    (Matrix.circulant v * revMatrix n) * (Matrix.circulant w * revMatrix n)ᵀ =
      Matrix.circulant v * (Matrix.circulant w)ᵀ := by
  rw [Matrix.transpose_mul, revMatrix_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (revMatrix n), revMatrix_mul_self, Matrix.one_mul]

private lemma circ_rev_mul_circ_transpose {n : ℕ} [NeZero n] (v w : ZMod n → ℤ) :
    (Matrix.circulant v * revMatrix n) * (Matrix.circulant w)ᵀ =
      (Matrix.circulant w * Matrix.circulant v) * revMatrix n := by
  rw [Matrix.mul_assoc, revMatrix_mul_circulant_transpose, ← Matrix.mul_assoc,
    Matrix.circulant_mul_comm v w]

private lemma circ_mul_circ_rev_transpose {n : ℕ} [NeZero n] (v w : ZMod n → ℤ) :
    Matrix.circulant v * (Matrix.circulant w * revMatrix n)ᵀ =
      (Matrix.circulant v * Matrix.circulant w) * revMatrix n := by
  rw [circulant_mul_revMatrix_transpose, Matrix.mul_assoc]

private lemma mul_transpose_sum {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℤ) (i j : ι) :
    ∑ x : ι, X i x * Y j x = (X * Yᵀ) i j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- The `4n × 4n` Goethals–Seidel array built from four `n × n` blocks `A, B, C, D`
and the reversal involution `R = revMatrix n`:
```
[   A       B R     C R     D R  ]
[ -(B R)     A    -(Dᵀ R)   Cᵀ R ]
[ -(C R)   Dᵀ R      A    -(Bᵀ R)]
[ -(D R) -(Cᵀ R)   Bᵀ R      A   ]
```
-/
def goethalsSeidelArray {n : ℕ} [NeZero n] (A B C D : Matrix (ZMod n) (ZMod n) ℤ) :
    Matrix (Fin 4 × ZMod n) (Fin 4 × ZMod n) ℤ :=
  let R := revMatrix n
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ =>
    match r, c with
    | 0, 0 =>   A i j          | 0, 1 =>  (B * R) i j    | 0, 2 =>  (C * R) i j    | 0, 3 =>  (D * R) i j
    | 1, 0 => -(B * R) i j     | 1, 1 =>   A i j         | 1, 2 => -(Dᵀ * R) i j   | 1, 3 =>  (Cᵀ * R) i j
    | 2, 0 => -(C * R) i j     | 2, 1 =>  (Dᵀ * R) i j   | 2, 2 =>   A i j         | 2, 3 => -(Bᵀ * R) i j
    | 3, 0 => -(D * R) i j     | 3, 1 => -(Cᵀ * R) i j   | 3, 2 =>  (Bᵀ * R) i j   | 3, 3 =>   A i j

/-- **Goethals–Seidel Construction Theorem (Goethals–Seidel 1970)**:
For every `n ≥ 1` and any four circulant `±1`-matrices `A, B, C, D` satisfying
`A Aᵀ + B Bᵀ + C Cᵀ + D Dᵀ = 4n I`, the `4n × 4n` Goethals–Seidel array is a
Hadamard matrix (`Matrix.IsHadamard`). -/
theorem IsGoethalsSeidel.goethalsSeidelArray_isHadamard {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsGoethalsSeidel A B C D) :
    (goethalsSeidelArray A B C D).IsHadamard := by
  have hcard_reg : IsRegular (Fintype.card (Fin 4 × ZMod n) : ℤ) := by
    have hne : (Fintype.card (Fin 4 × ZMod n) : ℤ) ≠ 0 := by
      simp [Fintype.card_prod, ZMod.card, NeZero.ne n]
    exact isRegular_iff_ne_zero.mpr hne
  refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ hcard_reg
  · rintro ⟨r, i⟩ ⟨c, j⟩
    fin_cases r <;> fin_cases c <;>
      simp only [goethalsSeidelArray, Matrix.of_apply, mul_revMatrix_apply, Matrix.transpose_apply]
    · exact mem_unitary_of_sign (h.signA i j)
    · exact mem_unitary_of_sign (h.signB i (-j))
    · exact mem_unitary_of_sign (h.signC i (-j))
    · exact mem_unitary_of_sign (h.signD i (-j))
    · exact neg_mem_unitary_of_sign (h.signB i (-j))
    · exact mem_unitary_of_sign (h.signA i j)
    · exact neg_mem_unitary_of_sign (h.signD (-j) i)
    · exact mem_unitary_of_sign (h.signC (-j) i)
    · exact neg_mem_unitary_of_sign (h.signC i (-j))
    · exact mem_unitary_of_sign (h.signD (-j) i)
    · exact mem_unitary_of_sign (h.signA i j)
    · exact neg_mem_unitary_of_sign (h.signB (-j) i)
    · exact neg_mem_unitary_of_sign (h.signD i (-j))
    · exact neg_mem_unitary_of_sign (h.signC (-j) i)
    · exact mem_unitary_of_sign (h.signB (-j) i)
    · exact mem_unitary_of_sign (h.signA i j)
  · rcases h.circA with ⟨a, rfl⟩
    rcases h.circB with ⟨b, rfl⟩
    rcases h.circC with ⟨c, rfl⟩
    rcases h.circD with ⟨d, rfl⟩
    let b' : ZMod n → ℤ := fun k => b (-k)
    let c' : ZMod n → ℤ := fun k => c (-k)
    let d' : ZMod n → ℤ := fun k => d (-k)
    have hBt : (Matrix.circulant b)ᵀ = Matrix.circulant b' := Matrix.transpose_circulant b
    have hCt : (Matrix.circulant c)ᵀ = Matrix.circulant c' := Matrix.transpose_circulant c
    have hDt : (Matrix.circulant d)ᵀ = Matrix.circulant d' := Matrix.transpose_circulant d
    have hBt_t : (Matrix.circulant b')ᵀ = Matrix.circulant b := by rw [← hBt, Matrix.transpose_transpose]
    have hCt_t : (Matrix.circulant c')ᵀ = Matrix.circulant c := by rw [← hCt, Matrix.transpose_transpose]
    have hDt_t : (Matrix.circulant d')ᵀ = Matrix.circulant d := by rw [← hDt, Matrix.transpose_transpose]
    ext ⟨r, i⟩ ⟨k, j⟩
    have hsum := congrFun (congrFun h.sum_mul_transpose i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, hBt, hCt, hDt] at hsum
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Prod.mk.injEq, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      Nat.cast_mul, Nat.cast_ofNat]
    fin_cases r <;> fin_cases k <;>
      simp only [goethalsSeidelArray, Matrix.of_apply, neg_mul, mul_neg, neg_neg,
        Finset.sum_neg_distrib, mul_transpose_sum, hBt, hCt, hDt,
        circ_rev_mul_transpose, circ_rev_mul_circ_transpose, circ_mul_circ_rev_transpose,
        hBt_t, hCt_t, hDt_t, Fin.mk.injEq]
    · -- (0, 0)
      simpa using hsum
    · -- (0, 1)
      have h1 : Matrix.circulant a * Matrix.circulant b = Matrix.circulant b * Matrix.circulant a :=
        Matrix.circulant_mul_comm a b
      have h2 : Matrix.circulant c * Matrix.circulant d = Matrix.circulant d * Matrix.circulant c :=
        Matrix.circulant_mul_comm c d
      have h1e := congrFun (congrFun (congrArg (· * revMatrix n) h1) i) j
      have h2e := congrFun (congrFun h2 i) j
      simp; linarith
    · -- (0, 2)
      have h1 : Matrix.circulant a * Matrix.circulant c = Matrix.circulant c * Matrix.circulant a :=
        Matrix.circulant_mul_comm a c
      have h2 : Matrix.circulant b * Matrix.circulant d = Matrix.circulant d * Matrix.circulant b :=
        Matrix.circulant_mul_comm b d
      have h1e := congrFun (congrFun (congrArg (· * revMatrix n) h1) i) j
      have h2e := congrFun (congrFun h2 i) j
      simp; linarith
    · -- (0, 3)
      have h1 : Matrix.circulant a * Matrix.circulant d = Matrix.circulant d * Matrix.circulant a :=
        Matrix.circulant_mul_comm a d
      have h2 : Matrix.circulant b * Matrix.circulant c = Matrix.circulant c * Matrix.circulant b :=
        Matrix.circulant_mul_comm b c
      have h1e := congrFun (congrFun (congrArg (· * revMatrix n) h1) i) j
      have h2e := congrFun (congrFun h2 i) j
      simp; linarith
    · -- (1, 0)
      have h1 : Matrix.circulant a * Matrix.circulant b = Matrix.circulant b * Matrix.circulant a :=
        Matrix.circulant_mul_comm a b
      have h2 : Matrix.circulant d' * Matrix.circulant c' = Matrix.circulant c' * Matrix.circulant d' :=
        Matrix.circulant_mul_comm d' c'
      have h1e := congrFun (congrFun (congrArg (· * revMatrix n) h1) i) j
      have h2e := congrFun (congrFun h2 i) j
      simp; linarith
    · -- (1, 1)
      have hc1 : Matrix.circulant c' * Matrix.circulant c = Matrix.circulant c * Matrix.circulant c' :=
        Matrix.circulant_mul_comm c' c
      have hd1 : Matrix.circulant d' * Matrix.circulant d = Matrix.circulant d * Matrix.circulant d' :=
        Matrix.circulant_mul_comm d' d
      have hc1e := congrFun (congrFun hc1 i) j
      have hd1e := congrFun (congrFun hd1 i) j
      simp; linarith
    · -- (1, 2)
      have h1 : Matrix.circulant b * Matrix.circulant c' = Matrix.circulant c' * Matrix.circulant b :=
        Matrix.circulant_mul_comm b c'
      have h2 : Matrix.circulant a * Matrix.circulant d' = Matrix.circulant d' * Matrix.circulant a :=
        Matrix.circulant_mul_comm a d'
      have h1e := congrFun (congrFun h1 i) j
      have h2e := congrFun (congrFun (congrArg (· * revMatrix n) h2) i) j
      simp; linarith
    · -- (1, 3)
      have h1 : Matrix.circulant b * Matrix.circulant d' = Matrix.circulant d' * Matrix.circulant b :=
        Matrix.circulant_mul_comm b d'
      have h2 : Matrix.circulant a * Matrix.circulant c' = Matrix.circulant c' * Matrix.circulant a :=
        Matrix.circulant_mul_comm a c'
      have h1e := congrFun (congrFun h1 i) j
      have h2e := congrFun (congrFun (congrArg (· * revMatrix n) h2) i) j
      simp; linarith
    · -- (2, 0)
      have h1 : Matrix.circulant a * Matrix.circulant c = Matrix.circulant c * Matrix.circulant a :=
        Matrix.circulant_mul_comm a c
      have h2 : Matrix.circulant d' * Matrix.circulant b' = Matrix.circulant b' * Matrix.circulant d' :=
        Matrix.circulant_mul_comm d' b'
      have h1e := congrFun (congrFun (congrArg (· * revMatrix n) h1) i) j
      have h2e := congrFun (congrFun h2 i) j
      simp; linarith
    · -- (2, 1)
      have h1 : Matrix.circulant c * Matrix.circulant b' = Matrix.circulant b' * Matrix.circulant c :=
        Matrix.circulant_mul_comm c b'
      have h2 : Matrix.circulant a * Matrix.circulant d' = Matrix.circulant d' * Matrix.circulant a :=
        Matrix.circulant_mul_comm a d'
      have h1e := congrFun (congrFun h1 i) j
      have h2e := congrFun (congrFun (congrArg (· * revMatrix n) h2) i) j
      simp; linarith
    · -- (2, 2)
      have hb1 : Matrix.circulant b' * Matrix.circulant b = Matrix.circulant b * Matrix.circulant b' :=
        Matrix.circulant_mul_comm b' b
      have hd1 : Matrix.circulant d' * Matrix.circulant d = Matrix.circulant d * Matrix.circulant d' :=
        Matrix.circulant_mul_comm d' d
      have hb1e := congrFun (congrFun hb1 i) j
      have hd1e := congrFun (congrFun hd1 i) j
      simp; linarith
    · -- (2, 3)
      have h1 : Matrix.circulant c * Matrix.circulant d' = Matrix.circulant d' * Matrix.circulant c :=
        Matrix.circulant_mul_comm c d'
      have h2 : Matrix.circulant a * Matrix.circulant b' = Matrix.circulant b' * Matrix.circulant a :=
        Matrix.circulant_mul_comm a b'
      have h1e := congrFun (congrFun h1 i) j
      have h2e := congrFun (congrFun (congrArg (· * revMatrix n) h2) i) j
      simp; linarith
    · -- (3, 0)
      have h1 : Matrix.circulant a * Matrix.circulant d = Matrix.circulant d * Matrix.circulant a :=
        Matrix.circulant_mul_comm a d
      have h2 : Matrix.circulant c' * Matrix.circulant b' = Matrix.circulant b' * Matrix.circulant c' :=
        Matrix.circulant_mul_comm c' b'
      have h1e := congrFun (congrFun (congrArg (· * revMatrix n) h1) i) j
      have h2e := congrFun (congrFun h2 i) j
      simp; linarith
    · -- (3, 1)
      have h1 : Matrix.circulant d * Matrix.circulant b' = Matrix.circulant b' * Matrix.circulant d :=
        Matrix.circulant_mul_comm d b'
      have h2 : Matrix.circulant a * Matrix.circulant c' = Matrix.circulant c' * Matrix.circulant a :=
        Matrix.circulant_mul_comm a c'
      have h1e := congrFun (congrFun h1 i) j
      have h2e := congrFun (congrFun (congrArg (· * revMatrix n) h2) i) j
      simp; linarith
    · -- (3, 2)
      have h1 : Matrix.circulant d * Matrix.circulant c' = Matrix.circulant c' * Matrix.circulant d :=
        Matrix.circulant_mul_comm d c'
      have h2 : Matrix.circulant a * Matrix.circulant b' = Matrix.circulant b' * Matrix.circulant a :=
        Matrix.circulant_mul_comm a b'
      have h1e := congrFun (congrFun h1 i) j
      have h2e := congrFun (congrFun (congrArg (· * revMatrix n) h2) i) j
      simp; linarith
    · -- (3, 3)
      have hb1 : Matrix.circulant b' * Matrix.circulant b = Matrix.circulant b * Matrix.circulant b' :=
        Matrix.circulant_mul_comm b' b
      have hc1 : Matrix.circulant c' * Matrix.circulant c = Matrix.circulant c * Matrix.circulant c' :=
        Matrix.circulant_mul_comm c' c
      have hb1e := congrFun (congrFun hb1 i) j
      have hc1e := congrFun (congrFun hc1 i) j
      simp; linarith

/-- The concrete `4n × 4n` Hadamard matrix on `Fin (4 * n)` arising from a Goethals–Seidel quadruple. -/
def goethalsSeidelHadamardFin {n : ℕ} [NeZero n]
    (A B C D : Matrix (ZMod n) (ZMod n) ℤ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ :=
  Matrix.reindex (williamsonIndexEquiv n) (williamsonIndexEquiv n) (goethalsSeidelArray A B C D)

/-- Goethals–Seidel matrices of order `n` yield a `Matrix.IsHadamard` matrix of order `4n`
on `Fin (4 * n)`. -/
theorem IsGoethalsSeidel.goethalsSeidelHadamardFin_isHadamard {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsGoethalsSeidel A B C D) :
    (goethalsSeidelHadamardFin A B C D).IsHadamard :=
  h.goethalsSeidelArray_isHadamard.reindex (williamsonIndexEquiv n) (williamsonIndexEquiv n)

/-- Existence of Goethals–Seidel matrices of order `n` implies existence of a
Hadamard matrix of order `4n`. -/
theorem IsGoethalsSeidel.exists_hadamard {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsGoethalsSeidel A B C D) :
    ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ, H.IsHadamard :=
  ⟨goethalsSeidelHadamardFin A B C D, h.goethalsSeidelHadamardFin_isHadamard⟩

/-! ### Section 2: Structural and number-theoretic necessary conditions -/

/-- The first-row sum of a matrix indexed by `ZMod n`. For a circulant matrix, every row
has this same sum. -/
def rowSum {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℤ) : ℤ :=
  ∑ j : ZMod n, M 0 j

private lemma circulant_row_sum_const {n : ℕ} [NeZero n] (v : ZMod n → ℤ) (i : ZMod n) :
    ∑ j : ZMod n, Matrix.circulant v i j = ∑ k : ZMod n, v k := by
  simp only [Matrix.circulant_apply]
  exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun _ => rfl

private lemma circulant_rowSum_eq_sum {n : ℕ} [NeZero n] (v : ZMod n → ℤ) :
    rowSum (Matrix.circulant v) = ∑ k : ZMod n, v k :=
  circulant_row_sum_const v 0

private lemma sum_row_zero_circulant_mul_transpose {n : ℕ} [NeZero n] (v : ZMod n → ℤ) :
    ∑ j : ZMod n, (Matrix.circulant v * (Matrix.circulant v)ᵀ) 0 j =
      (rowSum (Matrix.circulant v)) ^ 2 := by
  rw [Matrix.transpose_circulant]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  have h1 : ∀ k : ZMod n,
      ∑ j : ZMod n, Matrix.circulant v 0 k * Matrix.circulant (fun t => v (-t)) k j =
        Matrix.circulant v 0 k * rowSum (Matrix.circulant v) := by
    intro k
    rw [← Finset.mul_sum, circulant_row_sum_const, circulant_rowSum_eq_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun _ => rfl
  simp_rw [h1]
  rw [← Finset.sum_mul, sq]
  rfl

/-- **Row-sum Four-Squares Theorem** (for all `n ≥ 1`, Goethals–Seidel and hence Williamson):
For any Goethals–Seidel quadruple `(A, B, C, D)` of order `n`, the squares of the row sums
sum to `4n`: `r_A^2 + r_B^2 + r_C^2 + r_D^2 = 4n`. -/
theorem IsGoethalsSeidel.rowSum_sq_sum_eq {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsGoethalsSeidel A B C D) :
    (rowSum A) ^ 2 + (rowSum B) ^ 2 + (rowSum C) ^ 2 + (rowSum D) ^ 2 = 4 * (n : ℤ) := by
  rcases h.circA with ⟨a, rfl⟩
  rcases h.circB with ⟨b, rfl⟩
  rcases h.circC with ⟨c, rfl⟩
  rcases h.circD with ⟨d, rfl⟩
  have hrow : ∑ j : ZMod n, (Matrix.circulant a * (Matrix.circulant a)ᵀ +
      Matrix.circulant b * (Matrix.circulant b)ᵀ +
      Matrix.circulant c * (Matrix.circulant c)ᵀ +
      Matrix.circulant d * (Matrix.circulant d)ᵀ) 0 j =
      ∑ j : ZMod n, ((4 * n : ℤ) • (1 : Matrix (ZMod n) (ZMod n) ℤ)) 0 j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrFun (congrFun h.sum_mul_transpose 0) j
  simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_row_zero_circulant_mul_transpose,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hrow
  have hrhs : ∑ j : ZMod n, (4 * (n : ℤ)) * (if (0 : ZMod n) = j then (1 : ℤ) else 0) =
      4 * (n : ℤ) := by
    simp
  linarith

/-- **Row-sum Four-Squares Theorem for Williamson matrices** (for all `n ≥ 1`, odd or even):
`r_A^2 + r_B^2 + r_C^2 + r_D^2 = 4n`. -/
theorem IsWilliamson.rowSum_sq_sum_eq {n : ℕ} [NeZero n]
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D) :
    (rowSum A) ^ 2 + (rowSum B) ^ 2 + (rowSum C) ^ 2 + (rowSum D) ^ 2 = 4 * (n : ℤ) :=
  h.toGoethalsSeidel.rowSum_sq_sum_eq

/-- **Mod-3 Three-Equal-Block Obstruction**: for any `n ≡ 2 (mod 3)` (e.g. `n = 5, 11, 17, 23, 29, 35, ...`),
no Goethals–Seidel quadruple can have three blocks with equal squared row sums
(since `r_A^2 + 3 r_B^2 ≡ r_A^2 ∈ {0, 1} (mod 3)`, whereas `4n ≡ 2 (mod 3)`). -/
theorem IsGoethalsSeidel.not_three_equal_sq_rowSum_of_mod_three {n : ℕ} [NeZero n]
    (hmod : n % 3 = 2) {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsGoethalsSeidel A B C D)
    (hBC : (rowSum B) ^ 2 = (rowSum C) ^ 2) (hCD : (rowSum C) ^ 2 = (rowSum D) ^ 2) : False := by
  have hsq := h.rowSum_sq_sum_eq
  have hsq' : (rowSum A) ^ 2 + 3 * (rowSum B) ^ 2 = 4 * (n : ℤ) := by linarith
  have hn3 : (n : ℤ) % 3 = 2 := by exact_mod_cast hmod
  have hrem : (rowSum A) % 3 = 0 ∨ (rowSum A) % 3 = 1 ∨ (rowSum A) % 3 = 2 := by omega
  have hsq_mod : ((rowSum A) ^ 2) % 3 = 0 ∨ ((rowSum A) ^ 2) % 3 = 1 := by
    have hdiv : rowSum A = 3 * (rowSum A / 3) + rowSum A % 3 := by omega
    rcases hrem with hr | hr | hr
    · left; rw [hdiv, hr]; ring_nf; omega
    · right; rw [hdiv, hr]; ring_nf; omega
    · right; rw [hdiv, hr]; ring_nf; omega
  omega

/-- Corollary for strict Williamson matrices: when `n ≡ 2 (mod 3)`, no strict Williamson quadruple
can satisfy `B = ±C` and `C = ±D`. -/
theorem IsWilliamson.not_three_equal_of_mod_three {n : ℕ} [NeZero n]
    (hmod : n % 3 = 2) {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D)
    (hBC : B = C ∨ B = -C) (hCD : C = D ∨ C = -D) : False := by
  have hrow_neg : ∀ M : Matrix (ZMod n) (ZMod n) ℤ, rowSum (-M) = -rowSum M := fun M => by
    simp [rowSum, Matrix.neg_apply, Finset.sum_neg_distrib]
  have h1 : (rowSum B) ^ 2 = (rowSum C) ^ 2 := by
    rcases hBC with rfl | rfl
    · rfl
    · rw [hrow_neg]; ring
  have h2 : (rowSum C) ^ 2 = (rowSum D) ^ 2 := by
    rcases hCD with rfl | rfl
    · rfl
    · rw [hrow_neg]; ring
  exact h.toGoethalsSeidel.not_three_equal_sq_rowSum_of_mod_three hmod h1 h2

/-- Helper: if a finite set `s` admits a fixed-point-free involution `g` preserving `f`,
then `∑ x ∈ s, f x` is even. -/
lemma even_sum_of_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℤ) (g : α → α)
    (hg_mem : ∀ x ∈ s, g x ∈ s)
    (hg_inv : ∀ x ∈ s, g (g x) = x)
    (hg_ne : ∀ x ∈ s, g x ≠ x)
    (hg_eq : ∀ x ∈ s, f (g x) = f x) :
    Even (∑ x ∈ s, f x) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨a, ha⟩ := hne
      set b := g a
      have hb : b ∈ s := hg_mem a ha
      have hba : b ≠ a := hg_ne a ha
      have hgb : g b = a := hg_inv a ha
      have hfb : f b = f a := hg_eq a ha
      set s' := (s.erase a).erase b
      have hb_in : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
      have hsub : ∀ x ∈ s', x ∈ s := fun x hx =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hs'_card : s'.card < k := by
        have h1 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hb_in
        have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      have hg_mem' : ∀ x ∈ s', g x ∈ s' := by
        intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxs : x ∈ s := hsub x hx
        have hgx_ne_b : g x ≠ b := fun h => hxa (by rw [← hg_inv x hxs, h, hgb])
        have hgx_ne_a : g x ≠ a := fun h => hxb (by rw [← hg_inv x hxs, h])
        exact Finset.mem_erase.mpr ⟨hgx_ne_b, Finset.mem_erase.mpr ⟨hgx_ne_a, hg_mem x hxs⟩⟩
      have heven' : Even (∑ x ∈ s', f x) :=
        ih s'.card hs'_card s' hg_mem'
          (fun x hx => hg_inv x (hsub x hx))
          (fun x hx => hg_ne x (hsub x hx))
          (fun x hx => hg_eq x (hsub x hx)) rfl
      have hsplit : ∑ x ∈ s, f x = f a + f b + ∑ x ∈ s', f x := by
        rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hb_in, add_assoc]
      rw [hsplit, hfb]
      rcases heven' with ⟨t, ht⟩
      exact ⟨f a + t, by linarith⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma two_mul_inj_of_odd {n : ℕ} (hn : Odd n) {x y : ZMod n}
    (h : (2 : ZMod n) * x = 2 * y) : x = y := by
  rcases hn with ⟨m, rfl⟩
  have hinv : ((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2 = 1 := by
    have h1 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
    push_cast at h1 ⊢
    linear_combination h1
  calc x = 1 * x := (one_mul x).symm
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * x) := by rw [← mul_assoc, hinv]
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * y) := by rw [h]
    _ = 1 * y := by rw [← mul_assoc, hinv]
    _ = y := one_mul y

private lemma neg_ne_self_of_odd {n : ℕ} (hn : Odd n) {x : ZMod n} (hx : x ≠ 0) :
    -x ≠ x := by
  intro h
  have h2 : (2 : ZMod n) * x = 2 * 0 := by
    rw [mul_zero, two_mul]
    linear_combination -h
  exact hx (two_mul_inj_of_odd hn h2)

/-- For any odd `n` and any symmetric circulant `±1`-matrix `M` of order `n`,
`rowSum M ≡ M 0 0 * n (mod 4)`. -/
theorem symm_circulant_sign_rowSum_mod_four {n : ℕ} [NeZero n] (hn : Odd n)
    {M : Matrix (ZMod n) (ZMod n) ℤ}
    (hsign : IsSignMatrix M) (hsymm : M.IsSymm) (hcirc : ∃ v, M = Matrix.circulant v) :
    4 ∣ (rowSum M - M 0 0 * (n : ℤ)) := by
  rcases hcirc with ⟨v, rfl⟩
  have hvsymm : ∀ k : ZMod n, v (-k) = v k := Matrix.circulant_isSymm_iff.mp hsymm
  have hvsign : ∀ k : ZMod n, v k = 1 ∨ v k = -1 := fun k => by
    simpa [Matrix.circulant_apply] using hsign k 0
  have hM00 : Matrix.circulant v 0 0 = v 0 := by simp [Matrix.circulant_apply]
  rw [circulant_rowSum_eq_sum, hM00]
  set d : ZMod n → ℤ := fun k => if v k = v 0 then 0 else -v 0
  have hvd : ∀ k : ZMod n, v k - v 0 = 2 * d k := by
    intro k
    rcases hvsign 0 with h0 | h0 <;> rcases hvsign k with hk | hk <;> simp [d, h0, hk]
  have hd_zero : d 0 = 0 := by simp [d]
  have hd_symm : ∀ k : ZMod n, d (-k) = d k := fun k => by simp [d, hvsymm k]
  have hdiff : (∑ k : ZMod n, v k) - v 0 * (n : ℤ) =
      2 * ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, d k := by
    have hcard : v 0 * (n : ℤ) = ∑ _k : ZMod n, v 0 := by
      simp [ZMod.card, mul_comm]
    rw [hcard, ← Finset.sum_sub_distrib]
    simp_rw [hvd, ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ 0), hd_zero, zero_add]
  have heven : Even (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, d k) :=
    even_sum_of_involution ((Finset.univ : Finset (ZMod n)).erase 0) d (fun k => -k)
      (fun k hk => Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩)
      (fun k _ => neg_neg k)
      (fun k hk => neg_ne_self_of_odd hn (Finset.mem_erase.mp hk).1)
      (fun k _ => hd_symm k)
  rw [hdiff]
  rcases heven with ⟨t, ht⟩
  exact ⟨t, by linarith⟩

/-- For any odd `n` and any symmetric circulant `±1`-matrix `M` of order `n`,
its row sum is odd. -/
theorem symm_circulant_sign_odd_rowSum {n : ℕ} [NeZero n] (hn : Odd n)
    {M : Matrix (ZMod n) (ZMod n) ℤ}
    (hsign : IsSignMatrix M) (hsymm : M.IsSymm) (hcirc : ∃ v, M = Matrix.circulant v) :
    Odd (rowSum M) := by
  obtain ⟨q, hq⟩ := symm_circulant_sign_rowSum_mod_four hn hsign hsymm hcirc
  rcases hn with ⟨m, rfl⟩
  rcases hsign 0 0 with h0 | h0
  · refine ⟨2 * q + (m : ℤ), ?_⟩
    rw [h0] at hq
    push_cast at hq
    linarith
  · refine ⟨2 * q - (m : ℤ) - 1, ?_⟩
    rw [h0] at hq
    push_cast at hq
    linarith

private lemma circulant_sq_apply_symm {n : ℕ} [NeZero n] {v : ZMod n → ℤ}
    (hvsymm : ∀ k : ZMod n, v (-k) = v k) (i j : ZMod n) :
    (Matrix.circulant v * Matrix.circulant v) i j =
      ∑ t : ZMod n, v t * v (t + (i - j)) := by
  simp only [Matrix.mul_apply, Matrix.circulant_apply]
  refine (Fintype.sum_equiv (Equiv.addRight i) _ _ fun t => ?_).symm
  simp only [Equiv.coe_addRight]
  have h1 : i - (t + i) = -t := by abel
  have h2 : t + i - j = t + (i - j) := by abel
  rw [h1, h2, hvsymm t]

private lemma autocorr_mod_eight_of_odd {n : ℕ} [NeZero n] (hn : Odd n)
    {v : ZMod n → ℤ} (hvsign : ∀ t, v t = 1 ∨ v t = -1)
    (hvsymm : ∀ t, v (-t) = v t) (k : ZMod n) :
    ∃ q : ℤ, ∑ t : ZMod n, v t * v (t + (-2 * k)) =
      (n : ℤ) + 4 * (if v k = v 0 then 0 else 1) + 8 * q := by
  set u : ZMod n → ℤ := fun t => if v t = v 0 then 0 else 1
  have hv0_sq : v 0 * v 0 = 1 := by rcases hvsign 0 with h | h <;> simp [h]
  have hvu : ∀ t : ZMod n, v 0 * v t = 1 - 2 * u t := by
    intro t
    rcases hvsign 0 with h0 | h0 <;> rcases hvsign t with ht | ht <;> simp [u, h0, ht]
  have hu_zero : u 0 = 0 := by simp [u]
  have hu_symm : ∀ t : ZMod n, u (-t) = u t := fun t => by simp [u, hvsymm t]
  have hu_sq : ∀ t : ZMod n, u t * u t = u t := fun t => by
    by_cases h : v t = v 0 <;> simp [u, h]
  have hexpand : ∑ t : ZMod n, v t * v (t + (-2 * k)) =
      (n : ℤ) - 4 * (∑ t : ZMod n, u t) + 4 * (∑ t : ZMod n, u t * u (t + (-2 * k))) := by
    have hterm : ∀ t : ZMod n, v t * v (t + (-2 * k)) =
        1 - 2 * u t - 2 * u (t + (-2 * k)) + 4 * (u t * u (t + (-2 * k))) := by
      intro t
      have hprod : (v 0 * v t) * (v 0 * v (t + (-2 * k))) = v t * v (t + (-2 * k)) := by
        calc (v 0 * v t) * (v 0 * v (t + (-2 * k)))
            = (v 0 * v 0) * (v t * v (t + (-2 * k))) := by ring
          _ = v t * v (t + (-2 * k)) := by rw [hv0_sq, one_mul]
      rw [← hprod, hvu t, hvu (t + (-2 * k))]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hshift : ∑ t : ZMod n, u (t + (-2 * k)) = ∑ t : ZMod n, u t :=
      Fintype.sum_equiv (Equiv.addRight (-2 * k)) _ _ fun _ => rfl
    have hones : ∑ _t : ZMod n, (1 : ℤ) = (n : ℤ) := by simp [ZMod.card]
    rw [hshift, hones]
    ring
  have heven1 : Even (∑ t : ZMod n, u t) := by
    rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ 0), hu_zero, zero_add]
    exact even_sum_of_involution ((Finset.univ : Finset (ZMod n)).erase 0) u (fun t => -t)
      (fun t ht => Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp ht).1, Finset.mem_univ _⟩)
      (fun t _ => neg_neg t)
      (fun t ht => neg_ne_self_of_odd hn (Finset.mem_erase.mp ht).1)
      (fun t _ => hu_symm t)
  have heven2 : Even (∑ t ∈ (Finset.univ : Finset (ZMod n)).erase k,
      u t * u (t + (-2 * k))) := by
    refine even_sum_of_involution ((Finset.univ : Finset (ZMod n)).erase k)
      (fun t => u t * u (t + (-2 * k))) (fun t => 2 * k - t) ?_ ?_ ?_ ?_
    · intro t ht
      have htk : t ≠ k := (Finset.mem_erase.mp ht).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      exact htk (by linear_combination -heq)
    · intro t _; ring
    · intro t ht
      have htk : t ≠ k := (Finset.mem_erase.mp ht).1
      intro heq
      have h2 : (2 : ZMod n) * t = 2 * k := by linear_combination -heq
      exact htk (two_mul_inj_of_odd hn h2)
    · intro t _
      have h1 : 2 * k - t = -(t + (-2 * k)) := by ring
      have h2 : 2 * k - t + (-2 * k) = -t := by ring
      rw [h2, h1, hu_symm, hu_symm, mul_comm]
  have hsplit2 : ∑ t : ZMod n, u t * u (t + (-2 * k)) =
      u k + ∑ t ∈ (Finset.univ : Finset (ZMod n)).erase k, u t * u (t + (-2 * k)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun t => u t * u (t + (-2 * k))) (Finset.mem_univ k)]
    have hk : k + (-2 * k) = -k := by ring
    rw [hk, hu_symm, hu_sq]
  rcases heven1 with ⟨q1, hq1⟩
  rcases heven2 with ⟨q2, hq2⟩
  refine ⟨q2 - q1, ?_⟩
  rw [hexpand, hsplit2, hq1, hq2]
  ring

private lemma sign_mul_eq_sub_two_ite {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 - 2 * (if y = x then (0 : ℤ) else 1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- **Williamson's Pointwise Parity Theorem (Williamson 1944)**:
For every odd `n` and every strict Williamson quadruple `(A, B, C, D)` of order `n`,
for every nonzero index `k ∈ ZMod n`:
`A 0 k * B 0 k * C 0 k * D 0 k = -(A 0 0 * B 0 0 * C 0 0 * D 0 0)`. -/
theorem IsWilliamson.parity_odd {n : ℕ} [NeZero n] (hn : Odd n)
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D)
    {k : ZMod n} (hk : k ≠ 0) :
    A 0 k * B 0 k * C 0 k * D 0 k = -(A 0 0 * B 0 0 * C 0 0 * D 0 0) := by
  rcases h.circA with ⟨a, rfl⟩
  rcases h.circB with ⟨b, rfl⟩
  rcases h.circC with ⟨c, rfl⟩
  rcases h.circD with ⟨d, rfl⟩
  have ha_symm := Matrix.circulant_isSymm_iff.mp h.symmA
  have hb_symm := Matrix.circulant_isSymm_iff.mp h.symmB
  have hc_symm := Matrix.circulant_isSymm_iff.mp h.symmC
  have hd_symm := Matrix.circulant_isSymm_iff.mp h.symmD
  have ha_sign : ∀ t, a t = 1 ∨ a t = -1 := fun t => by simpa using h.signA t 0
  have hb_sign : ∀ t, b t = 1 ∨ b t = -1 := fun t => by simpa using h.signB t 0
  have hc_sign : ∀ t, c t = 1 ∨ c t = -1 := fun t => by simpa using h.signC t 0
  have hd_sign : ∀ t, d t = 1 ∨ d t = -1 := fun t => by simpa using h.signD t 0
  have hs_ne : (-2 * k : ZMod n) ≠ 0 := by
    intro h0
    have h2 : (2 : ZMod n) * k = 2 * 0 := by
      rw [mul_zero]
      linear_combination -h0
    exact hk (two_mul_inj_of_odd hn h2)
  have hentry := congrFun (congrFun h.sum_sq (-2 * k)) 0
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hs_ne,
    ↓reduceIte, mul_zero, circulant_sq_apply_symm ha_symm, circulant_sq_apply_symm hb_symm,
    circulant_sq_apply_symm hc_symm, circulant_sq_apply_symm hd_symm, sub_zero] at hentry
  obtain ⟨qa, hqa⟩ := autocorr_mod_eight_of_odd hn ha_sign ha_symm k
  obtain ⟨qb, hqb⟩ := autocorr_mod_eight_of_odd hn hb_sign hb_symm k
  obtain ⟨qc, hqc⟩ := autocorr_mod_eight_of_odd hn hc_sign hc_symm k
  obtain ⟨qd, hqd⟩ := autocorr_mod_eight_of_odd hn hd_sign hd_symm k
  set ua : ℤ := if a k = a 0 then 0 else 1
  set ub : ℤ := if b k = b 0 then 0 else 1
  set uc : ℤ := if c k = c 0 then 0 else 1
  set ud : ℤ := if d k = d 0 then 0 else 1
  have hmod : 4 * ((n : ℤ) + ua + ub + uc + ud) + 8 * (qa + qb + qc + qd) = 0 := by
    linarith
  rcases hn with ⟨m, hm⟩
  have hsum_odd : (ua + ub + uc + ud) % 2 = 1 := by
    have : (n : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    omega
  have hua : ua = 0 ∨ ua = 1 := by by_cases h' : a k = a 0 <;> simp [ua, h']
  have hub : ub = 0 ∨ ub = 1 := by by_cases h' : b k = b 0 <;> simp [ub, h']
  have huc : uc = 0 ∨ uc = 1 := by by_cases h' : c k = c 0 <;> simp [uc, h']
  have hud : ud = 0 ∨ ud = 1 := by by_cases h' : d k = d 0 <;> simp [ud, h']
  have hprod_neg : (1 - 2 * ua) * (1 - 2 * ub) * (1 - 2 * uc) * (1 - 2 * ud) = -1 := by
    rcases hua with h1 | h1 <;> rcases hub with h2 | h2 <;>
    rcases huc with h3 | h3 <;> rcases hud with h4 | h4 <;>
    (rw [h1, h2, h3, h4] at hsum_odd ⊢; omega)
  have hrelA := sign_mul_eq_sub_two_ite (ha_sign 0) (ha_sign k)
  have hrelB := sign_mul_eq_sub_two_ite (hb_sign 0) (hb_sign k)
  have hrelC := sign_mul_eq_sub_two_ite (hc_sign 0) (hc_sign k)
  have hrelD := sign_mul_eq_sub_two_ite (hd_sign 0) (hd_sign k)
  have hsq0 : (a 0 * b 0 * c 0 * d 0) * (a 0 * b 0 * c 0 * d 0) = 1 := by
    have ha0 : a 0 * a 0 = 1 := by rcases ha_sign 0 with h' | h' <;> simp [h']
    have hb0 : b 0 * b 0 = 1 := by rcases hb_sign 0 with h' | h' <;> simp [h']
    have hc0 : c 0 * c 0 = 1 := by rcases hc_sign 0 with h' | h' <;> simp [h']
    have hd0 : d 0 * d 0 = 1 := by rcases hd_sign 0 with h' | h' <;> simp [h']
    calc (a 0 * b 0 * c 0 * d 0) * (a 0 * b 0 * c 0 * d 0)
        = (a 0 * a 0) * (b 0 * b 0) * (c 0 * c 0) * (d 0 * d 0) := by ring
      _ = 1 := by rw [ha0, hb0, hc0, hd0]; ring
  simp only [Matrix.circulant_apply, zero_sub, ha_symm, hb_symm, hc_symm, hd_symm, sub_self]
  have hbig : (a 0 * b 0 * c 0 * d 0) * (a k * b k * c k * d k) = -1 := by
    calc (a 0 * b 0 * c 0 * d 0) * (a k * b k * c k * d k)
        = (a 0 * a k) * (b 0 * b k) * (c 0 * c k) * (d 0 * d k) := by ring
      _ = (1 - 2 * ua) * (1 - 2 * ub) * (1 - 2 * uc) * (1 - 2 * ud) := by
          rw [hrelA, hrelB, hrelC, hrelD]
      _ = -1 := hprod_neg
  calc a k * b k * c k * d k
      = ((a 0 * b 0 * c 0 * d 0) * (a 0 * b 0 * c 0 * d 0)) * (a k * b k * c k * d k) := by
          rw [hsq0, one_mul]
    _ = (a 0 * b 0 * c 0 * d 0) * ((a 0 * b 0 * c 0 * d 0) * (a k * b k * c k * d k)) := by ring
    _ = -(a 0 * b 0 * c 0 * d 0) := by rw [hbig]; ring

/-- **Signed Row-Sum Mod-8 Congruence**:
For every odd `n` and every strict Williamson quadruple `(A, B, C, D)` of order `n`,
the diagonal-normalized row sums satisfy
`A 0 0 * rowSum A + B 0 0 * rowSum B + C 0 0 * rowSum C + D 0 0 * rowSum D ≡ 2n + 2 (mod 8)`. -/
theorem IsWilliamson.signed_rowSum_sum_mod_eight {n : ℕ} [NeZero n] (hn : Odd n)
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D) :
    8 ∣ (A 0 0 * rowSum A + B 0 0 * rowSum B + C 0 0 * rowSum C + D 0 0 * rowSum D -
      (2 * (n : ℤ) + 2)) := by
  rcases h.circA with ⟨a, rfl⟩
  rcases h.circB with ⟨b, rfl⟩
  rcases h.circC with ⟨c, rfl⟩
  rcases h.circD with ⟨d, rfl⟩
  have ha_symm := Matrix.circulant_isSymm_iff.mp h.symmA
  have hb_symm := Matrix.circulant_isSymm_iff.mp h.symmB
  have hc_symm := Matrix.circulant_isSymm_iff.mp h.symmC
  have hd_symm := Matrix.circulant_isSymm_iff.mp h.symmD
  have ha_sign : ∀ t, a t = 1 ∨ a t = -1 := fun t => by simpa using h.signA t 0
  have hb_sign : ∀ t, b t = 1 ∨ b t = -1 := fun t => by simpa using h.signB t 0
  have hc_sign : ∀ t, c t = 1 ∨ c t = -1 := fun t => by simpa using h.signC t 0
  have hd_sign : ∀ t, d t = 1 ∨ d t = -1 := fun t => by simpa using h.signD t 0
  set f : ZMod n → ℤ := fun k =>
    if a 0 * a k + b 0 * b k + c 0 * c k + d 0 * d k = 2 then 0 else -1
  have hf_val : ∀ k : ZMod n, k ≠ 0 →
      a 0 * a k + b 0 * b k + c 0 * c k + d 0 * d k - 2 = 4 * f k := by
    intro k hk
    have hpar := h.parity_odd hn hk
    simp only [Matrix.circulant_apply, zero_sub, ha_symm, hb_symm, hc_symm, hd_symm, sub_self] at hpar
    have h1 : a 0 * a k = 1 ∨ a 0 * a k = -1 := by
      rcases ha_sign 0 with h0 | h0 <;> rcases ha_sign k with h1 | h1 <;> simp [h0, h1]
    have h2 : b 0 * b k = 1 ∨ b 0 * b k = -1 := by
      rcases hb_sign 0 with h0 | h0 <;> rcases hb_sign k with h1 | h1 <;> simp [h0, h1]
    have h3 : c 0 * c k = 1 ∨ c 0 * c k = -1 := by
      rcases hc_sign 0 with h0 | h0 <;> rcases hc_sign k with h1 | h1 <;> simp [h0, h1]
    have h4 : d 0 * d k = 1 ∨ d 0 * d k = -1 := by
      rcases hd_sign 0 with h0 | h0 <;> rcases hd_sign k with h1 | h1 <;> simp [h0, h1]
    have hprod : (a 0 * a k) * (b 0 * b k) * (c 0 * c k) * (d 0 * d k) = -1 := by
      have ha0 : a 0 * a 0 = 1 := by rcases ha_sign 0 with h' | h' <;> simp [h']
      have hb0 : b 0 * b 0 = 1 := by rcases hb_sign 0 with h' | h' <;> simp [h']
      have hc0 : c 0 * c 0 = 1 := by rcases hc_sign 0 with h' | h' <;> simp [h']
      have hd0 : d 0 * d 0 = 1 := by rcases hd_sign 0 with h' | h' <;> simp [h']
      calc (a 0 * a k) * (b 0 * b k) * (c 0 * c k) * (d 0 * d k)
          = (a 0 * b 0 * c 0 * d 0) * (a k * b k * c k * d k) := by ring
        _ = (a 0 * b 0 * c 0 * d 0) * -(a 0 * b 0 * c 0 * d 0) := by rw [hpar]
        _ = -((a 0 * a 0) * (b 0 * b 0) * (c 0 * c 0) * (d 0 * d 0)) := by ring
        _ = -1 := by rw [ha0, hb0, hc0, hd0]; ring
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    (simp only [f, h1, h2, h3, h4] at hprod ⊢; omega)
  have hf_symm : ∀ k : ZMod n, f (-k) = f k := fun k => by
    simp [f, ha_symm k, hb_symm k, hc_symm k, hd_symm k]
  have heven : Even (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, f k) :=
    even_sum_of_involution ((Finset.univ : Finset (ZMod n)).erase 0) f (fun k => -k)
      (fun k hk => Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩)
      (fun k _ => neg_neg k)
      (fun k hk => neg_ne_self_of_odd hn (Finset.mem_erase.mp hk).1)
      (fun k _ => hf_symm k)
  have hsum_eq : Matrix.circulant a 0 0 * rowSum (Matrix.circulant a) +
      Matrix.circulant b 0 0 * rowSum (Matrix.circulant b) +
      Matrix.circulant c 0 0 * rowSum (Matrix.circulant c) +
      Matrix.circulant d 0 0 * rowSum (Matrix.circulant d) - (2 * (n : ℤ) + 2) =
      4 * ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, f k := by
    simp only [Matrix.circulant_apply, sub_self, circulant_rowSum_eq_sum, Finset.mul_sum]
    have hcomb : ∑ k : ZMod n, a 0 * a k + ∑ k : ZMod n, b 0 * b k +
        ∑ k : ZMod n, c 0 * c k + ∑ k : ZMod n, d 0 * d k =
        ∑ k : ZMod n, (a 0 * a k + b 0 * b k + c 0 * c k + d 0 * d k) := by
      simp only [Finset.sum_add_distrib]
    rw [hcomb]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    have h0_val : a 0 * a 0 + b 0 * b 0 + c 0 * c 0 + d 0 * d 0 = 4 := by
      have ha0 : a 0 * a 0 = 1 := by rcases ha_sign 0 with h' | h' <;> simp [h']
      have hb0 : b 0 * b 0 = 1 := by rcases hb_sign 0 with h' | h' <;> simp [h']
      have hc0 : c 0 * c 0 = 1 := by rcases hc_sign 0 with h' | h' <;> simp [h']
      have hd0 : d 0 * d 0 = 1 := by rcases hd_sign 0 with h' | h' <;> simp [h']
      linarith
    have hcard_erase : ((Finset.univ : Finset (ZMod n)).erase 0).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    have h2n : 2 * ((n : ℤ) - 1) =
        ∑ _k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (2 : ℤ) := by
      rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub hn1
      rw [this]; ring
    have hsub : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (a 0 * a k + b 0 * b k + c 0 * c k + d 0 * d k) -
        ∑ _k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (2 : ℤ) =
        4 * ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, f k := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact hf_val k (Finset.mem_erase.mp hk).1
    rw [← Finset.mul_sum]
    linarith
  rw [hsum_eq]
  rcases heven with ⟨t, ht⟩
  exact ⟨t, by linarith⟩

/-- **Infinite-family nonexistence corollary**: for every odd `n ≥ 3`, no strict Williamson
quadruple of order `n` can have `B = ±A` and `D = ±C`. -/
theorem IsWilliamson.not_paired_of_odd {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n)
    {A B C D : Matrix (ZMod n) (ZMod n) ℤ} (h : IsWilliamson A B C D)
    (hAB : B = A ∨ B = -A) (hCD : D = C ∨ D = -C) : False := by
  have : Fact (1 < n) := ⟨by omega⟩
  have h1_ne : (1 : ZMod n) ≠ 0 := by
    intro h1
    have hval : ((1 : ZMod n)).val = (0 : ZMod n).val := congrArg ZMod.val h1
    rw [ZMod.val_one, ZMod.val_zero] at hval
    omega
  have hpar := h.parity_odd hn h1_ne
  rcases h.signA 0 1 with ha1 | ha1 <;> rcases h.signA 0 0 with ha0 | ha0 <;>
  rcases h.signC 0 1 with hc1 | hc1 <;> rcases h.signC 0 0 with hc0 | hc0 <;>
  rcases hAB with rfl | rfl <;> rcases hCD with rfl | rfl <;>
  simp_all [Matrix.neg_apply]

/-- **General two-matrix odd-order obstruction** (needs neither symmetry nor circulancy):
for any finite index type `ι` of odd cardinality `≥ 3`, there do NOT exist two `±1`-matrices
`A, C` satisfying `A * Aᵀ + C * Cᵀ = 2|ι| I`. -/
theorem no_sign_pair_of_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hodd : Odd (Fintype.card ι)) (h3 : 3 ≤ Fintype.card ι)
    {A C : Matrix ι ι ℤ}
    (hsignA : IsSignMatrix A) (hsignC : IsSignMatrix C)
    (hsq : A * Aᵀ + C * Cᵀ = (2 * Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)) : False := by
  obtain ⟨r, s, t, hrs, hrt, hst⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card ι)
  set p : ι → ι → ℤ := fun i k => if A i k = 1 then 0 else 1
  set q : ι → ι → ℤ := fun i k => if C i k = 1 then 0 else 1
  set cnt : ι → ℤ := fun i => ∑ k : ι, (p i k + q i k)
  have hA : ∀ i k, A i k = 1 - 2 * p i k := fun i k => by
    rcases hsignA i k with h | h <;> simp [p, h]
  have hC : ∀ i k, C i k = 1 - 2 * q i k := fun i k => by
    rcases hsignC i k with h | h <;> simp [q, h]
  have hpair_odd : ∀ i j : ι, i ≠ j → (cnt i + cnt j) % 2 = 1 := by
    intro i j hij
    have hentry := congrFun (congrFun hsq i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij, ↓reduceIte, mul_zero] at hentry
    have hexpand : ∑ k : ι, A i k * A j k + ∑ k : ι, C i k * C j k =
        2 * (Fintype.card ι : ℤ) - 2 * (cnt i + cnt j) +
          4 * ∑ k : ι, (p i k * p j k + q i k * q j k) := by
      have hterm : ∀ k : ι, A i k * A j k + C i k * C j k =
          2 - 2 * (p i k + q i k) - 2 * (p j k + q j k) +
            4 * (p i k * p j k + q i k * q j k) := fun k => by
        rw [hA i k, hA j k, hC i k, hC j k]; ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [cnt, Finset.sum_add_distrib]
      ring
    rcases hodd with ⟨m, hm⟩
    have hcard : (Fintype.card ι : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    omega
  have h1 := hpair_odd r s hrs
  have h2 := hpair_odd r t hrt
  have h3' := hpair_odd s t hst
  omega

/-- **Sharp structural nonexistence theorem**: for every odd `n ≥ 3`, there do NOT exist two
symmetric circulant `±1`-matrices `A, C` of order `n` satisfying `A^2 + C^2 = 2n I`.
(Equivalently, Williamson matrices for odd `n ≥ 3` cannot degenerate to two repeated blocks.) -/
theorem no_symm_circulant_pair_of_odd {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n)
    {A C : Matrix (ZMod n) (ZMod n) ℤ}
    (hsignA : IsSignMatrix A) (hsignC : IsSignMatrix C)
    (hsymmA : A.IsSymm) (hsymmC : C.IsSymm)
    (hcircA : ∃ a, A = Matrix.circulant a) (hcircC : ∃ c, C = Matrix.circulant c)
    (hsq : A * A + C * C = (2 * n : ℤ) • (1 : Matrix (ZMod n) (ZMod n) ℤ)) : False := by
  have hw : IsWilliamson A A C C := {
    signA := hsignA, signB := hsignA, signC := hsignC, signD := hsignC
    symmA := hsymmA, symmB := hsymmA, symmC := hsymmC, symmD := hsymmC
    circA := hcircA, circB := hcircA, circC := hcircC, circD := hcircC
    sum_sq := by
      have h2 : A * A + A * A + C * C + C * C =
          (A * A + C * C) + (A * A + C * C) := by abel
      rw [h2, hsq, ← add_smul]
      congr 1
      ring
  }
  exact hw.not_paired_of_odd hn h3 (Or.inl rfl) (Or.inl rfl)

/-! ### Section 3: Kernel-checked reflection bridge (`decide`, zero `native_decide`) -/

/-- Interpret a boolean as a sign in `{1, -1}`. -/
def boolSign (b : Bool) : ℤ := if b then 1 else -1

/-- Convert a `List Bool` into a vector `ZMod n → ℤ` taking values in `{1, -1}`. -/
def vecOfList (n : ℕ) [NeZero n] (l : List Bool) : ZMod n → ℤ :=
  fun k => boolSign (l.getD k.val false)

/-- Circulant matrix generated by a `List Bool`. -/
def circOfList (n : ℕ) [NeZero n] (l : List Bool) : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.circulant (vecOfList n l)

/-- Computable symmetry check for a `List Bool` of length `n`. -/
def checkSymm (n : ℕ) (l : List Bool) : Bool :=
  l.length == n && (List.range n).all fun k =>
    l.getD k false == l.getD ((n - k) % n) false

/-- Count matching entries of two `List Bool`s in linear time. -/
def zipCountEq : List Bool → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => (if x == y then 1 else 0) + zipCountEq xs ys

/-- Rotate a list left by `s` positions. -/
def rotLeft (l : List Bool) (s : ℕ) : List Bool :=
  l.drop s ++ l.take s

/-- Computable `Bool`/`Nat` autocorrelation verifier for a Goethals–Seidel quadruple of order `n`.
Uses half-shift symmetry (`s = 1, ..., n / 2`) and `O(n^2)` boolean comparisons so Lean's kernel
executes `decide` rapidly without `native_decide`. -/
def checkAutocorr (n : ℕ) (a b c d : List Bool) : Bool :=
  a.length == n && b.length == n && c.length == n && d.length == n &&
  (List.range (n / 2)).all fun idx =>
    let s := idx + 1
    zipCountEq a (rotLeft a s) + zipCountEq b (rotLeft b s) +
    zipCountEq c (rotLeft c s) + zipCountEq d (rotLeft d s) == 2 * n

/-- Computable `Bool`/`Nat` verifier for a strict Williamson quadruple of order `n`. -/
def checkWilliamson (n : ℕ) (a b c d : List Bool) : Bool :=
  checkSymm n a && checkSymm n b && checkSymm n c && checkSymm n d &&
  checkAutocorr n a b c d

private lemma boolSign_sign (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

private lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

private lemma boolSign_mul_eq (x y : Bool) :
    boolSign x * boolSign y = 2 * (if x == y then (1 : ℤ) else 0) - 1 := by
  cases x <;> cases y <;> simp [boolSign]

private lemma zipCountEq_eq_sum : ∀ (n : ℕ) (xs ys : List Bool),
    xs.length = n → ys.length = n →
    2 * (zipCountEq xs ys : ℤ) - (n : ℤ) =
      ∑ k : Fin n, boolSign (xs.getD k.val false) * boolSign (ys.getD k.val false)
  | 0, [], [], _, _ => by simp [zipCountEq]
  | n + 1, x :: xs, y :: ys, hxs, hys => by
    simp only [List.length_cons, Nat.succ.injEq] at hxs hys
    rw [Fin.sum_univ_succ]
    simp only [zipCountEq, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ]
    have htail := zipCountEq_eq_sum n xs ys hxs hys
    have hhead := boolSign_mul_eq x y
    have hite : ((if x == y then (1 : ℕ) else 0) : ℤ) = if x == y then (1 : ℤ) else 0 := by
      cases (x == y) <;> simp
    push_cast
    linarith
  | 0, _ :: _, _, hxs, _ => by simp at hxs
  | 0, [], _ :: _, _, hys => by simp at hys
  | _ + 1, [], _, hxs, _ => by simp at hxs
  | _ + 1, _ :: _, [], _, hys => by simp at hys

private lemma rotLeft_length (l : List Bool) (s : ℕ) : (rotLeft l s).length = l.length := by
  simp only [rotLeft, List.length_append, List.length_drop, List.length_take]
  omega

private lemma rotLeft_getD (l : List Bool) (s k : ℕ) (hs : s < l.length) (hk : k < l.length) :
    (rotLeft l s).getD k false = l.getD ((k + s) % l.length) false := by
  have hlen : (rotLeft l s).length = l.length := rotLeft_length l s
  have hmod_lt : (k + s) % l.length < l.length := Nat.mod_lt _ (by omega)
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : k < (rotLeft l s).length),
    List.getElem?_eq_getElem hmod_lt, Option.getD_some]
  simp only [rotLeft]
  by_cases hlt : k < (l.drop s).length
  · rw [List.getElem_append_left hlt, List.getElem_drop]
    congr 1
    have : k < l.length - s := by simpa using hlt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take]
    congr 1
    simp only [List.length_drop] at hlt ⊢
    have h1 : k + s = l.length + (k - (l.length - s)) := by omega
    rw [h1, Nat.add_mod_left]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma val_neg_zmod {n : ℕ} [NeZero n] (k : ZMod n) :
    (-k).val = (n - k.val) % n := by
  have hcast : ((n - k.val : ℕ) : ZMod n) = -k := by
    rw [Nat.cast_sub (le_of_lt k.val_lt), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [← hcast, ZMod.val_natCast]

private lemma circOfList_isSymm {n : ℕ} [NeZero n] {l : List Bool} (h : checkSymm n l = true) :
    (circOfList n l).IsSymm := by
  simp only [checkSymm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨_, hall⟩
  rw [circOfList, Matrix.circulant_isSymm_iff]
  intro k
  simp only [vecOfList, val_neg_zmod]
  rw [← hall k.val k.val_lt]

private lemma finEquiv_symm_val {n : ℕ} [NeZero n] (t : ZMod n) :
    ((ZMod.finEquiv n).toEquiv.symm t).val = t.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

private lemma sum_vecOfList_autocorr {n : ℕ} [NeZero n] (l : List Bool) (hl : l.length = n)
    (s : ZMod n) :
    ∑ t : ZMod n, vecOfList n l t * vecOfList n l (t + s) =
      2 * (zipCountEq l (rotLeft l s.val) : ℤ) - (n : ℤ) := by
  have hrot_len : (rotLeft l s.val).length = n := by rw [rotLeft_length, hl]
  rw [zipCountEq_eq_sum n l (rotLeft l s.val) hl hrot_len]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv.symm _ _ fun t => ?_
  simp only [vecOfList, finEquiv_symm_val, ZMod.val_add]
  have hs : s.val < l.length := by rw [hl]; exact s.val_lt
  have ht : t.val < l.length := by rw [hl]; exact t.val_lt
  rw [rotLeft_getD l s.val t.val hs ht, hl]

private lemma circulant_mul_transpose_apply {n : ℕ} [NeZero n] (v : ZMod n → ℤ)
    (i j : ZMod n) :
    (Matrix.circulant v * (Matrix.circulant v)ᵀ) i j =
      ∑ t : ZMod n, v t * v (t + (j - i)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.circulant_apply]
  refine (Fintype.sum_equiv (Equiv.subLeft i) _ _ fun t => ?_).symm
  simp only [Equiv.subLeft_apply]
  have h1 : i - (i - t) = t := by abel
  have h2 : j - (i - t) = t + (j - i) := by abel
  rw [h1, h2]

private lemma autocorr_neg {n : ℕ} [NeZero n] (v : ZMod n → ℤ) (s : ZMod n) :
    ∑ t : ZMod n, v t * v (t + (-s)) = ∑ t : ZMod n, v t * v (t + s) := by
  refine Fintype.sum_equiv (Equiv.addRight (-s)) _ _ fun t => ?_
  simp only [Equiv.coe_addRight]
  have h1 : t + -s + s = t := by abel
  rw [h1, mul_comm]

/-- **Soundness of the computable Goethals–Seidel verifier**:
whenever `checkAutocorr n a b c d = true`, the four circulant matrices generated by
`a, b, c, d` form a genuine Goethals–Seidel quadruple (`IsGoethalsSeidel`). -/
theorem isGoethalsSeidel_of_check {n : ℕ} [NeZero n] {a b c d : List Bool}
    (h : checkAutocorr n a b c d = true) :
    IsGoethalsSeidel (circOfList n a) (circOfList n b) (circOfList n c) (circOfList n d) := by
  simp only [checkAutocorr, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hla, hlb⟩, hlc⟩, hld⟩, hac⟩
  refine {
    signA := fun i j => boolSign_sign _
    signB := fun i j => boolSign_sign _
    signC := fun i j => boolSign_sign _
    signD := fun i j => boolSign_sign _
    circA := ⟨vecOfList n a, rfl⟩
    circB := ⟨vecOfList n b, rfl⟩
    circC := ⟨vecOfList n c, rfl⟩
    circD := ⟨vecOfList n d, rfl⟩
    sum_mul_transpose := ?_
  }
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    circOfList, circulant_mul_transpose_apply]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, add_zero, ↓reduceIte, mul_one, vecOfList, boolSign_mul_self,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  · simp only [hij, ↓reduceIte, mul_zero]
    set s : ZMod n := j - i
    have hs_ne : s ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    have hs_pos : 0 < s.val := Nat.pos_of_ne_zero fun h0 => hs_ne ((ZMod.val_eq_zero s).mp h0)
    have hs_lt : s.val < n := s.val_lt
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hac
    have hcheck_shift : ∀ u : ZMod n, 0 < u.val → u.val ≤ n / 2 →
        (∑ t : ZMod n, vecOfList n a t * vecOfList n a (t + u)) +
        (∑ t : ZMod n, vecOfList n b t * vecOfList n b (t + u)) +
        (∑ t : ZMod n, vecOfList n c t * vecOfList n c (t + u)) +
        (∑ t : ZMod n, vecOfList n d t * vecOfList n d (t + u)) = 0 := by
      intro u hu_pos hu_le
      have hcnt := hac (u.val - 1) (by omega)
      have hidx : u.val - 1 + 1 = u.val := by omega
      rw [hidx] at hcnt
      rw [sum_vecOfList_autocorr a hla u, sum_vecOfList_autocorr b hlb u,
          sum_vecOfList_autocorr c hlc u, sum_vecOfList_autocorr d hld u]
      have hcntZ : (zipCountEq a (rotLeft a u.val) : ℤ) + (zipCountEq b (rotLeft b u.val) : ℤ) +
          (zipCountEq c (rotLeft c u.val) : ℤ) + (zipCountEq d (rotLeft d u.val) : ℤ) = 2 * (n : ℤ) := by
        exact_mod_cast hcnt
      linarith
    by_cases hle : s.val ≤ n / 2
    · exact hcheck_shift s hs_pos hle
    · rw [← autocorr_neg (vecOfList n a) s, ← autocorr_neg (vecOfList n b) s,
          ← autocorr_neg (vecOfList n c) s, ← autocorr_neg (vecOfList n d) s]
      have hneg_val : (-s).val = n - s.val := by
        rw [val_neg_zmod, Nat.mod_eq_of_lt (by omega)]
      exact hcheck_shift (-s) (by omega) (by omega)

/-- **Soundness of the computable Williamson verifier**:
whenever `checkWilliamson n a b c d = true`, the four circulant matrices generated by
`a, b, c, d` form a genuine strict Williamson quadruple (`IsWilliamson`). -/
theorem isWilliamson_of_check {n : ℕ} [NeZero n] {a b c d : List Bool}
    (h : checkWilliamson n a b c d = true) :
    IsWilliamson (circOfList n a) (circOfList n b) (circOfList n c) (circOfList n d) := by
  simp only [checkWilliamson, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hac⟩
  have hgs := isGoethalsSeidel_of_check (n := n) hac
  have hsymA := circOfList_isSymm (n := n) ha
  have hsymB := circOfList_isSymm (n := n) hb
  have hsymC := circOfList_isSymm (n := n) hc
  have hsymD := circOfList_isSymm (n := n) hd
  refine {
    signA := hgs.signA, signB := hgs.signB, signC := hgs.signC, signD := hgs.signD
    symmA := hsymA, symmB := hsymB, symmC := hsymC, symmD := hsymD
    circA := hgs.circA, circB := hgs.circB, circC := hgs.circC, circD := hgs.circD
    sum_sq := ?_
  }
  have hsum := hgs.sum_mul_transpose
  rwa [hsymA.eq, hsymB.eq, hsymC.eq, hsymD.eq] at hsum

/-! ### Section 4: Machine-verified Williamson & Goethals–Seidel instances and sharpness -/

/-! #### 4.1 All 17 odd orders `n < 35` (every odd order below Đoković's counterexample `n = 35`) -/

/-- Order `n = 1` (trivial; row sums `[1, 1, 1, 1]`, yielding a `4 × 4` Hadamard matrix). -/
def w1A : List Bool := [true]
def w1B : List Bool := [true]
def w1C : List Bool := [true]
def w1D : List Bool := [true]

theorem williamson_1 : IsWilliamson (circOfList 1 w1A) (circOfList 1 w1B)
    (circOfList 1 w1C) (circOfList 1 w1D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_4 : (williamsonHadamardFin (circOfList 1 w1A) (circOfList 1 w1B)
    (circOfList 1 w1C) (circOfList 1 w1D)).IsHadamard :=
  williamson_1.williamsonHadamardFin_isHadamard

/-- Order `n = 3` (Williamson 1944; B = C = D; row sums `[3, -1, -1, -1]`, yielding a `12 × 12` Hadamard matrix). -/
def w3A : List Bool := [true, true, true]
def w3B : List Bool := [true, false, false]
def w3C : List Bool := [true, false, false]
def w3D : List Bool := [true, false, false]

theorem williamson_3 : IsWilliamson (circOfList 3 w3A) (circOfList 3 w3B)
    (circOfList 3 w3C) (circOfList 3 w3D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_12 : (williamsonHadamardFin (circOfList 3 w3A) (circOfList 3 w3B)
    (circOfList 3 w3C) (circOfList 3 w3D)).IsHadamard :=
  williamson_3.williamsonHadamardFin_isHadamard

/-- Order `n = 5` (Turyn 1972, q = 3^2 = 9; row sums `[1, 1, -3, -3]`, yielding a `20 × 20` Hadamard matrix). -/
def w5A : List Bool := [true, false, true, true, false]
def w5B : List Bool := [true, true, false, false, true]
def w5C : List Bool := [true, false, false, false, false]
def w5D : List Bool := [true, false, false, false, false]

theorem williamson_5 : IsWilliamson (circOfList 5 w5A) (circOfList 5 w5B)
    (circOfList 5 w5C) (circOfList 5 w5D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_20 : (williamsonHadamardFin (circOfList 5 w5A) (circOfList 5 w5B)
    (circOfList 5 w5C) (circOfList 5 w5D)).IsHadamard :=
  williamson_5.williamsonHadamardFin_isHadamard

/-- Order `n = 7` (Turyn 1972, q = 13; row sums `[-1, 3, 3, 3]`, yielding a `28 × 28` Hadamard matrix). -/
def w7A : List Bool := [true, false, false, true, true, false, false]
def w7B : List Bool := [true, true, true, false, false, true, true]
def w7C : List Bool := [true, false, true, true, true, true, false]
def w7D : List Bool := [true, false, true, true, true, true, false]

theorem williamson_7 : IsWilliamson (circOfList 7 w7A) (circOfList 7 w7B)
    (circOfList 7 w7C) (circOfList 7 w7D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_28 : (williamsonHadamardFin (circOfList 7 w7A) (circOfList 7 w7B)
    (circOfList 7 w7C) (circOfList 7 w7D)).IsHadamard :=
  williamson_7.williamsonHadamardFin_isHadamard

/-- Order `n = 9` (Turyn 1972, q = 17; row sums `[5, -3, 1, 1]`, yielding a `36 × 36` Hadamard matrix). -/
def w9A : List Bool := [true, false, true, true, true, true, true, true, false]
def w9B : List Bool := [true, true, false, false, false, false, false, false, true]
def w9C : List Bool := [true, false, true, true, false, false, true, true, false]
def w9D : List Bool := [true, false, true, true, false, false, true, true, false]

theorem williamson_9 : IsWilliamson (circOfList 9 w9A) (circOfList 9 w9B)
    (circOfList 9 w9C) (circOfList 9 w9D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_36 : (williamsonHadamardFin (circOfList 9 w9A) (circOfList 9 w9B)
    (circOfList 9 w9C) (circOfList 9 w9D)).IsHadamard :=
  williamson_9.williamsonHadamardFin_isHadamard

/-- Order `n = 11` (exact PSD search; row sums `[-5, -1, 3, 3]`, yielding a `44 × 44` Hadamard matrix). -/
def w11A : List Bool := [true, false, false, false, false, true, true, false, false, false, false]
def w11B : List Bool := [true, true, false, false, true, false, false, true, false, false, true]
def w11C : List Bool := [true, false, false, true, true, true, true, true, true, false, false]
def w11D : List Bool := [true, false, true, false, true, true, true, true, false, true, false]

theorem williamson_11 : IsWilliamson (circOfList 11 w11A) (circOfList 11 w11B)
    (circOfList 11 w11C) (circOfList 11 w11D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_44 : (williamsonHadamardFin (circOfList 11 w11A) (circOfList 11 w11B)
    (circOfList 11 w11C) (circOfList 11 w11D)).IsHadamard :=
  williamson_11.williamsonHadamardFin_isHadamard

/-- Order `n = 13` (Turyn 1972, q = 5^2 = 25; row sums `[5, -3, -3, -3]`, yielding a `52 × 52` Hadamard matrix). -/
def w13A : List Bool := [true, true, true, true, false, true, false, false, true, false, true, true, true]
def w13B : List Bool := [true, false, false, false, true, false, true, true, false, true, false, false, false]
def w13C : List Bool := [true, true, false, false, false, true, false, false, true, false, false, false, true]
def w13D : List Bool := [true, true, false, false, false, true, false, false, true, false, false, false, true]

theorem williamson_13 : IsWilliamson (circOfList 13 w13A) (circOfList 13 w13B)
    (circOfList 13 w13C) (circOfList 13 w13D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_52 : (williamsonHadamardFin (circOfList 13 w13A) (circOfList 13 w13B)
    (circOfList 13 w13C) (circOfList 13 w13D)).IsHadamard :=
  williamson_13.williamsonHadamardFin_isHadamard

/-- Order `n = 15` (Turyn 1972, q = 29; row sums `[3, -1, -5, -5]`, yielding a `60 × 60` Hadamard matrix). -/
def w15A : List Bool := [true, false, false, true, true, false, true, true, true, true, false, true, true, false, false]
def w15B : List Bool := [true, true, true, false, false, true, false, false, false, false, true, false, false, true, true]
def w15C : List Bool := [true, false, true, false, false, false, false, true, true, false, false, false, false, true, false]
def w15D : List Bool := [true, false, true, false, false, false, false, true, true, false, false, false, false, true, false]

theorem williamson_15 : IsWilliamson (circOfList 15 w15A) (circOfList 15 w15B)
    (circOfList 15 w15C) (circOfList 15 w15D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_60 : (williamsonHadamardFin (circOfList 15 w15A) (circOfList 15 w15B)
    (circOfList 15 w15C) (circOfList 15 w15D)).IsHadamard :=
  williamson_15.williamsonHadamardFin_isHadamard

/-- Order `n = 17` (exact PSD search; row sums `[-7, -3, -3, 1]`, yielding a `68 × 68` Hadamard matrix). -/
def w17A : List Bool := [true, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false]
def w17B : List Bool := [true, false, true, false, false, false, true, true, false, false, true, true, false, false, false, true, false]
def w17C : List Bool := [true, false, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false]
def w17D : List Bool := [true, true, false, false, true, false, true, true, false, false, true, true, false, true, false, false, true]

theorem williamson_17 : IsWilliamson (circOfList 17 w17A) (circOfList 17 w17B)
    (circOfList 17 w17C) (circOfList 17 w17D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_68 : (williamsonHadamardFin (circOfList 17 w17A) (circOfList 17 w17B)
    (circOfList 17 w17C) (circOfList 17 w17D)).IsHadamard :=
  williamson_17.williamsonHadamardFin_isHadamard

/-- Order `n = 19` (Turyn 1972, q = 37; row sums `[7, -5, -1, -1]`, yielding a `76 × 76` Hadamard matrix). -/
def w19A : List Bool := [true, true, false, false, true, true, false, true, true, true, true, true, true, false, true, true, false, false, true]
def w19B : List Bool := [true, false, true, true, false, false, true, false, false, false, false, false, false, true, false, false, true, true, false]
def w19C : List Bool := [true, true, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true, true]
def w19D : List Bool := [true, true, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true, true]

theorem williamson_19 : IsWilliamson (circOfList 19 w19A) (circOfList 19 w19B)
    (circOfList 19 w19C) (circOfList 19 w19D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_76 : (williamsonHadamardFin (circOfList 19 w19A) (circOfList 19 w19B)
    (circOfList 19 w19C) (circOfList 19 w19D)).IsHadamard :=
  williamson_19.williamsonHadamardFin_isHadamard

/-- Order `n = 21` (Turyn 1972, q = 41; row sums `[5, -3, 5, 5]`, yielding a `84 × 84` Hadamard matrix). -/
def w21A : List Bool := [true, true, true, false, false, true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, true]
def w21B : List Bool := [true, false, false, true, true, false, false, true, false, true, false, false, true, false, true, false, false, true, true, false, false]
def w21C : List Bool := [true, true, false, false, false, true, false, true, true, true, true, true, true, true, true, false, true, false, false, false, true]
def w21D : List Bool := [true, true, false, false, false, true, false, true, true, true, true, true, true, true, true, false, true, false, false, false, true]

theorem williamson_21 : IsWilliamson (circOfList 21 w21A) (circOfList 21 w21B)
    (circOfList 21 w21C) (circOfList 21 w21D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_84 : (williamsonHadamardFin (circOfList 21 w21A) (circOfList 21 w21B)
    (circOfList 21 w21C) (circOfList 21 w21D)).IsHadamard :=
  williamson_21.williamsonHadamardFin_isHadamard

/-- Order `n = 23` (exact PSD search; row sums `[-5, 3, 3, 7]`, yielding a `92 × 92` Hadamard matrix). -/
def w23A : List Bool := [true, true, false, false, false, false, false, true, false, true, false, true, true, false, true, false, true, false, false, false, false, false, true]
def w23B : List Bool := [true, true, false, true, false, true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, true, false, true]
def w23C : List Bool := [true, false, false, false, false, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false, false, false, false]
def w23D : List Bool := [true, true, true, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, true, true, false, true, true]

theorem williamson_23 : IsWilliamson (circOfList 23 w23A) (circOfList 23 w23B)
    (circOfList 23 w23C) (circOfList 23 w23D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_92 : (williamsonHadamardFin (circOfList 23 w23A) (circOfList 23 w23B)
    (circOfList 23 w23C) (circOfList 23 w23D)).IsHadamard :=
  williamson_23.williamsonHadamardFin_isHadamard

/-- Order `n = 25` (Turyn 1972, q = 7^2 = 49; row sums `[1, 1, -7, -7]`, yielding a `100 × 100` Hadamard matrix). -/
def w25A : List Bool := [true, false, true, false, true, true, false, true, true, false, false, false, true, true, false, false, false, true, true, false, true, true, false, true, false]
def w25B : List Bool := [true, true, false, true, false, false, true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false, true, false, true]
def w25C : List Bool := [true, false, true, true, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, true, true, true, false]
def w25D : List Bool := [true, false, true, true, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, true, true, true, false]

theorem williamson_25 : IsWilliamson (circOfList 25 w25A) (circOfList 25 w25B)
    (circOfList 25 w25C) (circOfList 25 w25D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_100 : (williamsonHadamardFin (circOfList 25 w25A) (circOfList 25 w25B)
    (circOfList 25 w25C) (circOfList 25 w25D)).IsHadamard :=
  williamson_25.williamsonHadamardFin_isHadamard

/-- Order `n = 27` (Turyn 1972, q = 53; row sums `[3, -1, 7, 7]`, yielding a `108 × 108` Hadamard matrix). -/
def w27A : List Bool := [true, false, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, true, false, true, false, false, true, true, true, true, false]
def w27B : List Bool := [true, true, false, false, false, false, true, true, false, true, false, true, true, false, false, true, true, false, true, false, true, true, false, false, false, false, true]
def w27C : List Bool := [true, true, false, true, false, false, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, false, false, true, false, true]
def w27D : List Bool := [true, true, false, true, false, false, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, false, false, true, false, true]

theorem williamson_27 : IsWilliamson (circOfList 27 w27A) (circOfList 27 w27B)
    (circOfList 27 w27C) (circOfList 27 w27D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_108 : (williamsonHadamardFin (circOfList 27 w27A) (circOfList 27 w27B)
    (circOfList 27 w27C) (circOfList 27 w27D)).IsHadamard :=
  williamson_27.williamsonHadamardFin_isHadamard

/-- Order `n = 29` (exact PSD search; row sums `[-3, 1, 5, 9]`, yielding a `116 × 116` Hadamard matrix). -/
def w29A : List Bool := [true, false, true, false, true, false, false, false, false, true, true, false, true, true, false, false, true, true, false, true, true, false, false, false, false, true, false, true, false]
def w29B : List Bool := [true, false, true, false, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false, false, true, false, false, false, true, true, false, true, false]
def w29C : List Bool := [true, false, false, true, false, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, false, true, false, false]
def w29D : List Bool := [true, true, true, false, true, true, false, true, true, true, true, false, false, false, true, true, false, false, false, true, true, true, true, false, true, true, false, true, true]

theorem williamson_29 : IsWilliamson (circOfList 29 w29A) (circOfList 29 w29B)
    (circOfList 29 w29C) (circOfList 29 w29D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_116 : (williamsonHadamardFin (circOfList 29 w29A) (circOfList 29 w29B)
    (circOfList 29 w29C) (circOfList 29 w29D)).IsHadamard :=
  williamson_29.williamsonHadamardFin_isHadamard

/-- Order `n = 31` (Turyn 1972, q = 61; row sums `[-5, 7, -5, -5]`, yielding a `124 × 124` Hadamard matrix). -/
def w31A : List Bool := [true, true, true, false, false, false, true, false, false, true, false, true, false, false, false, true, true, false, false, false, true, false, true, false, false, true, false, false, false, true, true]
def w31B : List Bool := [true, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, true, true, false, false]
def w31C : List Bool := [true, false, true, true, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, true, true, false]
def w31D : List Bool := [true, false, true, true, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, true, true, false]

theorem williamson_31 : IsWilliamson (circOfList 31 w31A) (circOfList 31 w31B)
    (circOfList 31 w31C) (circOfList 31 w31D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_124 : (williamsonHadamardFin (circOfList 31 w31A) (circOfList 31 w31B)
    (circOfList 31 w31C) (circOfList 31 w31D)).IsHadamard :=
  williamson_31.williamsonHadamardFin_isHadamard

/-- Order `n = 33` (exact PSD search; row sums `[-11, -3, 1, 1]`, yielding a `132 × 132` Hadamard matrix). -/
def w33A : List Bool := [true, false, false, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, true, false, false, false, false]
def w33B : List Bool := [true, false, true, false, true, true, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, true, true, false, true, false]
def w33C : List Bool := [true, false, false, false, true, true, true, false, false, true, false, false, true, true, true, false, true, true, false, true, true, true, false, false, true, false, false, true, true, true, false, false, false]
def w33D : List Bool := [true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, true, true, false, true, true, false, true]

theorem williamson_33 : IsWilliamson (circOfList 33 w33A) (circOfList 33 w33B)
    (circOfList 33 w33C) (circOfList 33 w33D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_132 : (williamsonHadamardFin (circOfList 33 w33A) (circOfList 33 w33B)
    (circOfList 33 w33C) (circOfList 33 w33D)).IsHadamard :=
  williamson_33.williamsonHadamardFin_isHadamard

/-- **Complete odd-order existence below `n = 35`**:
for every odd `n < 35` (`n ∈ {1, 3, 5, ..., 33}`), strict symmetric circulant Williamson matrices
of order `n` exist (verified by Lean's kernel with `decide`, zero `native_decide`). -/
theorem exists_williamson_all_odd_lt_35 :
    ∀ (n : ℕ) [NeZero n], Odd n → n < 35 →
      ∃ A B C D : Matrix (ZMod n) (ZMod n) ℤ, IsWilliamson A B C D := by
  intro n _ hodd hlt
  have hcases : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨
      n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨ n = 33 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, williamson_1⟩
  · exact ⟨_, _, _, _, williamson_3⟩
  · exact ⟨_, _, _, _, williamson_5⟩
  · exact ⟨_, _, _, _, williamson_7⟩
  · exact ⟨_, _, _, _, williamson_9⟩
  · exact ⟨_, _, _, _, williamson_11⟩
  · exact ⟨_, _, _, _, williamson_13⟩
  · exact ⟨_, _, _, _, williamson_15⟩
  · exact ⟨_, _, _, _, williamson_17⟩
  · exact ⟨_, _, _, _, williamson_19⟩
  · exact ⟨_, _, _, _, williamson_21⟩
  · exact ⟨_, _, _, _, williamson_23⟩
  · exact ⟨_, _, _, _, williamson_25⟩
  · exact ⟨_, _, _, _, williamson_27⟩
  · exact ⟨_, _, _, _, williamson_29⟩
  · exact ⟨_, _, _, _, williamson_31⟩
  · exact ⟨_, _, _, _, williamson_33⟩

/-- Corollary: a `Matrix.IsHadamard` matrix of order `4n` exists for every odd `n < 35`. -/
theorem exists_hadamard_four_mul_all_odd_lt_35 :
    ∀ n : ℕ, Odd n → n < 35 →
      ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ, H.IsHadamard := by
  intro n hodd hlt
  have : NeZero n := ⟨by rcases hodd with ⟨k, rfl⟩; omega⟩
  obtain ⟨A, B, C, D, hw⟩ := exists_williamson_all_odd_lt_35 n hodd hlt
  exact hw.exists_hadamard

/-! #### 4.2 Order `n = 35` (Goethals–Seidel) and `n = 37` (strict Williamson resumption) -/

/-- Order `n = 35` Goethals–Seidel quadruple (non-symmetric circulant, invariant under
`<11> ≤ (ZMod 35)ˣ`; row sums `[-9, -3, -7, -1]`). Although strict symmetric circulant
Williamson matrices do not exist at `n = 35` (Đoković 1993), dropping symmetry yields
a verified `140 × 140` Hadamard matrix via the Goethals–Seidel array. -/
def gs35A : List Bool := [true, true, true, true, true, false, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, false]
def gs35B : List Bool := [true, true, true, false, true, true, false, false, true, true, true, true, false, false, false, false, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, false, true, false, false]
def gs35C : List Bool := [true, false, true, false, true, true, false, false, true, true, true, false, false, false, true, false, false, false, true, false, true, false, true, true, false, false, false, false, false, true, false, false, true, false, false]
def gs35D : List Bool := [true, true, true, false, false, false, true, true, true, false, false, true, false, false, false, false, true, false, true, true, false, false, true, true, true, false, true, false, false, false, false, true, true, false, true]

theorem goethalsSeidel_35 :
    IsGoethalsSeidel (circOfList 35 gs35A) (circOfList 35 gs35B)
      (circOfList 35 gs35C) (circOfList 35 gs35D) :=
  isGoethalsSeidel_of_check (by decide)

/-- Verified `140 × 140` Hadamard matrix (`4 * 35 = 140`) from the `n = 35` Goethals–Seidel quadruple. -/
theorem hadamard_140 :
    (goethalsSeidelHadamardFin (circOfList 35 gs35A) (circOfList 35 gs35B)
      (circOfList 35 gs35C) (circOfList 35 gs35D)).IsHadamard :=
  goethalsSeidel_35.goethalsSeidelHadamardFin_isHadamard

/-- The `n = 35` Goethals–Seidel witness is genuinely non-symmetric (`A 1 0 = 1 ≠ -1 = A 0 1`),
confirming it lies outside the strict Williamson class. -/
theorem gs35A_not_isSymm : ¬ (circOfList 35 gs35A).IsSymm := by
  intro hsym
  have h01 := congrFun (congrFun hsym.eq 1) 0
  simp only [Matrix.transpose_apply, circOfList, Matrix.circulant_apply, vecOfList, boolSign] at h01
  revert h01
  decide

/-- Order `n = 37` (Turyn 1972, q = 73; row sums `[9, -7, -3, -3]`, yielding a `148 × 148` Hadamard matrix),
showing strict symmetric circulant Williamson existence resumes immediately past `n = 35`. -/
def w37A : List Bool := [true, false, true, true, false, false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, false, true, true, false, false, true, true, false]
def w37B : List Bool := [true, true, false, false, true, true, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, true, true, false, false, true]
def w37C : List Bool := [true, false, false, true, true, true, false, true, false, true, false, false, false, false, true, true, false, true, false, false, true, false, true, true, false, false, false, false, true, false, true, false, true, true, true, false, false]
def w37D : List Bool := [true, false, false, true, true, true, false, true, false, true, false, false, false, false, true, true, false, true, false, false, true, false, true, true, false, false, false, false, true, false, true, false, true, true, true, false, false]

theorem williamson_37 : IsWilliamson (circOfList 37 w37A) (circOfList 37 w37B)
    (circOfList 37 w37C) (circOfList 37 w37D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_148 : (williamsonHadamardFin (circOfList 37 w37A) (circOfList 37 w37B)
    (circOfList 37 w37C) (circOfList 37 w37D)).IsHadamard :=
  williamson_37.williamsonHadamardFin_isHadamard

/-! #### 4.3 Even order `n = 2` and sharpness contrast witnesses -/

/-- Order `n = 2` (even): exhibits both an even-order Williamson quadruple (giving `H_8`) AND
shows that Williamson's odd-order parity theorem (`parity_odd`) fails for even `n`. -/
def w2A : List Bool := [true, false]
def w2B : List Bool := [true, false]
def w2C : List Bool := [true, true]
def w2D : List Bool := [true, true]

theorem williamson_2 : IsWilliamson (circOfList 2 w2A) (circOfList 2 w2B)
    (circOfList 2 w2C) (circOfList 2 w2D) :=
  isWilliamson_of_check (by decide)

theorem hadamard_8 : (williamsonHadamardFin (circOfList 2 w2A) (circOfList 2 w2B)
    (circOfList 2 w2C) (circOfList 2 w2D)).IsHadamard :=
  williamson_2.williamsonHadamardFin_isHadamard

/-- Sharpness of `Odd n` in `IsWilliamson.parity_odd`: at `n = 2`, the entry product at
`k = 1 ≠ 0` equals `+(A 0 0 * B 0 0 * C 0 0 * D 0 0)`, not minus. -/
theorem parity_odd_sharp_at_two :
    let A := circOfList 2 w2A
    let B := circOfList 2 w2B
    let C := circOfList 2 w2C
    let D := circOfList 2 w2D
    IsWilliamson A B C D ∧
      A 0 1 * B 0 1 * C 0 1 * D 0 1 = A 0 0 * B 0 0 * C 0 0 * D 0 0 := by
  refine ⟨williamson_2, by decide⟩

/-- Sharpness of `n % 3 = 2` in `IsWilliamson.not_three_equal_of_mod_three`:
at `n = 3` (`3 % 3 = 0`), a strict Williamson quadruple with `B = C = D` exists. -/
theorem three_equal_sharp_at_three :
    let A := circOfList 3 w3A
    let B := circOfList 3 w3B
    let C := circOfList 3 w3C
    let D := circOfList 3 w3D
    IsWilliamson A B C D ∧ B = C ∧ C = D :=
  ⟨williamson_3, rfl, rfl⟩

/-- Sharpness of `n ≥ 3` and `Odd n` in `no_symm_circulant_pair_of_odd`:
at `n = 1` and `n = 2`, symmetric circulant `±1`-pairs satisfying `A^2 + C^2 = 2n I` exist. -/
theorem exists_symm_circulant_pair_one :
    ∃ A C : Matrix (ZMod 1) (ZMod 1) ℤ,
      IsSignMatrix A ∧ IsSignMatrix C ∧ A.IsSymm ∧ C.IsSymm ∧
      (∃ a, A = Matrix.circulant a) ∧ (∃ c, C = Matrix.circulant c) ∧
      A * A + C * C = (2 * (1 : ℕ) : ℤ) • (1 : Matrix (ZMod 1) (ZMod 1) ℤ) := by
  refine ⟨circOfList 1 [true], circOfList 1 [true],
    fun _ _ => boolSign_sign _, fun _ _ => boolSign_sign _,
    circOfList_isSymm (by decide), circOfList_isSymm (by decide),
    ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  decide

theorem exists_symm_circulant_pair_two :
    ∃ A C : Matrix (ZMod 2) (ZMod 2) ℤ,
      IsSignMatrix A ∧ IsSignMatrix C ∧ A.IsSymm ∧ C.IsSymm ∧
      (∃ a, A = Matrix.circulant a) ∧ (∃ c, C = Matrix.circulant c) ∧
      A * A + C * C = (2 * (2 : ℕ) : ℤ) • (1 : Matrix (ZMod 2) (ZMod 2) ℤ) := by
  refine ⟨circOfList 2 [true, false], circOfList 2 [true, true],
    fun _ _ => boolSign_sign _, fun _ _ => boolSign_sign _,
    circOfList_isSymm (by decide), circOfList_isSymm (by decide),
    ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Sharpness of symmetry in `IsWilliamson.parity_odd`:
at odd `n = 3`, dropping symmetry allows a Goethals–Seidel quadruple (`IsGoethalsSeidel`)
whose first-row product at `k = 2 ≠ 0` equals `+(A 0 0 * B 0 0 * C 0 0 * D 0 0)` instead of
its negative. -/
theorem parity_odd_sharp_nonsymm_at_three :
    let A := circOfList 3 [true, true, true]
    let B := circOfList 3 [true, true, false]
    let C := circOfList 3 [true, true, false]
    let D := circOfList 3 [true, true, false]
    IsGoethalsSeidel A B C D ∧
      A 0 2 * B 0 2 * C 0 2 * D 0 2 = A 0 0 * B 0 0 * C 0 0 * D 0 0 :=
  ⟨isGoethalsSeidel_of_check (by decide), by decide⟩

end UnsolvedScience.Math10022
