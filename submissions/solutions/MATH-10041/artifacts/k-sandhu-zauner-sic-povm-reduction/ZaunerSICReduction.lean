import Mathlib

/-!
# Structural Reductions, Welch 2-Design Equivalence, and Exact Low-Dimensional SIC-POVMs for Zauner's Conjecture (MATH-10041)

This file formalizes the core finite-dimensional Hilbert-space geometry and group-covariance
reductions for Zauner's Conjecture (`MATH-10041`, Gerhard Zauner 1999; Renes–Blume-Kohout–Scott–Caves
2004, `arXiv:quant-ph/0310075`, DOI `10.1063/1.1737053`):

1. **Gerzon's Upper Bound (`gerzon_bound`):**
   Any family of `m` equiangular unit vectors in `ℂ^d` with mutual squared overlap `c ∈ [0, 1)`
   (in particular, any SIC-POVM with `c = 1 / (d + 1)`) satisfies `m ≤ d^2`, proved via exact
   linear independence of rank-1 Hermitian projections `|v_i⟩⟨v_i|` in the `d^2`-dimensional
   real vector space `Herm_d(ℂ)`.

2. **First and Second Welch Bounds & Exact 2-Design Equivalence
   (`welch_first_bound`, `welch_second_bound`, `sic_max_overlap_lower_bound`,
   `sic_iff_welch_second_equality`):**
   - For any `m` unit vectors in `ℂ^d` (`d ≥ 1`),
     `m^2 / d ≤ ∑_{i,j} |⟨v_i | v_j⟩|^2` and `2 m^2 / (d (d + 1)) ≤ ∑_{i,j} |⟨v_i | v_j⟩|^4`,
     proved directly via positive semidefiniteness of `trace(Bᴴ * B)` against the symmetric
     subspace projector `Π_sym` on `ℂ^d ⊗ ℂ^d`.
   - For `m = d^2` (`d ≥ 2`), `max_{i ≠ j} |⟨v_i | v_j⟩|^2 ≥ 1 / (d + 1)`.
   - Exact characterization: `d^2` unit vectors form a SIC-POVM if and only if they saturate
     the second Welch bound: `∑_{i,j} |⟨v_i | v_j⟩|^4 = 2 d^3 / (d + 1)`.

3. **Weyl–Heisenberg Covariance Reduction (`wh_orbit_isSIC_iff_fiducial`):**
   Reduces the `O(d^4)` pairwise overlap system of a Weyl–Heisenberg covariant family
   `{X^a Z^b ψ | (a, b) ∈ Fin d × Fin d}` to the `d^2 - 1` fiducial overlap equations
   `|⟨ψ | X^a Z^b ψ⟩|^2 = 1 / (d + 1)` for `(a, b) ≠ (0, 0)`.

4. **Exact Low-Dimensional Witnesses (`sic_dim1`, `sic_dim2`, `sic_dim3`):**
   Constructs and formally verifies exact Weyl–Heisenberg fiducial SIC-POVMs in dimensions
   `d = 1`, `d = 2` (tetrahedral SIC-POVM), and `d = 3` (Hesse SIC-POVM).
-/

namespace ZaunerSIC

open Matrix Finset

/-! ### 1. Inner Products, Unit Vectors, and Rank-1 Hermitian Projections -/

/-- Standard Hermitian inner product `⟨u | v⟩ = ∑ k, star (u k) * v k` on `ℂ^α`. -/
def vecInner {α : Type*} [Fintype α] (u v : α → ℂ) : ℂ :=
  ∑ k : α, star (u k) * v k

/-- Predicate that `v : α → ℂ` is a unit vector (`∑ k, |v k|² = 1`). -/
def IsUnitVec {α : Type*} [Fintype α] (v : α → ℂ) : Prop :=
  ∑ k : α, Complex.normSq (v k) = 1

/-- Rank-1 Hermitian outer product `|v⟩⟨v|` as an `α × α` complex matrix. -/
def projMat {α : Type*} (v : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun a b => v a * star (v b)

/-- Equiangularity predicate: `m` unit vectors in `ℂ^d` with pairwise `|⟨v_i | v_j⟩|² = c`. -/
def IsEquiangular {d m : ℕ} (v : Fin m → Fin d → ℂ) (c : ℝ) : Prop :=
  (∀ i, IsUnitVec (v i)) ∧ ∀ i j, i ≠ j → Complex.normSq (vecInner (v i) (v j)) = c

/-- Exact SIC-POVM definition: `d^2` unit vectors in `ℂ^d` with `|⟨v_i | v_j⟩|² = 1 / (d + 1)`
for all `i ≠ j`. -/
def IsSIC {d : ℕ} (v : Fin (d ^ 2) → Fin d → ℂ) : Prop :=
  IsEquiangular v ((1 : ℝ) / ((d : ℝ) + 1))

lemma mul_star_self (z : ℂ) : z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.normSq_apply, Complex.mul_re, Complex.star_def, sq]
  · simp [Complex.mul_im, Complex.star_def]; ring

lemma vecInner_self_eq {α : Type*} [Fintype α] (v : α → ℂ) :
    vecInner v v = ((∑ k : α, Complex.normSq (v k) : ℝ) : ℂ) := by
  unfold vecInner
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm, mul_star_self]

lemma normSq_vecInner_self {α : Type*} [Fintype α] {v : α → ℂ} (hv : IsUnitVec v) :
    Complex.normSq (vecInner v v) = 1 := by
  have hre : vecInner v v = 1 := by
    rw [vecInner_self_eq, hv, Complex.ofReal_one]
  rw [hre, Complex.normSq_one]

lemma projMat_conjTranspose {α : Type*} (v : α → ℂ) :
    (projMat v)ᴴ = projMat v := by
  ext a b
  simp [projMat, Matrix.conjTranspose_apply, mul_comm]

lemma projMat_trace {α : Type*} [Fintype α] (v : α → ℂ) :
    (projMat v).trace = ((∑ k : α, Complex.normSq (v k) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, projMat, Matrix.of_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [mul_star_self]

lemma trace_projMat_mul {α : Type*} [Fintype α] (u v : α → ℂ) :
    (projMat u * projMat v).trace = ((Complex.normSq (vecInner u v) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projMat, Matrix.of_apply]
  have hfact :
      (∑ a : α, ∑ b : α, (u a * star (u b)) * (v b * star (v a))) =
      (∑ a : α, u a * star (v a)) * (∑ b : α, star (u b) * v b) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hfact]
  have hconj : ∑ a : α, u a * star (v a) = star (vecInner u v) := by
    unfold vecInner
    rw [star_sum]
    apply Finset.sum_congr rfl; intro a _
    simp [mul_comm]
  rw [hconj, show (∑ b : α, star (u b) * v b) = vecInner u v from rfl]
  rw [mul_comm, mul_star_self]

lemma trace_conjTranspose_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    (Aᴴ * A).trace = ((∑ a : α, ∑ b : α, Complex.normSq (A a b) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  push_cast
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [mul_comm, mul_star_self]

lemma trace_conjTranspose_mul_self_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    0 ≤ ((Aᴴ * A).trace).re := by
  rw [trace_conjTranspose_mul_self, Complex.ofReal_re]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _

lemma eq_zero_of_trace_conjTranspose_mul_self_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (h : ((Aᴴ * A).trace).re = 0) : A = 0 := by
  rw [trace_conjTranspose_mul_self, Complex.ofReal_re] at h
  have h1 : ∀ a ∈ (Finset.univ : Finset α), ∑ b : α, Complex.normSq (A a b) = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) |>.mp h
  ext a b
  have h2 := Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg (A a b)) |>.mp
    (h1 a (Finset.mem_univ a)) b (Finset.mem_univ b)
  exact Complex.normSq_eq_zero.mp h2

/-! ### 2. Real Vector Space of Hermitian Matrices and Gerzon's Upper Bound (`m ≤ d²`) -/

/-- The real vector space `Herm_d(ℂ)` of `d × d` Hermitian matrices (`Hᴴ = H`). -/
def hermitianSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := { H | Hᴴ = H }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᴴ = A + B
    rw [Matrix.conjTranspose_add, hA, hB]
  smul_mem' r A hA := by
    change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA]

private def strictUpperFin (d : ℕ) := { p : Fin d × Fin d // p.1 < p.2 }

private instance (d : ℕ) : Fintype (strictUpperFin d) :=
  inferInstanceAs (Fintype { p : Fin d × Fin d // p.1 < p.2 })

lemma card_strictUpperFin (d : ℕ) :
    2 * Fintype.card (strictUpperFin d) + d = d * d := by
  let S₁ := { p : Fin d × Fin d // p.1 < p.2 }
  let S₂ := { p : Fin d × Fin d // p.1 = p.2 }
  let S₃ := { p : Fin d × Fin d // p.2 < p.1 }
  have e₁₃ : S₁ ≃ S₃ :=
    { toFun := fun ⟨p, hp⟩ => ⟨(p.2, p.1), hp⟩
      invFun := fun ⟨p, hp⟩ => ⟨(p.2, p.1), hp⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have e₂ : Fin d ≃ S₂ :=
    { toFun := fun i => ⟨(i, i), rfl⟩
      invFun := fun ⟨p, _⟩ => p.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨a, b⟩, h⟩ => Subtype.ext (Prod.ext rfl h) }
  have eAll : Fin d × Fin d ≃ (S₁ ⊕ S₂) ⊕ S₃ :=
    { toFun := fun p =>
        if hlt : p.1 < p.2 then Sum.inl (Sum.inl ⟨p, hlt⟩)
        else if heq : p.1 = p.2 then Sum.inl (Sum.inr ⟨p, heq⟩)
        else Sum.inr ⟨p, lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)⟩
      invFun := fun x => match x with
        | .inl (.inl ⟨p, _⟩) => p
        | .inl (.inr ⟨p, _⟩) => p
        | .inr ⟨p, _⟩ => p
      left_inv := fun p => by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun x => by
        rcases x with (⟨p, hp⟩ | ⟨p, hp⟩) | ⟨p, hp⟩
        · simp [hp]
        · simp [hp, lt_irrefl]
        · have h1 : ¬ p.1 < p.2 := not_lt.mpr (le_of_lt hp)
          have h2 : p.1 ≠ p.2 := ne_of_gt hp
          simp [h1, h2] }
  have hc := Fintype.card_congr eAll
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hc
  have hc₁₃ : Fintype.card S₁ = Fintype.card S₃ := Fintype.card_congr e₁₃
  have hc₂ : Fintype.card S₂ = d := by rw [← Fintype.card_congr e₂, Fintype.card_fin]
  have hS₁ : Fintype.card (strictUpperFin d) = Fintype.card S₁ := rfl
  omega

/-- Explicit `ℝ`-linear isomorphism `Herm_d(ℂ) ≃ₗ[ℝ] ℝ^d × ℂ^{d(d-1)/2}`. -/
noncomputable def hermitianEquiv (d : ℕ) :
    hermitianSubmodule d ≃ₗ[ℝ] (Fin d → ℝ) × (strictUpperFin d → ℂ) where
  toFun H := (fun i => (H.1 i i).re, fun p => H.1 p.1.1 p.1.2)
  invFun f :=
    ⟨Matrix.of fun i j =>
      if h : i = j then (f.1 i : ℂ)
      else if hlt : i < j then f.2 ⟨(i, j), hlt⟩
      else star (f.2 ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩),
    by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp [Complex.star_def]
      · by_cases hlt : i < j
        · have hji : j ≠ i := Ne.symm hij
          have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
          simp [hij, hlt, hji, hnot]
        · have hji_lt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
          have hji_ne : j ≠ i := Ne.symm hij
          simp [hij, hlt, hji_ne, hji_lt]⟩
  map_add' A B := by ext i <;> simp
  map_smul' r A := by
    ext i
    · simp [Algebra.smul_def]
    · simp [Algebra.smul_def]
  left_inv H := by
    ext i j
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have hH : (H.1 i i) = star (H.1 i i) := by
        have := congrArg (fun M => M i i) H.2
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [dif_pos rfl]
      apply Complex.ext
      · simp
      · have him : (H.1 i i).im = -(H.1 i i).im := by
          have := congrArg Complex.im hH
          simpa [Complex.star_def] using this
        simp only [Complex.ofReal_im]; linarith
    · by_cases hlt : i < j
      · rw [dif_neg hij, dif_pos hlt]
      · have hji_lt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
        have hH : star (H.1 j i) = H.1 i j := by
          have := congrArg (fun M => M i j) H.2
          simpa [Matrix.conjTranspose_apply] using this
        rw [dif_neg hij, dif_neg hlt, hH]
  right_inv f := by
    ext i
    · simp
    · rcases i with ⟨⟨a, b⟩, hab⟩
      have hne : a ≠ b := ne_of_lt hab
      simp [hne, hab]

theorem finrank_hermitianSubmodule (d : ℕ) :
    Module.finrank ℝ (hermitianSubmodule d) = d ^ 2 := by
  rw [(hermitianEquiv d).finrank_eq, Module.finrank_prod, Module.finrank_pi,
      Module.finrank_pi_fintype, Complex.finrank_real_complex]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, mul_two]
  have hc := card_strictUpperFin d
  rw [sq]; omega

/-- **Gerzon's Upper Bound (`m ≤ d²`):**
Any `m` equiangular unit vectors in `ℂ^d` with pairwise squared overlap `c ∈ [0, 1)` satisfy
`m ≤ d^2`. In particular, a SIC-POVM in `ℂ^d` has the maximum possible number `d^2` of
equiangular lines. -/
theorem gerzon_bound {d m : ℕ} {v : Fin m → Fin d → ℂ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hequi : IsEquiangular v c) :
    m ≤ d ^ 2 := by
  let P : Fin m → hermitianSubmodule d := fun i => ⟨projMat (v i), projMat_conjTranspose (v i)⟩
  have hli : LinearIndependent ℝ P := by
    rw [Fintype.linearIndependent_iff]
    intro r hr i
    let A : Matrix (Fin d) (Fin d) ℂ := (∑ j : Fin m, r j • P j).1
    have hA0 : A = 0 := congrArg Subtype.val hr
    have hA_conj : Aᴴ = A := (∑ j : Fin m, r j • P j).2
    have hA_eq : A = ∑ j : Fin m, r j • projMat (v j) := by
      simp [A, P]
    have htr0 : ((Aᴴ * A).trace).re = 0 := by
      rw [hA0]; simp
    have hquad : ((Aᴴ * A).trace).re =
        (1 - c) * (∑ j : Fin m, r j ^ 2) + c * (∑ j : Fin m, r j) ^ 2 := by
      rw [hA_conj]
      have hexp : (A * A).trace =
          ∑ a : Fin m, ∑ b : Fin m, ((r a * r b : ℝ) : ℂ) * (projMat (v a) * projMat (v b)).trace := by
        rw [hA_eq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp [Algebra.smul_def]; ring
      rw [hexp, Complex.re_sum]
      have hre_term : ∀ a b : Fin m,
          (((r a * r b : ℝ) : ℂ) * (projMat (v a) * projMat (v b)).trace).re =
          r a * r b * (if a = b then 1 else c) := by
        intro a b
        rw [trace_projMat_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
        congr 1
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl, normSq_vecInner_self (hequi.1 a)]
        · rw [if_neg hab, hequi.2 a b hab]
      simp_rw [Complex.re_sum, hre_term]
      have hsplit : ∀ a : Fin m,
          (∑ b : Fin m, r a * r b * (if a = b then (1 : ℝ) else c)) =
          (1 - c) * r a ^ 2 + c * r a * (∑ b : Fin m, r b) := by
        intro a
        have h1 : ∀ b : Fin m, r a * r b * (if a = b then (1 : ℝ) else c) =
            c * r a * r b + (if b = a then (1 - c) * r a ^ 2 else 0) := by
          intro b
          by_cases hba : b = a
          · subst hba; simp; ring
          · have hab : a ≠ b := Ne.symm hba
            simp [hab, hba]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, if_pos trivial]
        ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [htr0] at hquad
    have hsq_nonneg : 0 ≤ ∑ j : Fin m, r j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsum_sq_nonneg : 0 ≤ c * (∑ j : Fin m, r j) ^ 2 := mul_nonneg hc0 (sq_nonneg _)
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have hzero : (1 - c) * (∑ j : Fin m, r j ^ 2) = 0 := by nlinarith
    have hsum_sq0 : ∑ j : Fin m, r j ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left h1c.ne'
    have hri_sq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (r j))).mp
      hsum_sq0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hri_sq0
  simpa [Fintype.card_fin, finrank_hermitianSubmodule] using hli.fintype_card_le_finrank

/-! ### 3. First and Second Welch Bounds & Exact 2-Design Characterization -/

/-- **First Welch Bound (`t = 1` Frame Potential):**
For any `m` unit vectors `v` in `ℂ^d` (`d ≥ 1`),
`(m : ℝ)^2 / d ≤ ∑ i j, |⟨v_i | v_j⟩|^2`, with equality iff `∑ i, |v_i⟩⟨v_i| = (m / d) I_d`. -/
theorem welch_first_bound {d m : ℕ} (hd : 0 < d) {v : Fin m → Fin d → ℂ}
    (hv : ∀ i, IsUnitVec (v i)) :
    ((m : ℝ) ^ 2) / (d : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, Complex.normSq (vecInner (v i) (v j)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let S : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin m, projMat (v i)
  let c : ℂ := ((m : ℝ) / (d : ℝ) : ℝ)
  let A : Matrix (Fin d) (Fin d) ℂ := S - c • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hA_conj : Aᴴ = A := by
    have hS : Sᴴ = S := by
      simp [S, Matrix.conjTranspose_sum, projMat_conjTranspose]
    simp only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hS, c, Complex.star_def, Complex.conj_ofReal]
  have hnn : 0 ≤ ((Aᴴ * A).trace).re := trace_conjTranspose_mul_self_nonneg A
  rw [hA_conj] at hnn
  have hS_tr : S.trace = (m : ℂ) := by
    simp only [S, Matrix.trace_sum]
    have h1 : ∀ i : Fin m, (projMat (v i)).trace = 1 := fun i => by
      rw [projMat_trace, hv i, Complex.ofReal_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hS2_tr : (S * S).trace =
      ((∑ i : Fin m, ∑ j : Fin m, Complex.normSq (vecInner (v i) (v j)) : ℝ) : ℂ) := by
    dsimp only [S]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.trace_sum, trace_projMat_mul]
    push_cast; rfl
  have hA2 : (A * A).trace =
      ((∑ i : Fin m, ∑ j : Fin m, Complex.normSq (vecInner (v i) (v j)) : ℝ) : ℂ) -
      (((m : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) := by
    have h1 : A * A = S * S - (2 * c) • S + (c * c) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      simp only [A, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      ext a b; simp; ring
    rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, hS2_tr, hS_tr]
    simp only [smul_eq_mul, c]
    push_cast
    field_simp [hd_pos.ne']
    ring
  rw [hA2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hnn
  linarith

/-- Symmetric subspace projector `Π_sym` on `(Fin d × Fin d)`. -/
noncomputable def symProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q =>
    ((if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0) +
     (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0)) / 2

lemma symProj_conjTranspose (d : ℕ) : (symProj d)ᴴ = symProj d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [symProj, Matrix.conjTranspose_apply, Matrix.of_apply, star_div₀, star_add,
    star_ofNat, apply_ite star, star_one, star_zero]
  have e1 : (c = a ∧ e = b) ↔ (a = c ∧ b = e) := by tauto
  have e2 : (c = b ∧ e = a) ↔ (a = e ∧ b = c) := by tauto
  simp only [e1, e2]

lemma symProj_trace (d : ℕ) :
    (symProj d).trace = ((d : ℂ) * ((d : ℂ) + 1)) / 2 := by
  simp only [Matrix.trace, Matrix.diag, symProj, Matrix.of_apply]
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  dsimp only
  have h1 : ∀ a b : Fin d,
      ((if True ∧ True then (1 : ℂ) else 0) + (if a = b ∧ b = a then 1 else 0)) =
      1 + (if b = a then 1 else 0) := by
    intro a b
    rw [if_pos ⟨trivial, trivial⟩]
    by_cases h : b = a
    · subst h; simp
    · have h' : ¬ (a = b ∧ b = a) := fun hc => h hc.2
      rw [if_neg h, if_neg h']
  simp_rw [h1]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
  ring

lemma symProj_mul_self (d : ℕ) : symProj d * symProj d = symProj d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.mul_apply, symProj, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  have hcol : ∀ x y : Fin d,
      ((if a = x ∧ b = y then (1 : ℂ) else 0) + (if a = y ∧ b = x then 1 else 0)) / 2 *
      (((if x = c ∧ y = e then (1 : ℂ) else 0) + (if x = e ∧ y = c then 1 else 0)) / 2) =
      (if x = c ∧ y = e then
        ((if a = c ∧ b = e then (1 : ℂ) else 0) + (if a = e ∧ b = c then 1 else 0)) / 4 else 0) +
      (if x = e ∧ y = c then
        ((if a = e ∧ b = c then (1 : ℂ) else 0) + (if a = c ∧ b = e then 1 else 0)) / 4 else 0) := by
    intro x y
    by_cases h1 : x = c ∧ y = e <;> by_cases h2 : x = e ∧ y = c
    · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨hxc, hyc⟩; subst hxc; simp; ring
    · rcases h1 with ⟨rfl, rfl⟩; simp [h2]; ring
    · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
    · simp [h1, h2]
  simp_rw [hcol, Finset.sum_add_distrib]
  have s1 : (∑ x : Fin d, ∑ y : Fin d, if x = c ∧ y = e then
      ((if a = c ∧ b = e then (1 : ℂ) else 0) + (if a = e ∧ b = c then 1 else 0)) / 4 else 0) =
      ((if a = c ∧ b = e then (1 : ℂ) else 0) + (if a = e ∧ b = c then 1 else 0)) / 4 := by
    have h1 : ∀ x : Fin d, (∑ y : Fin d, if x = c ∧ y = e then
        ((if a = c ∧ b = e then (1 : ℂ) else 0) + (if a = e ∧ b = c then 1 else 0)) / 4 else 0) =
        if x = c then ((if a = c ∧ b = e then (1 : ℂ) else 0) + (if a = e ∧ b = c then 1 else 0)) / 4 else 0 := by
      intro x; by_cases hx : x = c
      · subst hx; simp [Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hx]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
  have s2 : (∑ x : Fin d, ∑ y : Fin d, if x = e ∧ y = c then
      ((if a = e ∧ b = c then (1 : ℂ) else 0) + (if a = c ∧ b = e then 1 else 0)) / 4 else 0) =
      ((if a = e ∧ b = c then (1 : ℂ) else 0) + (if a = c ∧ b = e then 1 else 0)) / 4 := by
    have h1 : ∀ x : Fin d, (∑ y : Fin d, if x = e ∧ y = c then
        ((if a = e ∧ b = c then (1 : ℂ) else 0) + (if a = c ∧ b = e then 1 else 0)) / 4 else 0) =
        if x = e then ((if a = e ∧ b = c then (1 : ℂ) else 0) + (if a = c ∧ b = e then 1 else 0)) / 4 else 0 := by
      intro x; by_cases hx : x = e
      · subst hx; simp [Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hx]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
  rw [s1, s2]; ring

/-- Tensor square `u ⊗ u : Fin d × Fin d → ℂ`. -/
def tensVec {d : ℕ} (u : Fin d → ℂ) : Fin d × Fin d → ℂ :=
  fun p => u p.1 * u p.2

lemma isUnitVec_tensVec {d : ℕ} {u : Fin d → ℂ} (hu : IsUnitVec u) :
    IsUnitVec (tensVec u) := by
  unfold IsUnitVec at hu ⊢
  unfold tensVec
  rw [Fintype.sum_prod_type]
  simp_rw [Complex.normSq_mul, ← Finset.mul_sum, hu, mul_one]
  exact hu

lemma normSq_vecInner_tensVec {d : ℕ} (u v : Fin d → ℂ) :
    Complex.normSq (vecInner (tensVec u) (tensVec v)) =
    (Complex.normSq (vecInner u v)) ^ 2 := by
  have hinn : vecInner (tensVec u) (tensVec v) = (vecInner u v) ^ 2 := by
    unfold vecInner tensVec
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    simp only [star_mul']
    ring
  rw [hinn, sq, Complex.normSq_mul, ← sq]

lemma symProj_mul_projMat_tensVec {d : ℕ} (u : Fin d → ℂ) :
    symProj d * projMat (tensVec u) = projMat (tensVec u) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.mul_apply, symProj, projMat, Matrix.of_apply, tensVec]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x y : Fin d,
      (((if a = x ∧ b = y then (1 : ℂ) else 0) + (if a = y ∧ b = x then 1 else 0)) / 2) *
      ((u x * u y) * star (u c * u e)) =
      (if x = a ∧ y = b then (u a * u b * star (u c * u e)) / 2 else 0) +
      (if x = b ∧ y = a then (u a * u b * star (u c * u e)) / 2 else 0) := by
    intro x y
    by_cases hxy1 : x = a ∧ y = b <;> by_cases hxy2 : x = b ∧ y = a
    · rcases hxy1 with ⟨rfl, rfl⟩; rcases hxy2 with ⟨hba, _⟩; subst hba; simp
    · rcases hxy1 with ⟨rfl, rfl⟩
      have hne2 : ¬ (y = x ∧ x = y) := fun hc => hxy2 ⟨hc.2, hc.1⟩
      simp [hxy2, hne2]; ring
    · rcases hxy2 with ⟨rfl, rfl⟩
      have hne2 : ¬ (y = x ∧ x = y) := fun hc => hxy1 ⟨hc.2, hc.1⟩
      simp [hxy1, hne2]; ring
    · have ha1 : ¬ (a = x ∧ b = y) := fun hc => hxy1 ⟨hc.1.symm, hc.2.symm⟩
      have ha2 : ¬ (a = y ∧ b = x) := fun hc => hxy2 ⟨hc.2.symm, hc.1.symm⟩
      simp [hxy1, hxy2, ha1, ha2]
  simp_rw [h1, Finset.sum_add_distrib]
  have s1 : (∑ x : Fin d, ∑ y : Fin d,
      if x = a ∧ y = b then (u a * u b * star (u c * u e)) / 2 else 0) =
      (u a * u b * star (u c * u e)) / 2 := by
    have hx : ∀ x : Fin d, (∑ y : Fin d,
        if x = a ∧ y = b then (u a * u b * star (u c * u e)) / 2 else 0) =
        if x = a then (u a * u b * star (u c * u e)) / 2 else 0 := by
      intro x; by_cases hx : x = a
      · subst hx; simp [Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hx]
    simp_rw [hx, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
  have s2 : (∑ x : Fin d, ∑ y : Fin d,
      if x = b ∧ y = a then (u a * u b * star (u c * u e)) / 2 else 0) =
      (u a * u b * star (u c * u e)) / 2 := by
    have hx : ∀ x : Fin d, (∑ y : Fin d,
        if x = b ∧ y = a then (u a * u b * star (u c * u e)) / 2 else 0) =
        if x = b then (u a * u b * star (u c * u e)) / 2 else 0 := by
      intro x; by_cases hx : x = b
      · subst hx; simp [Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hx]
    simp_rw [hx, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
  rw [s1, s2]; ring

/-- **Second Welch Bound (`t = 2` Frame Potential):**
For any `m` unit vectors `v` in `ℂ^d` (`d ≥ 1`),
`2 m² / (d (d + 1)) ≤ ∑_{i, j} |⟨v_i | v_j⟩|⁴`. -/
theorem welch_second_bound {d m : ℕ} (hd : 0 < d) {v : Fin m → Fin d → ℂ}
    (hv : ∀ i, IsUnitVec (v i)) :
    2 * ((m : ℝ) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) ≤
      ∑ i : Fin m, ∑ j : Fin m, (Complex.normSq (vecInner (v i) (v j))) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let S₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ∑ i : Fin m, projMat (tensVec (v i))
  let c : ℂ := ((2 * (m : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ)
  let B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := S₂ - c • symProj d
  have hB_conj : Bᴴ = B := by
    have hS : S₂ᴴ = S₂ := by simp [S₂, Matrix.conjTranspose_sum, projMat_conjTranspose]
    simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, symProj_conjTranspose, hS,
      c, Complex.star_def, Complex.conj_ofReal]
  have hnn : 0 ≤ ((Bᴴ * B).trace).re := trace_conjTranspose_mul_self_nonneg B
  rw [hB_conj] at hnn
  have hSymS : symProj d * S₂ = S₂ := by
    simp only [S₂, Finset.mul_sum, symProj_mul_projMat_tensVec]
  have hSSym : S₂ * symProj d = S₂ := by
    have h1 := congrArg Matrix.conjTranspose hSymS
    have hS_conj : S₂ᴴ = S₂ := by simp [S₂, Matrix.conjTranspose_sum, projMat_conjTranspose]
    simpa [Matrix.conjTranspose_mul, symProj_conjTranspose, hS_conj] using h1
  have hS_tr : S₂.trace = (m : ℂ) := by
    simp only [S₂, Matrix.trace_sum]
    have h1 : ∀ i : Fin m, (projMat (tensVec (v i))).trace = 1 := fun i => by
      rw [projMat_trace, isUnitVec_tensVec (hv i), Complex.ofReal_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hS2_tr : (S₂ * S₂).trace =
      ((∑ i : Fin m, ∑ j : Fin m, (Complex.normSq (vecInner (v i) (v j))) ^ 2 : ℝ) : ℂ) := by
    dsimp only [S₂]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.trace_sum, trace_projMat_mul, normSq_vecInner_tensVec]
    push_cast; rfl
  have hB2 : (B * B).trace =
      ((∑ i : Fin m, ∑ j : Fin m, (Complex.normSq (vecInner (v i) (v j))) ^ 2 : ℝ) : ℂ) -
      ((2 * (m : ℝ) ^ 2 / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) := by
    have h1 : B * B = S₂ * S₂ - (2 * c) • S₂ + (c * c) • symProj d := by
      simp only [B, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hSymS, hSSym, symProj_mul_self]
      ext a b; simp; ring
    rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      hS2_tr, hS_tr, symProj_trace]
    simp only [smul_eq_mul, c]
    push_cast
    field_simp [hd_pos.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]
    ring
  rw [hB2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hnn
  linarith

/-- **Maximal Overlap Lower Bound (`d ≥ 2`):**
Any `d^2` unit vectors in `ℂ^d` (`d ≥ 2`) must have at least one off-diagonal pair `(i, j)`
with `|⟨v_i | v_j⟩|^2 ≥ 1 / (d + 1)`. -/
theorem sic_max_overlap_lower_bound {d : ℕ} (hd : 2 ≤ d)
    {v : Fin (d ^ 2) → Fin d → ℂ} (hv : ∀ i, IsUnitVec (v i)) :
    ∃ i j : Fin (d ^ 2), i ≠ j ∧ (1 : ℝ) / ((d : ℝ) + 1) ≤ Complex.normSq (vecInner (v i) (v j)) := by
  by_contra hlt
  push Not at hlt
  have hw := welch_second_bound (by omega : 0 < d) hv
  have hdiag : ∀ i : Fin (d ^ 2), (Complex.normSq (vecInner (v i) (v i))) ^ 2 = 1 := fun i => by
    rw [normSq_vecInner_self (hv i), one_pow]
  have hoff : ∀ i j : Fin (d ^ 2), i ≠ j →
      (Complex.normSq (vecInner (v i) (v j))) ^ 2 < ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
    intro i j hij
    have h1 := hlt i j hij
    have h0 := Complex.normSq_nonneg (vecInner (v i) (v j))
    exact sq_lt_sq' (by linarith) h1
  have hsum_strict :
      (∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2), (Complex.normSq (vecInner (v i) (v j))) ^ 2) <
      ∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2),
        if i = j then (1 : ℝ) else ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
    apply Finset.sum_lt_sum
    · intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, hdiag i]
      · rw [if_neg hij]; exact le_of_lt (hoff i j hij)
    · have h01 : (⟨0, by nlinarith⟩ : Fin (d ^ 2)) ≠ ⟨1, by nlinarith⟩ := by
        simp [Fin.ext_iff]
      refine ⟨⟨0, by nlinarith⟩, Finset.mem_univ _, ?_⟩
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hij : (⟨0, by nlinarith⟩ : Fin (d ^ 2)) = j
        · rw [← hij, if_pos rfl, hdiag _]
        · rw [if_neg hij]; exact le_of_lt (hoff _ j hij)
      · refine ⟨⟨1, by nlinarith⟩, Finset.mem_univ _, ?_⟩
        rw [if_neg h01]; exact hoff _ _ h01
  have hval :
      (∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2),
        if i = j then (1 : ℝ) else ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2) =
      2 * ((d ^ 2 : ℕ) : ℝ) ^ 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
    have hrow : ∀ i : Fin (d ^ 2),
        (∑ j : Fin (d ^ 2), if i = j then (1 : ℝ) else ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2) =
        (1 - ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2) + (d ^ 2 : ℝ) * ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
      intro i
      have h1 : ∀ j : Fin (d ^ 2),
          (if i = j then (1 : ℝ) else ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2) =
          ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2 +
          (if j = i then 1 - ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2 else 0) := by
        intro j; by_cases hji : j = i
        · subst hji; simp
        · simp [Ne.symm hji, hji]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
      push_cast; ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    field_simp [hd_pos.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]
    ring
  linarith

/-- **Exact 2-Design Equivalence (`IsSIC ↔ Welch Second Bound Equality`):**
For any `d ≥ 1` and `d^2` unit vectors `v` in `ℂ^d`, `v` is a SIC-POVM if and only if
`∑_{i, j} |⟨v_i | v_j⟩|⁴ = 2 d³ / (d + 1)`. -/
theorem sic_iff_welch_second_equality {d : ℕ} (hd : 0 < d)
    {v : Fin (d ^ 2) → Fin d → ℂ} (hv : ∀ i, IsUnitVec (v i)) :
    IsSIC v ↔
      ∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2), (Complex.normSq (vecInner (v i) (v j))) ^ 2 =
        2 * (d : ℝ) ^ 3 / ((d : ℝ) + 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · intro hsic
    have hterm : ∀ i j : Fin (d ^ 2), (Complex.normSq (vecInner (v i) (v j))) ^ 2 =
        if i = j then (1 : ℝ) else ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
      intro i j; by_cases hij : i = j
      · subst hij; simp [normSq_vecInner_self (hv i)]
      · simp [hij, hsic.2 i j hij]
    simp_rw [hterm]
    have hrow : ∀ i : Fin (d ^ 2),
        (∑ j : Fin (d ^ 2), if i = j then (1 : ℝ) else ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2) =
        (1 - ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2) + (d ^ 2 : ℝ) * ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
      intro i
      have h1 : ∀ j : Fin (d ^ 2),
          (if i = j then (1 : ℝ) else ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2) =
          ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2 +
          (if j = i then 1 - ((1 : ℝ) / ((d : ℝ) + 1)) ^ 2 else 0) := by
        intro j; by_cases hji : j = i
        · subst hji; simp
        · simp [Ne.symm hji, hji]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
      push_cast; ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [hd_pos.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]
    ring
  · intro heq
    let S₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ∑ i : Fin (d ^ 2), projMat (tensVec (v i))
    let c₂ : ℂ := ((2 * ((d ^ 2 : ℕ) : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ)
    let B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := S₂ - c₂ • symProj d
    have hB_conj : Bᴴ = B := by
      have hS : S₂ᴴ = S₂ := by simp [S₂, Matrix.conjTranspose_sum, projMat_conjTranspose]
      simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, symProj_conjTranspose, hS,
        c₂, Complex.star_def, Complex.conj_ofReal]
    have hSymS : symProj d * S₂ = S₂ := by
      simp only [S₂, Finset.mul_sum, symProj_mul_projMat_tensVec]
    have hSSym : S₂ * symProj d = S₂ := by
      have h1 := congrArg Matrix.conjTranspose hSymS
      have hS_conj : S₂ᴴ = S₂ := by simp [S₂, Matrix.conjTranspose_sum, projMat_conjTranspose]
      simpa [Matrix.conjTranspose_mul, symProj_conjTranspose, hS_conj] using h1
    have hS_tr : S₂.trace = ((d ^ 2 : ℕ) : ℂ) := by
      simp only [S₂, Matrix.trace_sum]
      have h1 : ∀ i : Fin (d ^ 2), (projMat (tensVec (v i))).trace = 1 := fun i => by
        rw [projMat_trace, isUnitVec_tensVec (hv i), Complex.ofReal_one]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hS2_tr : (S₂ * S₂).trace = ((2 * (d : ℝ) ^ 3 / ((d : ℝ) + 1) : ℝ) : ℂ) := by
      dsimp only [S₂]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum, trace_projMat_mul, normSq_vecInner_tensVec]
      have hceq : ((∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2),
          (Complex.normSq (vecInner (v i) (v j))) ^ 2 : ℝ) : ℂ) =
          ((2 * (d : ℝ) ^ 3 / ((d : ℝ) + 1) : ℝ) : ℂ) := congrArg ((↑) : ℝ → ℂ) heq
      push_cast at hceq ⊢
      exact hceq
    have hB_tr0 : ((Bᴴ * B).trace).re = 0 := by
      rw [hB_conj]
      have h1 : B * B = S₂ * S₂ - (2 * c₂) • S₂ + (c₂ * c₂) • symProj d := by
        simp only [B, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hSymS, hSSym, symProj_mul_self]
        ext a b; simp; ring
      rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        hS2_tr, hS_tr, symProj_trace]
      simp only [smul_eq_mul, c₂]
      push_cast
      have hcplx : ((2 * (d : ℂ) ^ 3 / ((d : ℂ) + 1)) -
          2 * (2 * (d : ℂ) ^ 2 / ((d : ℂ) * ((d : ℂ) + 1))) * (d : ℂ) ^ 2 +
          (2 * (d : ℂ) ^ 2 / ((d : ℂ) * ((d : ℂ) + 1))) *
            (2 * (d : ℂ) ^ 2 / ((d : ℂ) * ((d : ℂ) + 1))) *
            ((d : ℂ) * ((d : ℂ) + 1) / 2)) = 0 := by
        have : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by positivity)
        have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        field_simp [hd0, this]; ring
      rw [show (2 * (d : ℂ) ^ 3 / ((d : ℂ) + 1) -
          2 * (2 * (d : ℂ) ^ 2 / ((d : ℂ) * ((d : ℂ) + 1))) * (d : ℂ) ^ 2 +
          2 * (d : ℂ) ^ 2 / ((d : ℂ) * ((d : ℂ) + 1)) *
            (2 * (d : ℂ) ^ 2 / ((d : ℂ) * ((d : ℂ) + 1))) *
            ((d : ℂ) * ((d : ℂ) + 1) / 2)) = 0 from hcplx]
      simp
    have hB0 : B = 0 := eq_zero_of_trace_conjTranspose_mul_self_eq_zero hB_tr0
    have hS₂_eq : S₂ = c₂ • symProj d := sub_eq_zero.mp hB0
    -- Take partial trace over the second tensor factor to obtain `∑ i, projMat (v i) = d • 1`.
    let S₁ : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin (d ^ 2), projMat (v i)
    have hS₁_eq : S₁ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext a c
      have hpart := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ =>
          ∑ b : Fin d, M (a, b) (c, b)) hS₂_eq
      have hL : (∑ b : Fin d, S₂ (a, b) (c, b)) = S₁ a c := by
        simp only [S₂, S₁, Matrix.sum_apply, projMat, Matrix.of_apply, tensVec]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        have hsum_b : (∑ b : Fin d, (v i a * v i b) * star (v i c * v i b)) =
            (v i a * star (v i c)) * (∑ b : Fin d, ((Complex.normSq (v i b) : ℝ) : ℂ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          have hnb : v i b * star (v i b) = ((Complex.normSq (v i b) : ℝ) : ℂ) := mul_star_self _
          calc (v i a * v i b) * star (v i c * v i b)
              = (v i a * star (v i c)) * (v i b * star (v i b)) := by simp only [star_mul']; ring
            _ = (v i a * star (v i c)) * ((Complex.normSq (v i b) : ℝ) : ℂ) := by rw [hnb]
        rw [hsum_b, ← Complex.ofReal_sum, hv i, Complex.ofReal_one, mul_one]
      have hR : (∑ b : Fin d, (c₂ • symProj d) (a, b) (c, b)) =
          ((d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) a c := by
        simp only [Matrix.smul_apply, symProj, Matrix.of_apply, smul_eq_mul]
        rw [← Finset.mul_sum]
        have hsum_sym : (∑ b : Fin d,
            ((if a = c ∧ True then (1 : ℂ) else 0) + (if a = b ∧ b = c then 1 else 0)) / 2) =
            if a = c then ((d : ℂ) + 1) / 2 else 0 := by
          rw [← Finset.sum_div]
          by_cases hac : a = c
          · subst hac
            have hterm : ∀ b : Fin d,
                (if a = a ∧ True then (1 : ℂ) else 0) + (if a = b ∧ b = a then 1 else 0) =
                1 + (if b = a then 1 else 0) := by
              intro b; rw [if_pos ⟨rfl, trivial⟩]
              by_cases hb : b = a
              · subst hb; simp
              · rw [if_neg hb, if_neg (fun h => hb h.2)]
            rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              Finset.sum_ite_eq', if_pos (Finset.mem_univ a), if_pos rfl]
          · have hterm : ∀ b : Fin d,
                (if a = c ∧ True then (1 : ℂ) else 0) + (if a = b ∧ b = c then 1 else 0) = 0 := by
              intro b
              have h1 : ¬ (a = c ∧ True) := fun h => hac h.1
              have h2 : ¬ (a = b ∧ b = c) := fun h => hac (h.1.trans h.2)
              rw [if_neg h1, if_neg h2, add_zero]
            simp_rw [hterm]
            rw [Finset.sum_const_zero, zero_div, if_neg hac]
        rw [hsum_sym]
        by_cases hac : a = c
        · subst hac
          simp only [Matrix.one_apply_eq, mul_one, c₂]
          push_cast
          have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
          have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by positivity)
          field_simp [hd0, hd1]
        · rw [if_neg hac, mul_zero, Matrix.one_apply_ne hac, mul_zero]
      rw [← hL, ← hR]; exact hpart
    have hsum1 : ∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2), Complex.normSq (vecInner (v i) (v j)) =
        (d : ℝ) ^ 3 := by
      have htr : ((S₁ * S₁).trace).re = (d : ℝ) ^ 3 := by
        rw [hS₁_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        push_cast; simp [pow_succ]
      have htr2 : (S₁ * S₁).trace =
          ((∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2), Complex.normSq (vecInner (v i) (v j)) : ℝ) : ℂ) := by
        dsimp only [S₁]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum, trace_projMat_mul]
        push_cast; rfl
      rw [htr2, Complex.ofReal_re] at htr
      exact htr
    -- Compute `∑_{i,j} (|⟨v_i | v_j⟩|^2 - 1/(d+1))^2 = 0` on off-diagonal terms.
    let q : ℝ := (1 : ℝ) / ((d : ℝ) + 1)
    have hvar : ∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2),
        (if i = j then (0 : ℝ) else (Complex.normSq (vecInner (v i) (v j)) - q) ^ 2) = 0 := by
      have hexp : ∀ i j : Fin (d ^ 2),
          (if i = j then (0 : ℝ) else (Complex.normSq (vecInner (v i) (v j)) - q) ^ 2) =
          (Complex.normSq (vecInner (v i) (v j))) ^ 2 -
          2 * q * Complex.normSq (vecInner (v i) (v j)) + q ^ 2 -
          (if i = j then (1 - q) ^ 2 else 0) := by
        intro i j
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl, normSq_vecInner_self (hv i)]; ring
        · rw [if_neg hij, if_neg hij]; ring
      simp_rw [hexp]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [heq, hsum1]
      have hqsum : ∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2), q ^ 2 = ((d : ℝ) ^ 4) * q ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have hdiag_sum : ∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2), (if i = j then (1 - q) ^ 2 else 0) =
          (d : ℝ) ^ 2 * (1 - q) ^ 2 := by
        have hr : ∀ i : Fin (d ^ 2),
            (∑ j : Fin (d ^ 2), if i = j then (1 - q) ^ 2 else 0) = (1 - q) ^ 2 := by
          intro i
          have : ∀ j : Fin (d ^ 2), (if i = j then (1 - q) ^ 2 else 0) =
              if j = i then (1 - q) ^ 2 else 0 := fun j => by
            by_cases h : j = i
            · subst h; simp
            · rw [if_neg (Ne.symm h), if_neg h]
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
        simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hqsum, hdiag_sum]
      dsimp only [q]
      field_simp [hd_pos.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]
      ring
    refine ⟨hv, ?_⟩
    intro i j hij
    have hnn_term : ∀ a b : Fin (d ^ 2),
        0 ≤ if a = b then (0 : ℝ) else (Complex.normSq (vecInner (v a) (v b)) - q) ^ 2 := by
      intro a b; split_ifs <;> positivity
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => hnn_term a b)).mp hvar i (Finset.mem_univ i)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn_term i b)).mp
      hrow0 j (Finset.mem_univ j)
    rw [if_neg hij] at hij0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij0)

/-! ### 4. Weyl–Heisenberg Covariance Reduction -/

/-- Root-of-unity phase `exp(2πi · m / d)` for Weyl–Heisenberg operators in dimension `d ≥ 1`. -/
noncomputable def whPhase (d : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ))

lemma normSq_whPhase (d : ℕ) (m : ℤ) : Complex.normSq (whPhase d m) = 1 := by
  unfold whPhase
  rw [show (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) / (d : ℂ) =
      ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, mul_one, zero_add]
  nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * (m : ℝ) / (d : ℝ))]

lemma whPhase_add (d : ℕ) (m n : ℤ) :
    whPhase d (m + n) = whPhase d m * whPhase d n := by
  unfold whPhase
  push_cast
  rw [show 2 * Real.pi * Complex.I * ((m : ℂ) + (n : ℂ)) / (d : ℂ) =
      2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ) +
      2 * Real.pi * Complex.I * (n : ℂ) / (d : ℂ) by ring, Complex.exp_add]

lemma whPhase_star (d : ℕ) (m : ℤ) :
    star (whPhase d m) = whPhase d (-m) := by
  unfold whPhase
  rw [show (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) / (d : ℂ) =
      ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (2 : ℂ) * Real.pi * Complex.I * ((-m : ℤ) : ℂ) / (d : ℂ) =
      ((-(2 * Real.pi * (m : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

lemma whPhase_period {d : ℕ} (hd : 0 < d) (m : ℤ) :
    whPhase d (m + (d : ℤ)) = whPhase d m := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [whPhase_add]
  have h1 : whPhase d (d : ℤ) = 1 := by
    unfold whPhase
    push_cast
    rw [mul_div_cancel_right₀ _ hd0]
    exact Complex.exp_two_pi_mul_I
  rw [h1, mul_one]

lemma whPhase_zmod {d : ℕ} (hd : 0 < d) {m n : ℤ} (hmod : m % (d : ℤ) = n % (d : ℤ)) :
    whPhase d m = whPhase d n := by
  have helper : ∀ k : ℤ, whPhase d k = whPhase d (k % (d : ℤ)) := by
    intro k
    have hdiv : k = (k % (d : ℤ)) + (d : ℤ) * (k / (d : ℤ)) := by
      have h := EuclideanDomain.div_add_mod k (d : ℤ)
      linarith
    have hexp : ∀ q : ℤ, whPhase d (k % (d : ℤ) + (d : ℤ) * q) = whPhase d (k % (d : ℤ)) := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ q ih =>
        rw [show k % (d : ℤ) + (d : ℤ) * (↑q + 1) = (k % (d : ℤ) + (d : ℤ) * ↑q) + (d : ℤ) by ring,
            whPhase_period hd, ih]
      | pred q ih =>
        have hstep : whPhase d ((k % (d : ℤ) + (d : ℤ) * (-(q : ℤ) - 1)) + (d : ℤ)) =
            whPhase d (k % (d : ℤ) + (d : ℤ) * (-(q : ℤ) - 1)) := whPhase_period hd _
        rw [show (k % (d : ℤ) + (d : ℤ) * (-(q : ℤ) - 1)) + (d : ℤ) =
            k % (d : ℤ) + (d : ℤ) * -(q : ℤ) by ring] at hstep
        rw [← hstep, ih]
    conv_lhs => rw [hdiv, hexp]
  rw [helper m, helper n, hmod]

/-- Weyl–Heisenberg displacement vector `X^a Z^b ψ` in `ℂ^d` for `d ≥ 1`. -/
noncomputable def whVec {d : ℕ} (ψ : Fin d → ℂ) (p : Fin d × Fin d) : Fin d → ℂ :=
  fun k => whPhase d (p.2.val * k.val) * ψ (k + p.1)

lemma isUnitVec_whVec {d : ℕ} [NeZero d] (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) (p : Fin d × Fin d) :
    IsUnitVec (whVec ψ p) := by
  unfold IsUnitVec whVec
  simp_rw [Complex.normSq_mul, normSq_whPhase, one_mul]
  let e : Equiv.Perm (Fin d) :=
    { toFun := fun k => k + p.1
      invFun := fun k => k - p.1
      left_inv := fun k => add_sub_cancel_right k p.1
      right_inv := fun k => sub_add_cancel k p.1 }
  have hsum : ∑ k : Fin d, Complex.normSq (ψ (k + p.1)) = ∑ k : Fin d, Complex.normSq (ψ k) :=
    Fintype.sum_equiv e _ (fun k => Complex.normSq (ψ k)) (fun _ => rfl)
  rw [hsum, hψ]

lemma fin_sub_val_mod {d : ℕ} [NeZero d] (a b : Fin d) :
    ((a - b).val : ℤ) % (d : ℤ) = ((a.val : ℤ) - (b.val : ℤ)) % (d : ℤ) := by
  have hsum : a - b + b = a := sub_add_cancel a b
  have hval : ((a - b).val + b.val) % d = a.val := by
    have := congrArg Fin.val hsum
    rw [Fin.val_add] at this
    exact this
  have hdiv : (a - b).val + b.val = d * (((a - b).val + b.val) / d) + a.val := by
    rw [← hval, Nat.div_add_mod]
  have hdvd : (d : ℤ) ∣ (((a - b).val : ℤ) - ((a.val : ℤ) - (b.val : ℤ))) := by
    refine ⟨(((a - b).val + b.val) / d : ℕ), ?_⟩
    have hdivZ : ((a - b).val : ℤ) + (b.val : ℤ) =
        (d : ℤ) * ((((a - b).val + b.val) / d : ℕ) : ℤ) + (a.val : ℤ) := by
      exact_mod_cast hdiv
    linarith
  exact (Int.modEq_iff_dvd.mpr hdvd).symm

lemma overlapSq_whVec {d : ℕ} [NeZero d] (ψ : Fin d → ℂ) (p q : Fin d × Fin d) :
    Complex.normSq (vecInner (whVec ψ p) (whVec ψ q)) =
    Complex.normSq (vecInner ψ (whVec ψ (q.1 - p.1, q.2 - p.2))) := by
  have hd : 0 < d := NeZero.pos d
  have hshift : vecInner (whVec ψ p) (whVec ψ q) =
      whPhase d (((q.2.val : ℤ) - (p.2.val : ℤ)) * (-((p.1 : Fin d).val : ℤ))) *
      vecInner ψ (whVec ψ (q.1 - p.1, q.2 - p.2)) := by
    unfold vecInner whVec
    rw [Finset.mul_sum]
    symm
    let e : Equiv.Perm (Fin d) :=
      { toFun := fun k => k - p.1
        invFun := fun k => k + p.1
        left_inv := fun k => sub_add_cancel k p.1
        right_inv := fun k => add_sub_cancel_right k p.1 }
    refine Fintype.sum_equiv e _ _ ?_
    intro k
    have hk : e k = k - p.1 := rfl
    rw [hk, sub_add_cancel, star_mul', whPhase_star]
    have hadd1 : k - p.1 + q.1 = k + (q.1 - p.1) := by abel
    rw [hadd1]
    have hmod_neg : (((k - p.1).val : ℤ)) % (d : ℤ) =
        ((k.val : ℤ) - (p.1.val : ℤ)) % (d : ℤ) := fin_sub_val_mod k p.1
    have hmod_q : (((q.2 - p.2).val : ℤ)) % (d : ℤ) =
        ((q.2.val : ℤ) - (p.2.val : ℤ)) % (d : ℤ) := fin_sub_val_mod q.2 p.2
    have hphase_eq :
        whPhase d (((q.2.val : ℤ) - p.2.val) * (-p.1.val : ℤ)) * whPhase d ((q.2 - p.2).val * k.val) =
        whPhase d (-(p.2.val * (k - p.1).val)) * whPhase d (q.2.val * (k - p.1).val) := by
      rw [← whPhase_add, ← whPhase_add]
      apply whPhase_zmod hd
      push_cast
      have hL : (((q.2.val : ℤ) - p.2.val) * (-p.1.val : ℤ) +
          ((q.2 - p.2).val : ℤ) * (k.val : ℤ)) % (d : ℤ) =
          (((q.2.val : ℤ) - p.2.val) * ((k.val : ℤ) - p.1.val)) % (d : ℤ) := by
        rw [Int.add_emod, Int.mul_emod ((q.2 - p.2).val : ℤ), hmod_q, ← Int.mul_emod]
        rw [← Int.add_emod]
        congr 1; ring
      have hR : (-(p.2.val * ((k - p.1).val : ℤ)) +
          q.2.val * ((k - p.1).val : ℤ)) % (d : ℤ) =
          (((q.2.val : ℤ) - p.2.val) * ((k.val : ℤ) - p.1.val)) % (d : ℤ) := by
        rw [show -(↑p.2.val * ((k - p.1).val : ℤ)) + ↑q.2.val * ((k - p.1).val : ℤ) =
            ((q.2.val : ℤ) - p.2.val) * ((k - p.1).val : ℤ) by ring]
        rw [Int.mul_emod _ ((k - p.1).val : ℤ), hmod_neg, ← Int.mul_emod]
      rw [hL, hR]
    calc whPhase d (((q.2.val : ℤ) - p.2.val) * -p.1.val) *
          (star (ψ k) * (whPhase d ((q.2 - p.2).val * k.val) * ψ (k + (q.1 - p.1))))
        = (whPhase d (((q.2.val : ℤ) - p.2.val) * -p.1.val) * whPhase d ((q.2 - p.2).val * k.val)) *
          (star (ψ k) * ψ (k + (q.1 - p.1))) := by ring
      _ = (whPhase d (-(p.2.val * (k - p.1).val)) * whPhase d (q.2.val * (k - p.1).val)) *
          (star (ψ k) * ψ (k + (q.1 - p.1))) := by rw [hphase_eq]
      _ = whPhase d (-(p.2.val * (k - p.1).val)) * star (ψ k) *
          (whPhase d (q.2.val * (k - p.1).val) * ψ (k + (q.1 - p.1))) := by ring
  rw [hshift, Complex.normSq_mul, normSq_whPhase, one_mul]

/-- Canonical enumeration `Fin (d ^ 2) ≃ Fin d × Fin d` for the Weyl–Heisenberg orbit. -/
def whIndexEquiv (d : ℕ) : Fin (d ^ 2) ≃ Fin d × Fin d :=
  (Fin.castOrderIso (sq d)).toEquiv.trans finProdFinEquiv.symm

/-- Weyl–Heisenberg covariant family `{X^a Z^b ψ | (a, b) ∈ Fin d × Fin d}` indexed by
`Fin (d ^ 2)`. -/
noncomputable def whOrbit {d : ℕ} (ψ : Fin d → ℂ) : Fin (d ^ 2) → Fin d → ℂ :=
  fun i => whVec ψ (whIndexEquiv d i)

/-- **Weyl–Heisenberg Covariance Reduction:**
The `d^2` vectors `whOrbit ψ` form a SIC-POVM in `ℂ^d` (`d ≥ 1`) if and only if `ψ` is a unit
vector satisfying the `d^2 - 1` fiducial equations `|⟨ψ | X^a Z^b ψ⟩|^2 = 1 / (d + 1)` for all
`(a, b) ≠ (0, 0)`. -/
theorem wh_orbit_isSIC_iff_fiducial {d : ℕ} [NeZero d] (ψ : Fin d → ℂ) :
    IsSIC (whOrbit ψ) ↔
      IsUnitVec ψ ∧
      ∀ p : Fin d × Fin d, p ≠ (0, 0) →
        Complex.normSq (vecInner ψ (whVec ψ p)) = (1 : ℝ) / ((d : ℝ) + 1) := by
  constructor
  · intro ⟨hunit, hequi⟩
    have hzero : whVec ψ (0, 0) = ψ := by
      ext k
      simp [whVec, whPhase]
    refine ⟨?_, ?_⟩
    · have h0 := hunit ((whIndexEquiv d).symm (0, 0))
      rw [whOrbit, Equiv.apply_symm_apply, hzero] at h0
      exact h0
    · intro p hp
      let i := (whIndexEquiv d).symm (0, 0)
      let j := (whIndexEquiv d).symm p
      have hij : i ≠ j := fun h => hp ((whIndexEquiv d).symm.injective h).symm
      have hov := hequi i j hij
      dsimp only [i, j] at hov
      rw [whOrbit, whOrbit, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hzero] at hov
      exact hov
  · rintro ⟨hψ, hfid⟩
    refine ⟨fun i => isUnitVec_whVec ψ hψ (whIndexEquiv d i), ?_⟩
    intro i j hij
    let p := whIndexEquiv d i
    let q := whIndexEquiv d j
    have hpq : (q.1 - p.1, q.2 - p.2) ≠ (0, 0) := by
      intro h0
      have h1 : q.1 = p.1 := sub_eq_zero.mp (congrArg Prod.fst h0)
      have h2 : q.2 = p.2 := sub_eq_zero.mp (congrArg Prod.snd h0)
      exact hij ((whIndexEquiv d).injective (Prod.ext h1 h2).symm)
    simpa [whOrbit] using (overlapSq_whVec ψ p q).trans (hfid _ hpq)

/-! ### 5. Exact Kernel-Verified SIC-POVMs in Dimensions `d = 1, 2, 3` -/

/-- **Exact Dimension-1 SIC-POVM (`d = 1`).** -/
theorem sic_dim1 : ∃ ψ : Fin 1 → ℂ, IsSIC (whOrbit ψ) := by
  refine ⟨fun _ => 1, (wh_orbit_isSIC_iff_fiducial _).mpr ⟨?_, ?_⟩⟩
  · simp [IsUnitVec]
  · intro p hp
    exact absurd (Subsingleton.elim p (0, 0)) hp

/-- **Exact Dimension-2 Tetrahedral SIC-POVM (`d = 2`).** -/
noncomputable def fiducial2 : Fin 2 → ℂ :=
  ![((Real.sqrt ((1 + 1 / Real.sqrt 3) / 2) : ℝ) : ℂ),
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) *
      ((Real.sqrt ((1 - 1 / Real.sqrt 3) / 2) : ℝ) : ℂ)]

lemma whPhase_two_one : whPhase 2 1 = -1 := by
  unfold whPhase
  push_cast
  rw [show (2 : ℂ) * Real.pi * Complex.I * 1 / 2 = Real.pi * Complex.I by ring]
  exact Complex.exp_pi_mul_I

theorem sic_dim2 : IsSIC (whOrbit fiducial2) := by
  rw [wh_orbit_isSIC_iff_fiducial]
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1s3 : (1 : ℝ) / Real.sqrt 3 < 1 := by
    rw [div_lt_one hs3]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcp_nonneg : 0 ≤ (1 + 1 / Real.sqrt 3) / 2 := by positivity
  have hcm_nonneg : 0 ≤ (1 - 1 / Real.sqrt 3) / 2 := by linarith
  let cp : ℝ := Real.sqrt ((1 + 1 / Real.sqrt 3) / 2)
  let cm : ℝ := Real.sqrt ((1 - 1 / Real.sqrt 3) / 2)
  have hcp_sq : cp ^ 2 = (1 + 1 / Real.sqrt 3) / 2 := Real.sq_sqrt hcp_nonneg
  have hcm_sq : cm ^ 2 = (1 - 1 / Real.sqrt 3) / 2 := Real.sq_sqrt hcm_nonneg
  have hcp_cm_sq : cp ^ 2 * cm ^ 2 = (1 : ℝ) / 6 := by
    rw [hcp_sq, hcm_sq]
    field_simp [hs3.ne']
    nlinarith [hs3_sq]
  constructor
  · unfold IsUnitVec fiducial2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    change Complex.normSq (cp : ℂ) +
      Complex.normSq (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) = 1
    simp only [Complex.normSq_mul, Complex.normSq_ofReal]
    have hnorm_1I : Complex.normSq (1 + Complex.I) = 2 := by
      simp [Complex.normSq_apply]; norm_num
    rw [hnorm_1I, ← sq cp, ← sq cm, hcp_sq, hcm_sq]
    field_simp [hs2.ne']
    rw [hs2_sq]; ring
  · intro ⟨a, b⟩ hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · -- `(a, b) = (0, 1)`
      change Complex.normSq (vecInner fiducial2 (whVec fiducial2 (0, 1))) = 1 / ((2 : ℝ) + 1)
      unfold vecInner whVec fiducial2
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        mul_zero, mul_one, one_mul, zero_add, add_zero, whPhase_two_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h0 : whPhase 2 0 = 1 := by simp [whPhase]
      rw [h0, one_mul]
      change Complex.normSq (star (cp : ℂ) * (cp : ℂ) +
        star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) *
          (-1 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)))) = 1 / ((2 : ℝ) + 1)
      have hconj : star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) =
          ((cm ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, mul_star_self]
        simp only [Complex.normSq_mul, Complex.normSq_ofReal]
        have hnorm_1I : Complex.normSq (1 + Complex.I) = 2 := by
          simp [Complex.normSq_apply]; norm_num
        rw [hnorm_1I]
        congr 1
        field_simp [hs2.ne']; rw [hs2_sq]
      have hterm1 : star (cp : ℂ) * (cp : ℂ) = ((cp ^ 2 : ℝ) : ℂ) := by
        simp [Complex.star_def, sq]
      rw [show star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) *
            (-1 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ))) =
          -(star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ))) by ring]
      rw [hterm1, hconj, ← Complex.ofReal_neg, ← Complex.ofReal_add,
        Complex.normSq_ofReal, ← sq, hcp_sq, hcm_sq]
      field_simp [hs3.ne']; rw [hs3_sq]; ring
    · -- `(a, b) = (1, 0)`
      change Complex.normSq (vecInner fiducial2 (whVec fiducial2 (1, 0))) = 1 / ((2 : ℝ) + 1)
      unfold vecInner whVec fiducial2
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        zero_mul, mul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h0 : whPhase 2 0 = 1 := by simp [whPhase]
      rw [h0, one_mul, one_mul]
      have hsum11 : (1 : Fin 2) + 1 = 0 := rfl
      rw [hsum11]
      change Complex.normSq (star (cp : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) +
        star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) * (cp : ℂ)) = 1 / ((2 : ℝ) + 1)
      have hval : star (cp : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) +
          star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) * (cp : ℂ) =
          (((2 / Real.sqrt 2 * cp * cm : ℝ) : ℂ)) := by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
        push_cast; ring
      rw [hval, Complex.normSq_ofReal, ← sq]
      calc (2 / Real.sqrt 2 * cp * cm) ^ 2
          = (4 / (Real.sqrt 2 ^ 2)) * (cp ^ 2 * cm ^ 2) := by ring
        _ = (4 / 2) * (1 / 6) := by rw [hs2_sq, hcp_cm_sq]
        _ = 1 / ((2 : ℝ) + 1) := by norm_num
    · -- `(a, b) = (1, 1)`
      change Complex.normSq (vecInner fiducial2 (whVec fiducial2 (1, 1))) = 1 / ((2 : ℝ) + 1)
      unfold vecInner whVec fiducial2
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        mul_zero, one_mul, add_zero, whPhase_two_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h0 : whPhase 2 0 = 1 := by simp [whPhase]
      rw [h0, one_mul]
      have hsum11 : (1 : Fin 2) + 1 = 0 := rfl
      rw [hsum11]
      change Complex.normSq (star (cp : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) +
        star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) * (-1 * (cp : ℂ))) =
        1 / ((2 : ℝ) + 1)
      have hval : star (cp : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) +
          star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * (cm : ℂ)) * (-1 * (cp : ℂ)) =
          (((2 / Real.sqrt 2 * cp * cm : ℝ) : ℂ)) * Complex.I := by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
        push_cast; ring
      rw [hval, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one, ← sq]
      calc (2 / Real.sqrt 2 * cp * cm) ^ 2
          = (4 / (Real.sqrt 2 ^ 2)) * (cp ^ 2 * cm ^ 2) := by ring
        _ = (4 / 2) * (1 / 6) := by rw [hs2_sq, hcp_cm_sq]
        _ = 1 / ((2 : ℝ) + 1) := by norm_num

/-- **Exact Dimension-3 Hesse SIC-POVM (`d = 3`).** -/
noncomputable def fiducial3 : Fin 3 → ℂ :=
  ![0, ((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]

lemma whPhase_three_one : whPhase 3 1 = ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  unfold whPhase
  push_cast
  rw [show (2 : ℂ) * Real.pi * Complex.I * 1 / 3 =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]; push_cast; rfl

lemma whPhase_three_two : whPhase 3 2 = ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h1 : whPhase 3 2 = whPhase 3 1 * whPhase 3 1 := by
    rw [← whPhase_add]; norm_num
  rw [h1, whPhase_three_one]
  apply Complex.ext
  · simp [Complex.mul_re]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  · simp [Complex.mul_im]; ring

theorem sic_dim3 : IsSIC (whOrbit fiducial3) := by
  rw [wh_orbit_isSIC_iff_fiducial]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_sq_c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hs2_sq
  have hs2_ne_c : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs2_ne
  have h0 : whPhase 3 0 = 1 := by simp [whPhase]
  have h4 : whPhase 3 4 = whPhase 3 1 := by
    rw [show (4 : ℤ) = 1 + (3 : ℕ) by norm_num]
    exact whPhase_period (by omega) 1
  have h_sum_roots : whPhase 3 1 + whPhase 3 2 = -1 := by
    rw [whPhase_three_one, whPhase_three_two]; push_cast; ring
  have h_norm1 : Complex.normSq (whPhase 3 1) = 1 := normSq_whPhase 3 1
  have h_norm2 : Complex.normSq (whPhase 3 2) = 1 := normSq_whPhase 3 2
  constructor
  · unfold IsUnitVec fiducial3
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Complex.normSq_zero, Complex.normSq_neg,
      Complex.normSq_ofReal, zero_add]
    field_simp [hs2_ne]; rw [hs2_sq]; ring
  · intro ⟨a, b⟩ hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · -- `(0, 1)`
      change Complex.normSq (vecInner fiducial3 (whVec fiducial3 (0, 1))) = 1 / ((3 : ℝ) + 1)
      unfold vecInner whVec fiducial3
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, star_zero, zero_mul, zero_add, h0, one_mul, whPhase_three_one,
        whPhase_three_two]
      have hval : star ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
              ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          star (-((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
              (-((1 / Real.sqrt 2 : ℝ) : ℂ))) =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        simp only [star_neg, Complex.star_def, Complex.conj_ofReal]
        push_cast
        field_simp [hs2_ne_c]; rw [hs2_sq_c]; ring
      rw [hval, Complex.normSq_ofReal]; norm_num
    · -- `(0, 2)`
      change Complex.normSq (vecInner fiducial3 (whVec fiducial3 (0, 2))) = 1 / ((3 : ℝ) + 1)
      unfold vecInner whVec fiducial3
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, mul_zero, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, star_zero, zero_mul, zero_add]
      rw [show ((2 : ℤ) * 1) = 2 by norm_num, show ((2 : ℤ) * 2) = 4 by norm_num, h4,
        whPhase_three_one, whPhase_three_two]
      have hval : star ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
              ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          star (-((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
              (-((1 / Real.sqrt 2 : ℝ) : ℂ))) =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        simp only [star_neg, Complex.star_def, Complex.conj_ofReal]
        push_cast
        field_simp [hs2_ne_c]; rw [hs2_sq_c]; ring
      rw [hval, Complex.normSq_ofReal]; norm_num
    · -- `(1, 0)`
      change Complex.normSq (vecInner fiducial3 (whVec fiducial3 (1, 0))) = 1 / ((3 : ℝ) + 1)
      unfold vecInner whVec fiducial3
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, zero_mul, h0, one_mul,
        show (0 : Fin 3) + 1 = 1 by rfl, show (1 : Fin 3) + 1 = 2 by rfl,
        show (2 : Fin 3) + 1 = 0 by rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, star_zero, zero_mul, mul_zero, zero_add, add_zero]
      have hval : star ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-((1 / Real.sqrt 2 : ℝ) : ℂ)) =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        simp only [Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp [hs2_ne_c]; rw [hs2_sq_c]
      rw [hval, Complex.normSq_ofReal]; norm_num
    · -- `(1, 1)`
      change Complex.normSq (vecInner fiducial3 (whVec fiducial3 (1, 1))) = 1 / ((3 : ℝ) + 1)
      unfold vecInner whVec fiducial3
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, mul_zero, one_mul,
        show (0 : Fin 3) + 1 = 1 by rfl, show (1 : Fin 3) + 1 = 2 by rfl,
        show (2 : Fin 3) + 1 = 0 by rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, star_zero, zero_mul, zero_add, add_zero]
      have hval : star ((1 / Real.sqrt 2 : ℝ) : ℂ) * (whPhase 3 1 * -((1 / Real.sqrt 2 : ℝ) : ℂ)) =
          whPhase 3 1 * ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        simp only [Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp [hs2_ne_c]; rw [hs2_sq_c]; ring
      rw [hval, Complex.normSq_mul, h_norm1, one_mul, Complex.normSq_ofReal]; norm_num
    · -- `(1, 2)`
      change Complex.normSq (vecInner fiducial3 (whVec fiducial3 (1, 2))) = 1 / ((3 : ℝ) + 1)
      unfold vecInner whVec fiducial3
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, mul_zero,
        show (0 : Fin 3) + 1 = 1 by rfl, show (1 : Fin 3) + 1 = 2 by rfl,
        show (2 : Fin 3) + 1 = 0 by rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, star_zero, zero_mul, zero_add, add_zero]
      rw [show ((2 : ℤ) * 1) = 2 by norm_num]
      have hval : star ((1 / Real.sqrt 2 : ℝ) : ℂ) * (whPhase 3 2 * -((1 / Real.sqrt 2 : ℝ) : ℂ)) =
          whPhase 3 2 * ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        simp only [Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp [hs2_ne_c]; rw [hs2_sq_c]; ring
      rw [hval, Complex.normSq_mul, h_norm2, one_mul, Complex.normSq_ofReal]; norm_num
    · -- `(2, 0)`
      change Complex.normSq (vecInner fiducial3 (whVec fiducial3 (2, 0))) = 1 / ((3 : ℝ) + 1)
      unfold vecInner whVec fiducial3
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, zero_mul, h0, one_mul,
        show (0 : Fin 3) + 2 = 2 by rfl, show (1 : Fin 3) + 2 = 0 by rfl,
        show (2 : Fin 3) + 2 = 1 by rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, star_zero, zero_mul, mul_zero, zero_add, add_zero]
      have hval : star (-((1 / Real.sqrt 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        simp only [star_neg, Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp [hs2_ne_c]; rw [hs2_sq_c]
      rw [hval, Complex.normSq_ofReal]; norm_num
    · -- `(2, 1)`
      change Complex.normSq (vecInner fiducial3 (whVec fiducial3 (2, 1))) = 1 / ((3 : ℝ) + 1)
      unfold vecInner whVec fiducial3
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, mul_zero, one_mul,
        show (0 : Fin 3) + 2 = 2 by rfl, show (1 : Fin 3) + 2 = 0 by rfl,
        show (2 : Fin 3) + 2 = 1 by rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, star_zero, zero_mul, zero_add, add_zero]
      have hval : star (-((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            (whPhase 3 2 * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
          whPhase 3 2 * ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        simp only [star_neg, Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp [hs2_ne_c]; rw [hs2_sq_c]; ring
      rw [hval, Complex.normSq_mul, h_norm2, one_mul, Complex.normSq_ofReal]; norm_num
    · -- `(2, 2)`
      change Complex.normSq (vecInner fiducial3 (whVec fiducial3 (2, 2))) = 1 / ((3 : ℝ) + 1)
      unfold vecInner whVec fiducial3
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, mul_zero,
        show (0 : Fin 3) + 2 = 2 by rfl, show (1 : Fin 3) + 2 = 0 by rfl,
        show (2 : Fin 3) + 2 = 1 by rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, star_zero, zero_mul, zero_add, add_zero]
      rw [show ((2 : ℤ) * 2) = 4 by norm_num, h4]
      have hval : star (-((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            (whPhase 3 1 * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
          whPhase 3 1 * ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        simp only [star_neg, Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp [hs2_ne_c]; rw [hs2_sq_c]; ring
      rw [hval, Complex.normSq_mul, h_norm1, one_mul, Complex.normSq_ofReal]; norm_num

end ZaunerSIC
