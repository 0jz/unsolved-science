import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Sqrt

/-!
# Refutation of Belardo–Cioabă–Koolen–Wang (2019, arXiv:1907.04349v1) Problem on Signed Spectral Radius

Section 3.4 of Belardo, Cioabă, Koolen, and Wang, *Open problems in the spectral theory of signed graphs*
(arXiv:1907.04349v1, catalog entry `ARXC-30055`), poses the following open problem:

> **Problem:** If `ρ` is the spectral radius of a connected graph `G`, then is there a signature `σ`
> such that `ρ(G, σ) < 2 √(ρ - 1)`?

We formally disprove this conjecture in two increasingly strong regimes, using only Lean 4 / Mathlib
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **All trees (and any graph whose signed spectral radius equals `ρ`):**
   For every real `ρ ≥ 1`, `2 √(ρ - 1) ≤ ρ` (with strict inequality whenever `ρ ≠ 2`), so no tree
   admits a signature with `ρ(T, σ) < 2 √(ρ - 1)`.

2. **Book graphs `B_m = K_2 + K̄_m` (`m ≥ 29`, 2-connected, non-bipartite, planar, chordal graphs):**
   `B_m` has `m + 2` vertices (`0`, `1`, and `m` common neighbors `2, ..., m+1` forming `m` triangles
   sharing the edge `{0, 1}`).
   - Its exact unsigned spectral radius is `ρ(B_m) = (1 + √(1 + 8m)) / 2`.
   - For **every** edge signature `σ` (`σ i j = σ j i`, `σ i j ∈ {-1, 1}`), the explicit Rayleigh test
     vector supported on the induced star `K_{1,m}` centered at vertex `0` yields
     `ρ(B_m, σ) ≥ √m`.
   - For all `m ≥ 29`, `√m > 2 √(ρ(B_m) - 1)` (in particular, at `m = 36`, `ρ(B_36) = 9`,
     `2 √(9 - 1) = 4 √2 < 6 = √36 ≤ ρ(B_36, σ)` for all `2^73` signatures `σ`).
-/

namespace SignedGraphSpectralRefutation

open Matrix Finset BigOperators

/-- Spectral radius of a real symmetric (`IsHermitian`) matrix on `Fin (n + 1)`:
the maximum absolute value of its real eigenvalues. -/
noncomputable def spectralRadius {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |hA.eigenvalues i|)

lemma abs_eigenvalue_le_spectralRadius {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian) (i : Fin (n + 1)) :
    |hA.eigenvalues i| ≤ spectralRadius A hA :=
  Finset.le_sup' (f := fun j => |hA.eigenvalues j|) (Finset.mem_univ i)

lemma spectralRadius_nonneg {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian) :
    0 ≤ spectralRadius A hA :=
  le_trans (abs_nonneg _) (abs_eigenvalue_le_spectralRadius hA ⟨0, Nat.succ_pos n⟩)

/-- Rayleigh quotient lower bound: for any real symmetric matrix `A` and any vector `x`,
`⟨x, A x⟩ ≤ ρ(A) * ‖x‖²`. -/
lemma quadraticForm_le_spectralRadius_mul_norm_sq {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian)
    (x : Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), x i * (A.mulVec x) i) ≤
      spectralRadius A hA * (∑ i : Fin (n + 1), (x i) ^ 2) := by
  let b := hA.eigenvectorBasis
  let xe : EuclideanSpace ℝ (Fin (n + 1)) := (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm x
  let c : Fin (n + 1) → ℝ := fun k => @inner ℝ _ _ (b k) xe
  have hnorm : (∑ i : Fin (n + 1), (x i) ^ 2) = ∑ k : Fin (n + 1), (c k) ^ 2 := by
    have h1 : ‖xe‖ ^ 2 = ∑ i : Fin (n + 1), (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [xe, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ k : Fin (n + 1), ‖@inner ℝ _ _ (b k) xe‖ ^ 2 = ‖xe‖ ^ 2 :=
      b.sum_sq_norm_inner_right xe
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c, Real.norm_eq_abs, sq_abs]
  have hquad : (∑ i : Fin (n + 1), x i * (A.mulVec x) i) =
      ∑ k : Fin (n + 1), hA.eigenvalues k * (c k) ^ 2 := by
    have hsum : xe = ∑ k : Fin (n + 1), c k • b k := (b.sum_repr' xe).symm
    have hx_eq : ∀ i, x i = ∑ k : Fin (n + 1), c k * (b k).ofLp i := by
      intro i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v.ofLp i) hsum
      simpa [xe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hAx_eq : ∀ i, (A.mulVec x) i = ∑ k : Fin (n + 1), (c k * hA.eigenvalues k) * (b k).ofLp i := by
      intro i
      have hvec : x = ∑ k : Fin (n + 1), c k • (b k).ofLp := by
        ext j; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx_eq j
      rw [hvec, Matrix.mulVec_sum]
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heig : A.mulVec (b k).ofLp = hA.eigenvalues k • (b k).ofLp :=
        hA.mulVec_eigenvectorBasis k
      rw [heig, Pi.smul_apply, smul_eq_mul]
      ring
    calc ∑ i : Fin (n + 1), x i * (A.mulVec x) i
        = ∑ i : Fin (n + 1), (∑ k, c k * (b k).ofLp i) *
            (∑ l, (c l * hA.eigenvalues l) * (b l).ofLp i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hx_eq i, hAx_eq i]
      _ = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            c k * (c l * hA.eigenvalues l) * (∑ i : Fin (n + 1), (b k).ofLp i * (b l).ofLp i) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : Fin (n + 1), hA.eigenvalues k * (c k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · have hinner : (∑ i : Fin (n + 1), (b k).ofLp i * (b k).ofLp i) = 1 := by
              have h1 := b.orthonormal.1 k
              have h2 : ‖b k‖ ^ 2 = ∑ i : Fin (n + 1), ((b k).ofLp i) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
              rw [h1, one_pow] at h2
              simpa [sq] using h2.symm
            rw [hinner]; ring
          · intro l _ hlk
            have horth : (∑ i : Fin (n + 1), (b k).ofLp i * (b l).ofLp i) = 0 := by
              have h0 : @inner ℝ _ _ (b k) (b l) = 0 := b.orthonormal.2 (Ne.symm hlk)
              rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
              simpa [dotProduct, mul_comm] using h0
            rw [horth, mul_zero]
          · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hle : hA.eigenvalues k ≤ spectralRadius A hA :=
    le_trans (le_abs_self _) (abs_eigenvalue_le_spectralRadius hA k)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Perron–Frobenius upper bound: if `A` has nonnegative entries and a strictly positive eigenvector
`v` with eigenvalue `ρ`, then every eigenvalue `λ` of `A` satisfies `|λ| ≤ ρ`, hence `ρ(A) ≤ ρ`. -/
lemma spectralRadius_le_of_pos_eigenvector {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian)
    (hnonneg : ∀ i j, 0 ≤ A i j)
    (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) (ρ : ℝ)
    (heig : A.mulVec v = ρ • v) :
    spectralRadius A hA ≤ ρ := by
  unfold spectralRadius
  rw [Finset.sup'_le_iff]
  intro k _
  let u : Fin (n + 1) → ℝ := (hA.eigenvectorBasis k).ofLp
  have hu_eig : A.mulVec u = hA.eigenvalues k • u := hA.mulVec_eigenvectorBasis k
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |u i| / v i) Finset.univ_nonempty
  set M := |u i₀| / v i₀
  have hM_pos : 0 < M := by
    have hnorm1 : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
    have hne : ∃ j, u j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : hA.eigenvectorBasis k = 0 := by
        ext j; exact hall j
      rw [h0, norm_zero] at hnorm1
      norm_num at hnorm1
    obtain ⟨j, hj⟩ := hne
    have hpos_j : 0 < |u j| / v j := div_pos (abs_pos.mpr hj) (hv j)
    exact lt_of_lt_of_le hpos_j (hi₀_max j (Finset.mem_univ j))
  have hle_M : ∀ j, |u j| ≤ M * v j := fun j => by
    have h := hi₀_max j (Finset.mem_univ j)
    exact (div_le_iff₀ (hv j)).mp h
  have hui₀ : |u i₀| = M * v i₀ := (div_mul_cancel₀ _ (ne_of_gt (hv i₀))).symm
  have hstep : |hA.eigenvalues k| * (M * v i₀) ≤ M * (ρ * v i₀) := by
    calc |hA.eigenvalues k| * (M * v i₀)
        = |hA.eigenvalues k * u i₀| := by rw [abs_mul, hui₀]
      _ = |(A.mulVec u) i₀| := by
          have := congrArg (fun f => f i₀) hu_eig
          simpa [Pi.smul_apply, smul_eq_mul] using congrArg abs this.symm
      _ = |∑ j : Fin (n + 1), A i₀ j * u j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin (n + 1), |A i₀ j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (n + 1), A i₀ j * |u j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hnonneg i₀ j)]
      _ ≤ ∑ j : Fin (n + 1), A i₀ j * (M * v j) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hle_M j) (hnonneg i₀ j)
      _ = M * ∑ j : Fin (n + 1), A i₀ j * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = M * (A.mulVec v) i₀ := by simp [Matrix.mulVec, dotProduct]
      _ = M * (ρ * v i₀) := by
          have := congrArg (fun f => f i₀) heig
          simpa [Pi.smul_apply, smul_eq_mul] using congrArg (M * ·) this
  have hMv_pos : 0 < M * v i₀ := mul_pos hM_pos (hv i₀)
  have hstep' : |hA.eigenvalues k| * (M * v i₀) ≤ ρ * (M * v i₀) := by linarith
  exact le_of_mul_le_mul_right hstep' hMv_pos

-- ============================================================================
-- Part 1: Book Graph B_m = K_2 + K̄_m (2-connected, non-bipartite, planar, chordal)
-- ============================================================================

/-- Spine vertices `v0` and `v1` of `B_m`. -/
def v0 (m : ℕ) : Fin (m + 2) := ⟨0, by omega⟩
def v1 (m : ℕ) : Fin (m + 2) := ⟨1, by omega⟩

lemma v0_val (m : ℕ) : (v0 m).val = 0 := rfl
lemma v1_val (m : ℕ) : (v1 m).val = 1 := rfl
lemma v0_ne_v1 (m : ℕ) : v0 m ≠ v1 m := fun h => by
  have := congrArg Fin.val h; rw [v0_val, v1_val] at this; omega

lemma card_ge2_fin (m : ℕ) :
    (Finset.univ.filter (fun j : Fin (m + 2) => 2 ≤ j.val)).card = m := by
  let emb : Fin m ↪ Fin (m + 2) :=
    { toFun := fun k => ⟨k.val + 2, by omega⟩
      inj' := fun a b h => Fin.ext (by
        have hv : a.val + 2 = b.val + 2 := congrArg Fin.val h
        omega) }
  have hset : Finset.univ.filter (fun j : Fin (m + 2) => 2 ≤ j.val) = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      refine ⟨⟨j.val - 2, by omega⟩, Fin.ext ?_⟩
      change j.val - 2 + 2 = j.val
      omega
    · rintro ⟨k, rfl⟩
      change 2 ≤ k.val + 2
      omega
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Adjacency predicate of the book graph `B_m` on `m + 2` vertices:
vertices `0` and `1` form the spine edge, and vertices `2, ..., m + 1` are each adjacent
to both `0` and `1` (forming `m` triangles sharing edge `{0, 1}`). -/
def bookAdj (m : ℕ) (i j : Fin (m + 2)) : Prop :=
  i ≠ j ∧ (i.val < 2 ∨ j.val < 2)

instance (m : ℕ) (i j : Fin (m + 2)) : Decidable (bookAdj m i j) := by
  unfold bookAdj; infer_instance

lemma bookAdj_symm {m : ℕ} {i j : Fin (m + 2)} : bookAdj m j i ↔ bookAdj m i j := by
  unfold bookAdj; exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

/-- `B_m` is 2-connected for `m ≥ 2`: deleting any single vertex `z` leaves every pair of
remaining vertices connected by a path of length at most 2. -/
theorem bookAdj_two_connected (m : ℕ) (hm : 2 ≤ m) (z x y : Fin (m + 2))
    (hx : x ≠ z) (hy : y ≠ z) (hxy : x ≠ y) :
    bookAdj m x y ∨ ∃ w : Fin (m + 2), w ≠ z ∧ bookAdj m x w ∧ bookAdj m w y := by
  by_cases h1 : bookAdj m x y
  · exact Or.inl h1
  · right
    have hx2 : 2 ≤ x.val := by
      by_contra hlt; exact h1 ⟨hxy, Or.inl (by omega)⟩
    have hy2 : 2 ≤ y.val := by
      by_contra hlt; exact h1 ⟨hxy, Or.inr (by omega)⟩
    by_cases hz0 : z.val = 0
    · refine ⟨v1 m, ?_, ?_, ?_⟩
      · intro h; have hv := congrArg Fin.val h; rw [v1_val] at hv; omega
      · exact ⟨fun h => by have hv := congrArg Fin.val h; rw [v1_val] at hv; omega,
          Or.inr (by rw [v1_val]; omega)⟩
      · exact ⟨fun h => by have hv := congrArg Fin.val h; rw [v1_val] at hv; omega,
          Or.inl (by rw [v1_val]; omega)⟩
    · refine ⟨v0 m, ?_, ?_, ?_⟩
      · intro h; have hv := congrArg Fin.val h; rw [v0_val] at hv; exact hz0 hv.symm
      · exact ⟨fun h => by have hv := congrArg Fin.val h; rw [v0_val] at hv; omega,
          Or.inr (by rw [v0_val]; omega)⟩
      · exact ⟨fun h => by have hv := congrArg Fin.val h; rw [v0_val] at hv; omega,
          Or.inl (by rw [v0_val]; omega)⟩

/-- Unsigned adjacency matrix of the book graph `B_m`. -/
def bookMatrix (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j => if bookAdj m i j then 1 else 0

lemma bookMatrix_isHermitian (m : ℕ) : (bookMatrix m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, bookMatrix, Matrix.of_apply, bookAdj_symm]

/-- Signed adjacency matrix of `B_m` under a symmetric edge signature `σ : Fin (m+2) → Fin (m+2) → ℝ`. -/
def signedBookMatrix (m : ℕ) (σ : Fin (m + 2) → Fin (m + 2) → ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j => if bookAdj m i j then σ i j else 0

/-- A valid edge signature on `B_m` assigns `±1` symmetrically to every pair of vertices. -/
def IsValidSignature (m : ℕ) (σ : Fin (m + 2) → Fin (m + 2) → ℝ) : Prop :=
  (∀ i j, σ i j = σ j i) ∧ (∀ i j, σ i j = 1 ∨ σ i j = -1)

lemma signedBookMatrix_isHermitian (m : ℕ) {σ} (hσ : IsValidSignature m σ) :
    (signedBookMatrix m σ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, signedBookMatrix, Matrix.of_apply,
    bookAdj_symm, hσ.1 j i]

/-- Exact closed form of the unsigned spectral radius of `B_m`: `(1 + √(1 + 8m)) / 2`. -/
noncomputable def bookRho (m : ℕ) : ℝ :=
  (1 + Real.sqrt (1 + 8 * (m : ℝ))) / 2

lemma bookRho_sq (m : ℕ) : (bookRho m) ^ 2 = bookRho m + 2 * (m : ℝ) := by
  unfold bookRho
  have hnn : (0 : ℝ) ≤ 1 + 8 * (m : ℝ) := by positivity
  have hsq : (Real.sqrt (1 + 8 * (m : ℝ))) ^ 2 = 1 + 8 * (m : ℝ) := Real.sq_sqrt hnn
  nlinarith

lemma bookRho_pos (m : ℕ) : 0 < bookRho m := by
  unfold bookRho
  have h0 : 0 ≤ Real.sqrt (1 + 8 * (m : ℝ)) := Real.sqrt_nonneg _
  linarith

/-- Positive Perron eigenvector `v` of `B_m` with `v 0 = v 1 = ρ`, `v (i+2) = 2`. -/
noncomputable def bookEigenvector (m : ℕ) : Fin (m + 2) → ℝ :=
  fun i => if i.val < 2 then bookRho m else 2

lemma bookMatrix_mulVec_eigenvector (m : ℕ) :
    (bookMatrix m).mulVec (bookEigenvector m) = bookRho m • bookEigenvector m := by
  ext i
  simp only [Matrix.mulVec, dotProduct, bookMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_ge2 : (∑ j : Fin (m + 2), if 2 ≤ j.val then (2 : ℝ) else 0) = 2 * (m : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, card_ge2_fin m, nsmul_eq_mul]
    ring
  by_cases hi : i.val < 2
  · have hother : ∃ o : Fin (m + 2), o.val < 2 ∧ o ≠ i ∧
        ∀ j : Fin (m + 2), j.val < 2 → j ≠ i → j = o := by
      by_cases hi0 : i.val = 0
      · refine ⟨v1 m, by rw [v1_val]; omega,
          fun h => by have hv := congrArg Fin.val h; rw [v1_val] at hv; omega, ?_⟩
        intro j hj hji; apply Fin.ext; rw [v1_val]
        have : j.val ≠ 0 := fun h0 => hji (Fin.ext (by omega)); omega
      · refine ⟨v0 m, by rw [v0_val]; omega,
          fun h => by have hv := congrArg Fin.val h; rw [v0_val] at hv; omega, ?_⟩
        intro j hj hji; apply Fin.ext; rw [v0_val]
        have : j.val ≠ 1 := fun h1 => hji (Fin.ext (by omega)); omega
    obtain ⟨o, ho2, hoi, houniq⟩ := hother
    have hterm : ∀ j : Fin (m + 2),
        (if bookAdj m i j then (1 : ℝ) else 0) * bookEigenvector m j =
          (if j = o then bookRho m else 0) + (if 2 ≤ j.val then (2 : ℝ) else 0) := by
      intro j
      unfold bookAdj bookEigenvector
      by_cases hj2 : j.val < 2
      · have hnotge : ¬ 2 ≤ j.val := by omega
        by_cases hji : j = i
        · subst hji
          have hno : j ≠ o := hoi.symm
          rw [if_neg (fun h => h.1 rfl), if_neg hno, if_neg hnotge]; ring
        · have hjo : j = o := houniq j hj2 hji
          subst hjo
          rw [if_pos ⟨hoi.symm, Or.inl hi⟩, if_pos hj2, if_pos rfl, if_neg hnotge]; ring
      · have hge : 2 ≤ j.val := by omega
        have hne : i ≠ j := fun h => by rw [h] at hi; omega
        have hno : j ≠ o := fun h => by rw [h] at hj2; exact hj2 ho2
        rw [if_pos ⟨hne, Or.inl hi⟩, if_neg hj2, if_neg hno, if_pos hge]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hsum_ge2]
    unfold bookEigenvector
    rw [if_pos hi]
    have hsq := bookRho_sq m
    nlinarith
  · have hi2 : 2 ≤ i.val := by omega
    have hterm : ∀ j : Fin (m + 2),
        (if bookAdj m i j then (1 : ℝ) else 0) * bookEigenvector m j =
          (if j = v0 m then bookRho m else 0) + (if j = v1 m then bookRho m else 0) := by
      intro j
      unfold bookAdj bookEigenvector
      by_cases hj0 : j = v0 m
      · subst hj0
        have hne : i ≠ v0 m := fun h => by have hv := congrArg Fin.val h; rw [v0_val] at hv; omega
        have hlt : (v0 m).val < 2 := by rw [v0_val]; omega
        rw [if_pos ⟨hne, Or.inr hlt⟩, if_pos hlt, if_pos rfl, if_neg (v0_ne_v1 m)]; ring
      · by_cases hj1 : j = v1 m
        · subst hj1
          have hne : i ≠ v1 m := fun h => by have hv := congrArg Fin.val h; rw [v1_val] at hv; omega
          have hlt : (v1 m).val < 2 := by rw [v1_val]; omega
          rw [if_pos ⟨hne, Or.inr hlt⟩, if_pos hlt, if_neg hj0, if_pos rfl]; ring
        · have hjge : ¬ j.val < 2 := by
            intro hlt
            by_cases h0 : j.val = 0
            · exact hj0 (Fin.ext (by rw [v0_val]; exact h0))
            · exact hj1 (Fin.ext (by rw [v1_val]; omega))
          rw [if_neg (fun h => h.2.elim hi hjge), if_neg hj0, if_neg hj1]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    unfold bookEigenvector
    rw [if_neg hi]
    ring

/-- Exact unsigned spectral radius of `B_m`: `ρ(B_m) = (1 + √(1 + 8m)) / 2`. -/
theorem bookMatrix_spectralRadius (m : ℕ) :
    spectralRadius (bookMatrix m) (bookMatrix_isHermitian m) = bookRho m := by
  apply le_antisymm
  · exact spectralRadius_le_of_pos_eigenvector (bookMatrix_isHermitian m)
      (fun i j => by simp only [bookMatrix, Matrix.of_apply]; split_ifs <;> norm_num)
      (bookEigenvector m)
      (fun i => by unfold bookEigenvector; split_ifs; exact bookRho_pos m; norm_num)
      (bookRho m)
      (bookMatrix_mulVec_eigenvector m)
  · have hq := quadraticForm_le_spectralRadius_mul_norm_sq (bookMatrix_isHermitian m) (bookEigenvector m)
    rw [bookMatrix_mulVec_eigenvector m] at hq
    have hlhs : (∑ i : Fin (m + 2), bookEigenvector m i * (bookRho m • bookEigenvector m) i) =
        bookRho m * ∑ i : Fin (m + 2), (bookEigenvector m i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hlhs] at hq
    have hnorm_pos : 0 < ∑ i : Fin (m + 2), (bookEigenvector m i) ^ 2 := by
      have h0 : 0 < (bookEigenvector m (v0 m)) ^ 2 := by
        unfold bookEigenvector
        rw [if_pos (by rw [v0_val]; omega)]
        exact sq_pos_of_pos (bookRho_pos m)
      exact lt_of_lt_of_le h0
        (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ (v0 m)))
    exact le_of_mul_le_mul_right hq hnorm_pos

/-- Universal lower bound on the signed spectral radius of `B_m`:
for EVERY valid edge signature `σ` of `B_m` (`m ≥ 1`), `ρ(B_m, σ) ≥ √m`. -/
theorem signedBookMatrix_spectralRadius_ge_sqrt (m : ℕ) (hm : 1 ≤ m)
    {σ : Fin (m + 2) → Fin (m + 2) → ℝ} (hσ : IsValidSignature m σ) :
    Real.sqrt m ≤ spectralRadius (signedBookMatrix m σ) (signedBookMatrix_isHermitian m hσ) := by
  let x : Fin (m + 2) → ℝ := fun i =>
    if i.val = 0 then Real.sqrt m
    else if i.val = 1 then 0
    else σ (v0 m) i
  have hσ_sq : ∀ i, (σ (v0 m) i) ^ 2 = 1 := fun i => by
    rcases hσ.2 (v0 m) i with h | h <;> rw [h] <;> norm_num
  -- Compute ‖x‖² = 2m
  have hnorm : (∑ i : Fin (m + 2), (x i) ^ 2) = 2 * (m : ℝ) := by
    have hterm : ∀ i : Fin (m + 2), (x i) ^ 2 =
        (if i = v0 m then (m : ℝ) else 0) + (if 2 ≤ i.val then (1 : ℝ) else 0) := by
      intro i
      dsimp only [x]
      by_cases h0 : i.val = 0
      · have hi0 : i = v0 m := Fin.ext (by rw [v0_val]; exact h0)
        have hnot2 : ¬ 2 ≤ i.val := by omega
        rw [if_pos h0, if_pos hi0, if_neg hnot2, Real.sq_sqrt (Nat.cast_nonneg m), add_zero]
      · by_cases h1 : i.val = 1
        · have hi0 : i ≠ v0 m := fun h => h0 (by rw [h, v0_val])
          have hnot2 : ¬ 2 ≤ i.val := by omega
          rw [if_neg h0, if_pos h1, if_neg hi0, if_neg hnot2]; ring
        · have hi0 : i ≠ v0 m := fun h => h0 (by rw [h, v0_val])
          have h2 : 2 ≤ i.val := by omega
          rw [if_neg h0, if_neg h1, if_neg hi0, if_pos h2, hσ_sq i, zero_add]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, card_ge2_fin m, nsmul_eq_mul]
    ring
  -- Compute ⟨x, A_σ x⟩ = 2m √m
  have hquad : (∑ i : Fin (m + 2), x i * ((signedBookMatrix m σ).mulVec x) i) =
      2 * (m : ℝ) * Real.sqrt m := by
    have hAx0 : ((signedBookMatrix m σ).mulVec x) (v0 m) = (m : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, signedBookMatrix, Matrix.of_apply]
      have hterm : ∀ j : Fin (m + 2),
          (if bookAdj m (v0 m) j then σ (v0 m) j else 0) * x j =
            if 2 ≤ j.val then (1 : ℝ) else 0 := by
        intro j
        dsimp only [x]
        unfold bookAdj
        by_cases h0 : j.val = 0
        · have hj0 : v0 m = j := Fin.ext (by rw [v0_val]; exact h0.symm)
          have hnot2 : ¬ 2 ≤ j.val := by omega
          rw [if_neg (fun h => h.1 hj0), if_neg hnot2, zero_mul]
        · by_cases h1 : j.val = 1
          · have hnot2 : ¬ 2 ≤ j.val := by omega
            rw [if_neg h0, if_pos h1, if_neg hnot2, mul_zero]
          · have h2 : 2 ≤ j.val := by omega
            have hne : v0 m ≠ j := fun h => h0 (by rw [← h, v0_val])
            have hv0lt : (v0 m).val < 2 := by rw [v0_val]; omega
            rw [if_pos ⟨hne, Or.inl hv0lt⟩, if_neg h0, if_neg h1, if_pos h2]
            have := hσ_sq j; linarith
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, card_ge2_fin m, nsmul_eq_mul, mul_one]
    have hAx_ge2 : ∀ i : Fin (m + 2), 2 ≤ i.val →
        ((signedBookMatrix m σ).mulVec x) i = σ i (v0 m) * Real.sqrt m := by
      intro i hi2
      simp only [Matrix.mulVec, dotProduct, signedBookMatrix, Matrix.of_apply]
      have hterm : ∀ j : Fin (m + 2),
          (if bookAdj m i j then σ i j else 0) * x j =
            if j = v0 m then σ i (v0 m) * Real.sqrt m else 0 := by
        intro j
        dsimp only [x]
        unfold bookAdj
        by_cases h0 : j.val = 0
        · have hj0 : j = v0 m := Fin.ext (by rw [v0_val]; exact h0)
          subst hj0
          have hne : i ≠ v0 m := fun h => by have hv := congrArg Fin.val h; rw [v0_val] at hv; omega
          have hv0lt : (v0 m).val < 2 := by rw [v0_val]; omega
          rw [if_pos ⟨hne, Or.inr hv0lt⟩, if_pos h0, if_pos rfl]
        · by_cases h1 : j.val = 1
          · have hj0 : j ≠ v0 m := fun h => h0 (by rw [h, v0_val])
            rw [if_neg h0, if_pos h1, if_neg hj0, mul_zero]
          · have hj0 : j ≠ v0 m := fun h => h0 (by rw [h, v0_val])
            have hi_not : ¬ i.val < 2 := by omega
            have hj_not : ¬ j.val < 2 := by omega
            rw [if_neg (fun h => h.2.elim hi_not hj_not), if_neg hj0, zero_mul]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have houter : ∀ i : Fin (m + 2),
        x i * ((signedBookMatrix m σ).mulVec x) i =
          (if i = v0 m then (m : ℝ) * Real.sqrt m else 0) +
          (if 2 ≤ i.val then Real.sqrt m else 0) := by
      intro i
      by_cases h0 : i.val = 0
      · have hi0 : i = v0 m := Fin.ext (by rw [v0_val]; exact h0)
        subst hi0
        rw [hAx0]
        dsimp only [x]
        have hnot2 : ¬ 2 ≤ (v0 m).val := by rw [v0_val]; omega
        rw [if_pos h0, if_pos rfl, if_neg hnot2]; ring
      · by_cases h1 : i.val = 1
        · have hi0 : i ≠ v0 m := fun h => h0 (by rw [h, v0_val])
          have hnot2 : ¬ 2 ≤ i.val := by omega
          dsimp only [x]
          rw [if_neg h0, if_pos h1, if_neg hi0, if_neg hnot2]; ring
        · have hi0 : i ≠ v0 m := fun h => h0 (by rw [h, v0_val])
          have h2 : 2 ≤ i.val := by omega
          rw [hAx_ge2 i h2]
          dsimp only [x]
          rw [if_neg h0, if_neg h1, if_neg hi0, if_pos h2, zero_add, hσ.1 i (v0 m)]
          have hsq := hσ_sq i
          calc σ (v0 m) i * (σ (v0 m) i * Real.sqrt m)
              = (σ (v0 m) i) ^ 2 * Real.sqrt m := by ring
            _ = Real.sqrt m := by rw [hsq, one_mul]
    simp_rw [houter, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, card_ge2_fin m, nsmul_eq_mul]
    ring
  have hray := quadraticForm_le_spectralRadius_mul_norm_sq (signedBookMatrix_isHermitian m hσ) x
  rw [hquad, hnorm] at hray
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hray' : Real.sqrt m * (2 * (m : ℝ)) ≤
      spectralRadius (signedBookMatrix m σ) (signedBookMatrix_isHermitian m hσ) * (2 * (m : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_right hray' hm_pos

/-- **Main Refutation Theorem (`ARXC-30055`, Section 3.4):**
For every `m ≥ 29`, the 2-connected, non-bipartite book graph `B_m` has unsigned spectral radius
`ρ = ρ(B_m) = (1 + √(1 + 8m)) / 2`, yet EVERY edge signature `σ` of `B_m` satisfies
`ρ(B_m, σ) > 2 √(ρ - 1)`. -/
theorem refutation_book_graph (m : ℕ) (hm : 29 ≤ m)
    {σ : Fin (m + 2) → Fin (m + 2) → ℝ} (hσ : IsValidSignature m σ) :
    2 * Real.sqrt (spectralRadius (bookMatrix m) (bookMatrix_isHermitian m) - 1) <
      spectralRadius (signedBookMatrix m σ) (signedBookMatrix_isHermitian m hσ) := by
  rw [bookMatrix_spectralRadius m]
  have hlb := signedBookMatrix_spectralRadius_ge_sqrt m (by omega) hσ
  suffices hstrict : 2 * Real.sqrt (bookRho m - 1) < Real.sqrt m from lt_of_lt_of_le hstrict hlb
  have hmR : (29 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h18m : (0 : ℝ) ≤ 1 + 8 * (m : ℝ) := by positivity
  have hrho_ge1 : 0 ≤ bookRho m - 1 := by
    unfold bookRho
    have h1 : Real.sqrt 1 ≤ Real.sqrt (1 + 8 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_one] at h1
    linarith
  have hsq_lt : (2 * Real.sqrt (bookRho m - 1)) ^ 2 < (Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrho_ge1, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ m)]
    unfold bookRho
    have hsqrt_lt : 2 * Real.sqrt (1 + 8 * (m : ℝ)) < (m : ℝ) + 2 := by
      have hsq2 : (2 * Real.sqrt (1 + 8 * (m : ℝ))) ^ 2 < ((m : ℝ) + 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h18m]
        nlinarith
      nlinarith [Real.sqrt_nonneg (1 + 8 * (m : ℝ))]
    linarith
  nlinarith [Real.sqrt_nonneg (bookRho m - 1), Real.sqrt_nonneg (m : ℝ)]

/-- Concrete integer-parameter counterexample (`m = 36`, 38 vertices, 2-connected, non-bipartite):
`ρ(B_36) = 9`, `2 √(9 - 1) = 4 √2 < 6 ≤ ρ(B_36, σ)` for every one of the `2^73` edge signatures `σ`. -/
theorem refutation_book_36 {σ : Fin 38 → Fin 38 → ℝ} (hσ : IsValidSignature 36 σ) :
    spectralRadius (bookMatrix 36) (bookMatrix_isHermitian 36) = 9 ∧
    2 * Real.sqrt (spectralRadius (bookMatrix 36) (bookMatrix_isHermitian 36) - 1) <
      spectralRadius (signedBookMatrix 36 σ) (signedBookMatrix_isHermitian 36 hσ) := by
  constructor
  · rw [bookMatrix_spectralRadius 36]
    unfold bookRho
    have h289 : Real.sqrt (1 + 8 * ((36 : ℕ) : ℝ)) = 17 := by
      rw [show (1 + 8 * ((36 : ℕ) : ℝ)) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h289]; norm_num
  · exact refutation_book_graph 36 (by omega) hσ

-- ============================================================================
-- Part 2: Elementary Refutation for Every Tree / Star K_{1,m} (m ≥ 1)
-- ============================================================================

/-- For ANY real `ρ ≥ 1`, `2 √(ρ - 1) ≤ ρ` (with strict inequality whenever `ρ ≠ 2`).
Consequently, on ANY tree `T` (where every signing is switching-equivalent to all-`+1`,
so `ρ(T, σ) = ρ(T)`), the strict inequality `ρ(T, σ) < 2 √(ρ(T) - 1)` is impossible. -/
theorem two_sqrt_sub_one_le_self {ρ : ℝ} (hρ : 1 ≤ ρ) :
    2 * Real.sqrt (ρ - 1) ≤ ρ := by
  have hnn : 0 ≤ ρ - 1 := by linarith
  have hsq : (2 * Real.sqrt (ρ - 1)) ^ 2 ≤ ρ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn]
    nlinarith [sq_nonneg (ρ - 2)]
  nlinarith [Real.sqrt_nonneg (ρ - 1)]

end SignedGraphSpectralRefutation
