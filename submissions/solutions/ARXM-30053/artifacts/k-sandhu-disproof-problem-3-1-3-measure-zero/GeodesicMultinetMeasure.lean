import Mathlib

/-!
# Disproof of Problem 3.1.3 (Problem 5) in Nabutovsky & Parsch (arXiv:1904.00483v1)

Problem 3.1.3 of Alexander Nabutovsky and Fabian Parsch,
*"Geodesic Nets: Some Examples and Open Problems"* (arXiv:1904.00483v1, Section 3.1, line 530),
asks:

> Let `Σ` be the set of all triples `S` of points of the Euclidean plane such that there exist
> geodesic multinets with `3` unbalanced vertices at `S` and arbitrarily many balanced vertices.
> Is it true that `Σ` is a set of measure zero (in `(ℝ²)³`)?

We prove that the answer is **NO**: every acute triangle `(A₁, A₂, A₃)` belongs to `Σ`,
via an explicit connected `K_{3,m}` weighted-Fermat-star geodesic multinet with `m` distinct
balanced vertices of degree `3` using weights `(3m + j, 3m, 3m)` for `j = 1, ..., m`.
Since the set of acute triangles is a nonempty open subset of `(ℝ²)³`, `Σ` has strictly positive
6-dimensional Lebesgue measure (`MeasureTheory.volume SigmaSet ≠ 0`).
-/

open scoped BigOperators
open MeasureTheory Set Filter

namespace ARXM30053

/-- The Euclidean plane `ℝ²` with its standard inner product, norm, and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Unit direction vector pointing from `u` toward `v` in `ℝ²`. -/
noncomputable def unitDir (u v : Plane) : Plane :=
  (‖v - u‖)⁻¹ • (v - u)

lemma norm_unitDir {u v : Plane} (h : u ≠ v) : ‖unitDir u v‖ = 1 := by
  unfold unitDir
  have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hpos : 0 < ‖v - u‖ := norm_pos_iff.mpr hne
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

lemma unitDir_ne_zero {u v : Plane} (h : u ≠ v) : unitDir u v ≠ 0 := by
  intro h0
  have h1 := norm_unitDir h
  rw [h0, norm_zero] at h1
  norm_num at h1

lemma unitDir_swap (u v : Plane) : unitDir v u = -unitDir u v := by
  unfold unitDir
  rw [show u - v = -(v - u) by abel, norm_neg, smul_neg]

/-- A connected geodesic multinet in `ℝ²` with unbalanced vertex set `S = {A₁, A₂, A₃}`,
faithful to Definition 1.1.1 and the conventions of Sections 1.1–1.2 of arXiv:1904.00483v1:
- `B` is the finite set of balanced (inner) vertices, disjoint from `S`.
- `adj` is a finite simple graph on `V = B ∪ S` (distinct non-constant straight segments;
  edges are allowed to intersect in multinets) with no edges between unbalanced vertices.
- Each edge carries a positive integer multiplicity `weight u v ≥ 1`.
- The multinet is connected (`Relation.ReflTransGen adj A₁ v` for all `v ∈ V`).
- Every balanced vertex `b ∈ B` has degree `≥ 3` and zero weighted unit-vector sum.
- Every boundary vertex `a ∈ S` has nonzero imbalance vector. -/
structure GeodesicMultinet3 (A₁ A₂ A₃ : Plane) where
  B : Finset Plane
  hB_disj : ∀ b ∈ B, b ≠ A₁ ∧ b ≠ A₂ ∧ b ≠ A₃
  adj : Plane → Plane → Prop
  adj_symm : Symmetric adj
  adj_irrefl : ∀ u, ¬ adj u u
  adj_mem : ∀ u v, adj u v → u ∈ B ∪ {A₁, A₂, A₃} ∧ v ∈ B ∪ {A₁, A₂, A₃}
  no_boundary_edges :
    ∀ u ∈ ({A₁, A₂, A₃} : Finset Plane), ∀ v ∈ ({A₁, A₂, A₃} : Finset Plane), ¬ adj u v
  weight : Plane → Plane → ℕ
  weight_symm : ∀ u v, weight u v = weight v u
  weight_pos : ∀ u v, adj u v → 0 < weight u v
  deg_ge_three : ∀ b ∈ B,
    letI := Classical.decRel adj
    3 ≤ ((B ∪ {A₁, A₂, A₃}).filter (adj b)).card
  connected : ∀ v ∈ B ∪ {A₁, A₂, A₃}, Relation.ReflTransGen adj A₁ v
  balanced : ∀ b ∈ B,
    letI := Classical.decRel adj
    ∑ v ∈ (B ∪ {A₁, A₂, A₃}).filter (adj b), (weight b v : ℝ) • unitDir b v = 0
  unbalanced : ∀ a ∈ ({A₁, A₂, A₃} : Finset Plane),
    letI := Classical.decRel adj
    ∑ v ∈ (B ∪ {A₁, A₂, A₃}).filter (adj a), (weight a v : ℝ) • unitDir a v ≠ 0

/-- The set `Σ ⊆ (ℝ²)³` of triples of distinct points admitting geodesic multinets with
arbitrarily many balanced vertices (Problem 3.1.3 of arXiv:1904.00483v1). -/
def SigmaSet : Set (Plane × Plane × Plane) :=
  {T | T.1 ≠ T.2.1 ∧ T.2.1 ≠ T.2.2 ∧ T.1 ≠ T.2.2 ∧
    ∀ k : ℕ, ∃ G : GeodesicMultinet3 T.1 T.2.1 T.2.2, k ≤ G.B.card}

/-- The set of acute triangles in `(ℝ²)³`, defined by strictly positive interior dot products
at all three vertices. -/
def AcuteTriangles : Set (Plane × Plane × Plane) :=
  {T | 0 < @inner ℝ _ _ (T.2.1 - T.1) (T.2.2 - T.1) ∧
       0 < @inner ℝ _ _ (T.1 - T.2.1) (T.2.2 - T.2.1) ∧
       0 < @inner ℝ _ _ (T.1 - T.2.2) (T.2.1 - T.2.2)}

lemma isOpen_acuteTriangles : IsOpen AcuteTriangles := by
  have h1 : Continuous (fun T : Plane × Plane × Plane =>
      @inner ℝ _ _ (T.2.1 - T.1) (T.2.2 - T.1)) :=
    Continuous.inner ((continuous_fst.comp continuous_snd).sub continuous_fst)
      ((continuous_snd.comp continuous_snd).sub continuous_fst)
  have h2 : Continuous (fun T : Plane × Plane × Plane =>
      @inner ℝ _ _ (T.1 - T.2.1) (T.2.2 - T.2.1)) :=
    Continuous.inner (continuous_fst.sub (continuous_fst.comp continuous_snd))
      ((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd))
  have h3 : Continuous (fun T : Plane × Plane × Plane =>
      @inner ℝ _ _ (T.1 - T.2.2) (T.2.1 - T.2.2)) :=
    Continuous.inner (continuous_fst.sub (continuous_snd.comp continuous_snd))
      ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) h1).inter
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) h2).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) h3))

lemma nonempty_acuteTriangles : AcuteTriangles.Nonempty := by
  let A₁ : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let A₂ : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let A₃ : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 : ℝ) / 2, 1]
  refine ⟨(A₁, A₂, A₃), ?_, ?_, ?_⟩
  · simp [A₁, A₂, A₃, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  · simp [A₁, A₂, A₃, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num
  · simp [A₁, A₂, A₃, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num

lemma acute_vertices_distinct {A₁ A₂ A₃ : Plane} (h : (A₁, A₂, A₃) ∈ AcuteTriangles) :
    A₁ ≠ A₂ ∧ A₂ ≠ A₃ ∧ A₁ ≠ A₃ := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro heq; rw [heq, sub_self, inner_zero_left] at h1; exact lt_irrefl 0 h1
  · intro heq; rw [heq, sub_self, inner_zero_right] at h2; exact lt_irrefl 0 h2
  · intro heq; rw [heq, sub_self, inner_zero_right] at h1; exact lt_irrefl 0 h1

/-- Elementary quadratic upper bound for perturbed norm:
for unit vectors `u, d` and `0 < t < r`, `‖r • u - t • d‖ ≤ r - t ⟨u, d⟩ + t² / (2r)`. -/
lemma norm_sub_le_quad {u d : Plane} (hu : ‖u‖ = 1) (hd : ‖d‖ = 1)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (htr : t < r) :
    ‖r • u - t • d‖ ≤ r - t * @inner ℝ _ _ u d + t ^ 2 / (2 * r) := by
  set c := @inner ℝ _ _ u d
  have hc_le : c ≤ 1 := by
    have hcs := abs_real_inner_le_norm u d
    rw [hu, hd, mul_one] at hcs
    exact le_trans (le_abs_self c) hcs
  have hrhs_nonneg : 0 ≤ r - t * c + t ^ 2 / (2 * r) := by
    have h1 : t * c ≤ t := by nlinarith
    have h2 : 0 ≤ t ^ 2 / (2 * r) := by positivity
    linarith
  have hsq : ‖r • u - t • d‖ ^ 2 ≤ (r - t * c + t ^ 2 / (2 * r)) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg ht.le, hu, hd, mul_one, mul_one, real_inner_smul_left,
      real_inner_smul_right]
    have hdiff : (r - t * c + t ^ 2 / (2 * r)) ^ 2 - (r ^ 2 - 2 * (r * (t * c)) + t ^ 2) =
        t ^ 2 * (c - t / (2 * r)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (c - t / (2 * r)), sq_nonneg t]
  nlinarith [norm_nonneg (r • u - t • d)]

/-- Derivative of `t ↦ ‖x + t • h - a‖` at `t = 0` when `x ≠ a`. -/
lemma hasDerivAt_norm_line {x a h : Plane} (hne : x ≠ a) :
    HasDerivAt (fun t : ℝ => ‖x + t • h - a‖) (@inner ℝ _ _ (unitDir a x) h) 0 := by
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖x - a‖ := norm_pos_iff.mpr hxa
  have hfun : (fun t : ℝ => ‖x + t • h - a‖) =
      fun t : ℝ => Real.sqrt (‖x - a‖ ^ 2 + 2 * @inner ℝ _ _ (x - a) h * t + ‖h‖ ^ 2 * t ^ 2) := by
    ext t
    have hrew : x + t • h - a = (x - a) + t • h := by abel
    rw [hrew]
    have hsq : ‖(x - a) + t • h‖ ^ 2 =
        ‖x - a‖ ^ 2 + 2 * @inner ℝ _ _ (x - a) h * t + ‖h‖ ^ 2 * t ^ 2 := by
      rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow,
        sq_abs]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  have hpoly : HasDerivAt
      (fun t : ℝ => ‖x - a‖ ^ 2 + 2 * @inner ℝ _ _ (x - a) h * t + ‖h‖ ^ 2 * t ^ 2)
      (2 * @inner ℝ _ _ (x - a) h) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ‖x - a‖ ^ 2) 0 0 := hasDerivAt_const 0 _
    have h2 : HasDerivAt (fun t : ℝ => 2 * @inner ℝ _ _ (x - a) h * t)
        (2 * @inner ℝ _ _ (x - a) h) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * @inner ℝ _ _ (x - a) h)
    have h3 : HasDerivAt (fun t : ℝ => ‖h‖ ^ 2 * t ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖h‖ ^ 2))
    have h12 : HasDerivAt (fun t : ℝ => ‖x - a‖ ^ 2 + 2 * @inner ℝ _ _ (x - a) h * t)
        (0 + 2 * @inner ℝ _ _ (x - a) h) 0 := h1.add h2
    have h123 : HasDerivAt
        (fun t : ℝ => ‖x - a‖ ^ 2 + 2 * @inner ℝ _ _ (x - a) h * t + ‖h‖ ^ 2 * t ^ 2)
        (0 + 2 * @inner ℝ _ _ (x - a) h + 0) 0 := h12.add h3
    simpa using h123
  have h0ne : ‖x - a‖ ^ 2 + 2 * @inner ℝ _ _ (x - a) h * 0 + ‖h‖ ^ 2 * 0 ^ 2 ≠ 0 := by
    simp [hnorm_pos.ne']
  have hsqrt := hpoly.sqrt h0ne
  convert hsqrt using 1
  simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.sqrt_sq hnorm_pos.le]
  unfold unitDir
  rw [real_inner_smul_left]
  field_simp [hnorm_pos.ne']

/-- Vertex exclusion helper: if `O` globally minimizes `w₁‖x - A₁‖ + w₂‖x - A₂‖ + w₃‖x - A₃‖`
with positive weights satisfying `w₁² < w₂² + w₃²` and `⟨A₂ - A₁, A₃ - A₁⟩ > 0`, then `O ≠ A₁`. -/
lemma minimizer_ne_vertex {A₁ A₂ A₃ O : Plane} {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hsq : w₁ ^ 2 < w₂ ^ 2 + w₃ ^ 2)
    (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ A₃)
    (hacute : 0 < @inner ℝ _ _ (A₂ - A₁) (A₃ - A₁))
    (hmin : ∀ x : Plane,
      w₁ * ‖O - A₁‖ + w₂ * ‖O - A₂‖ + w₃ * ‖O - A₃‖ ≤
      w₁ * ‖x - A₁‖ + w₂ * ‖x - A₂‖ + w₃ * ‖x - A₃‖) :
    O ≠ A₁ := by
  intro hO
  subst O
  set r₂ := ‖A₂ - A₁‖
  set r₃ := ‖A₃ - A₁‖
  have hr₂ : 0 < r₂ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h12))
  have hr₃ : 0 < r₃ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h13))
  set u₂ := unitDir A₁ A₂
  set u₃ := unitDir A₁ A₃
  have hu₂ : ‖u₂‖ = 1 := norm_unitDir h12
  have hu₃ : ‖u₃‖ = 1 := norm_unitDir h13
  have hu_pos : 0 < @inner ℝ _ _ u₂ u₃ := by
    unfold u₂ u₃ unitDir
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hr₂) (mul_pos (inv_pos.mpr hr₃) hacute)
  set v := w₂ • u₂ + w₃ • u₃
  have hv_sq : w₁ ^ 2 < ‖v‖ ^ 2 := by
    have hvs : ‖v‖ ^ 2 = w₂ ^ 2 + 2 * (w₂ * w₃ * @inner ℝ _ _ u₂ u₃) + w₃ ^ 2 := by
      unfold v
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hw₂.le,
        Real.norm_of_nonneg hw₃.le, hu₂, hu₃, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right]
      ring
    nlinarith [mul_pos (mul_pos hw₂ hw₃) hu_pos]
  have hv_gt : w₁ < ‖v‖ := by nlinarith [norm_nonneg v]
  have hv_pos : 0 < ‖v‖ := lt_trans hw₁ hv_gt
  set d := (‖v‖)⁻¹ • v
  have hd : ‖d‖ = 1 := by
    unfold d
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hinner_d : w₂ * @inner ℝ _ _ u₂ d + w₃ * @inner ℝ _ _ u₃ d = ‖v‖ := by
    have hvd : @inner ℝ _ _ v d = ‖v‖ := by
      unfold d
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hv_pos.ne']
    rw [← hvd]
    unfold v
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  set C := w₂ / (2 * r₂) + w₃ / (2 * r₃) + 1
  have hC : 0 < C := by positivity
  set t := min (r₂ / 2) (min (r₃ / 2) ((‖v‖ - w₁) / (2 * C)))
  have ht_pos : 0 < t := by
    apply lt_min (half_pos hr₂)
    apply lt_min (half_pos hr₃)
    exact div_pos (sub_pos.mpr hv_gt) (by positivity)
  have ht_r₂ : t < r₂ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₂)
  have ht_r₃ : t < r₃ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hr₃)
  have ht_C : t ≤ (‖v‖ - w₁) / (2 * C) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have h2 : ‖A₁ + t • d - A₂‖ ≤ r₂ - t * @inner ℝ _ _ u₂ d + t ^ 2 / (2 * r₂) := by
    have hru : r₂ • u₂ = A₂ - A₁ := by
      unfold r₂ u₂ unitDir
      rw [smul_smul, mul_inv_cancel₀ hr₂.ne', one_smul]
    have hrew : A₁ + t • d - A₂ = -(r₂ • u₂ - t • d) := by
      rw [hru]; abel
    rw [hrew, norm_neg]
    exact norm_sub_le_quad hu₂ hd hr₂ ht_pos ht_r₂
  have h3 : ‖A₁ + t • d - A₃‖ ≤ r₃ - t * @inner ℝ _ _ u₃ d + t ^ 2 / (2 * r₃) := by
    have hru : r₃ • u₃ = A₃ - A₁ := by
      unfold r₃ u₃ unitDir
      rw [smul_smul, mul_inv_cancel₀ hr₃.ne', one_smul]
    have hrew : A₁ + t • d - A₃ = -(r₃ • u₃ - t • d) := by
      rw [hru]; abel
    rw [hrew, norm_neg]
    exact norm_sub_le_quad hu₃ hd hr₃ ht_pos ht_r₃
  have h1 : ‖A₁ + t • d - A₁‖ = t := by
    have hrew : A₁ + t • d - A₁ = t • d := by abel
    rw [hrew, norm_smul, Real.norm_of_nonneg ht_pos.le, hd, mul_one]
  have hspec := hmin (A₁ + t • d)
  have hA1_zero : ‖A₁ - A₁‖ = 0 := by simp
  have hA12 : ‖A₁ - A₂‖ = r₂ := by rw [norm_sub_rev]
  have hA13 : ‖A₁ - A₃‖ = r₃ := by rw [norm_sub_rev]
  rw [hA1_zero, hA12, hA13, h1] at hspec
  have hupper : w₁ * t + w₂ * ‖A₁ + t • d - A₂‖ + w₃ * ‖A₁ + t • d - A₃‖ ≤
      w₂ * r₂ + w₃ * r₃ - t * (‖v‖ - w₁) + t ^ 2 * (w₂ / (2 * r₂) + w₃ / (2 * r₃)) := by
    have hm2 := mul_le_mul_of_nonneg_left h2 hw₂.le
    have hm3 := mul_le_mul_of_nonneg_left h3 hw₃.le
    have hid :
        w₁ * t + w₂ * (r₂ - t * @inner ℝ _ _ u₂ d + t ^ 2 / (2 * r₂)) +
          w₃ * (r₃ - t * @inner ℝ _ _ u₃ d + t ^ 2 / (2 * r₃)) =
        w₂ * r₂ + w₃ * r₃ - t * (w₂ * @inner ℝ _ _ u₂ d + w₃ * @inner ℝ _ _ u₃ d - w₁) +
          t ^ 2 * (w₂ / (2 * r₂) + w₃ / (2 * r₃)) := by ring
    rw [hinner_d] at hid
    linarith
  have hC_bound : t * C ≤ (‖v‖ - w₁) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right ht_C hC.le
    have hsimp : (‖v‖ - w₁) / (2 * C) * C = (‖v‖ - w₁) / 2 := by field_simp [hC.ne']
    linarith
  have hstrict : t ^ 2 * (w₂ / (2 * r₂) + w₃ / (2 * r₃)) < t * (‖v‖ - w₁) := by
    have hlt1 : w₂ / (2 * r₂) + w₃ / (2 * r₃) < C := by unfold C; linarith
    have hlt2 : t ^ 2 * (w₂ / (2 * r₂) + w₃ / (2 * r₃)) < t ^ 2 * C :=
      mul_lt_mul_of_pos_left hlt1 (sq_pos_of_pos ht_pos)
    have hle3 : t ^ 2 * C ≤ t * ((‖v‖ - w₁) / 2) := by
      have hsqt : t ^ 2 * C = t * (t * C) := by ring
      rw [hsqt]
      exact mul_le_mul_of_nonneg_left hC_bound ht_pos.le
    have hlt4 : t * ((‖v‖ - w₁) / 2) < t * (‖v‖ - w₁) :=
      mul_lt_mul_of_pos_left (half_lt_self (sub_pos.mpr hv_gt)) ht_pos
    linarith
  linarith

/-- Existence of a weighted Fermat point `O ∉ {A₁, A₂, A₃}` satisfying the exact balancing
condition `w₁ u₁ + w₂ u₂ + w₃ u₃ = 0` for any acute triangle and positive integer weights
satisfying pairwise strict Pythagorean inequalities. -/
lemma exists_weighted_fermat {A₁ A₂ A₃ : Plane} (hacute : (A₁, A₂, A₃) ∈ AcuteTriangles)
    {w₁ w₂ w₃ : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hsq₁ : (w₁ : ℝ) ^ 2 < (w₂ : ℝ) ^ 2 + (w₃ : ℝ) ^ 2)
    (hsq₂ : (w₂ : ℝ) ^ 2 < (w₃ : ℝ) ^ 2 + (w₁ : ℝ) ^ 2)
    (hsq₃ : (w₃ : ℝ) ^ 2 < (w₁ : ℝ) ^ 2 + (w₂ : ℝ) ^ 2) :
    ∃ O : Plane, O ≠ A₁ ∧ O ≠ A₂ ∧ O ≠ A₃ ∧
      (w₁ : ℝ) • unitDir O A₁ + (w₂ : ℝ) • unitDir O A₂ + (w₃ : ℝ) • unitDir O A₃ = 0 := by
  have hdist := acute_vertices_distinct hacute
  rcases hdist with ⟨h12, h23, h13⟩
  rcases hacute with ⟨ha1, ha2, ha3⟩
  have hw₁r : (0 : ℝ) < w₁ := Nat.cast_pos.mpr hw₁
  have hw₂r : (0 : ℝ) < w₂ := Nat.cast_pos.mpr hw₂
  have hw₃r : (0 : ℝ) < w₃ := Nat.cast_pos.mpr hw₃
  let F : Plane → ℝ := fun x =>
    (w₁ : ℝ) * ‖x - A₁‖ + (w₂ : ℝ) * ‖x - A₂‖ + (w₃ : ℝ) * ‖x - A₃‖
  have hFcont : Continuous F := by
    unfold F
    fun_prop
  let R : ℝ := ‖A₁‖ + F A₁ + 1
  have hR_nonneg : 0 ≤ R := by
    unfold R F
    positivity
  have hA1_mem : A₁ ∈ Metric.closedBall (0 : Plane) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold R F
    have : 0 ≤ (w₁ : ℝ) * ‖A₁ - A₁‖ + (w₂ : ℝ) * ‖A₁ - A₂‖ + (w₃ : ℝ) * ‖A₁ - A₃‖ := by positivity
    linarith
  obtain ⟨O, hO_mem, hO_min_ball⟩ :=
    (isCompact_closedBall (0 : Plane) R).exists_isMinOn ⟨A₁, hA1_mem⟩ hFcont.continuousOn
  have hO_global : ∀ x : Plane, F O ≤ F x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) R
    · exact hO_min_ball hx
    · have hxR : R < ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hx
      have htri : ‖x‖ - ‖A₁‖ ≤ ‖x - A₁‖ := by
        have := norm_sub_norm_le x A₁
        linarith
      have hw1_ge : (1 : ℝ) ≤ w₁ := by exact_mod_cast hw₁
      have hFx_gt : F A₁ < F x := by
        unfold F R at *
        have h2nn : 0 ≤ (w₂ : ℝ) * ‖x - A₂‖ := by positivity
        have h3nn : 0 ≤ (w₃ : ℝ) * ‖x - A₃‖ := by positivity
        nlinarith [norm_nonneg (x - A₁)]
      exact le_trans (hO_min_ball hA1_mem) hFx_gt.le
  have hO1 : O ≠ A₁ :=
    minimizer_ne_vertex hw₁r hw₂r hw₃r hsq₁ h12 h13 ha1 hO_global
  have hO2 : O ≠ A₂ := by
    refine minimizer_ne_vertex hw₂r hw₁r hw₃r (by linarith) h12.symm h23 ha2 ?_
    intro x
    have := hO_global x
    dsimp [F] at this
    linarith
  have hO3 : O ≠ A₃ := by
    refine minimizer_ne_vertex hw₃r hw₁r hw₂r (by linarith) h13.symm h23.symm ha3 ?_
    intro x
    have := hO_global x
    dsimp [F] at this
    linarith
  refine ⟨O, hO1, hO2, hO3, ?_⟩
  set S : Plane :=
    (w₁ : ℝ) • unitDir O A₁ + (w₂ : ℝ) • unitDir O A₂ + (w₃ : ℝ) • unitDir O A₃
  have hinner_zero : ∀ h : Plane, @inner ℝ _ _ S h = 0 := by
    intro h
    let g : ℝ → ℝ := fun t => F (O + t • h)
    have hmin0 : IsLocalMin g 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      simp only [g, zero_smul, add_zero]
      exact hO_global (O + t • h)
    have hd1 : HasDerivAt (fun t : ℝ => (w₁ : ℝ) * ‖O + t • h - A₁‖)
        ((w₁ : ℝ) * @inner ℝ _ _ (unitDir A₁ O) h) 0 :=
      (hasDerivAt_norm_line hO1).const_mul (w₁ : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => (w₂ : ℝ) * ‖O + t • h - A₂‖)
        ((w₂ : ℝ) * @inner ℝ _ _ (unitDir A₂ O) h) 0 :=
      (hasDerivAt_norm_line hO2).const_mul (w₂ : ℝ)
    have hd3 : HasDerivAt (fun t : ℝ => (w₃ : ℝ) * ‖O + t • h - A₃‖)
        ((w₃ : ℝ) * @inner ℝ _ _ (unitDir A₃ O) h) 0 :=
      (hasDerivAt_norm_line hO3).const_mul (w₃ : ℝ)
    have hdg : HasDerivAt g
        ((w₁ : ℝ) * @inner ℝ _ _ (unitDir A₁ O) h +
         (w₂ : ℝ) * @inner ℝ _ _ (unitDir A₂ O) h +
         (w₃ : ℝ) * @inner ℝ _ _ (unitDir A₃ O) h) 0 :=
      (hd1.add hd2).add hd3
    have hzero : (w₁ : ℝ) * @inner ℝ _ _ (unitDir A₁ O) h +
        (w₂ : ℝ) * @inner ℝ _ _ (unitDir A₂ O) h +
        (w₃ : ℝ) * @inner ℝ _ _ (unitDir A₃ O) h = 0 := by
      rw [← hdg.deriv]
      exact hmin0.deriv_eq_zero
    rw [unitDir_swap O A₁, unitDir_swap O A₂, unitDir_swap O A₃,
      inner_neg_left, inner_neg_left, inner_neg_left] at hzero
    unfold S
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    linarith
  have hS_sq : @inner ℝ _ _ S S = 0 := hinner_zero S
  exact inner_self_eq_zero.mp hS_sq

/-- Every balanced vertex `O` of a weighted star on an acute triangle satisfies
`⟨O - A₁, A₂ - A₁⟩ > 0`, which immediately implies nonvanishing imbalance at `A₁`. -/
lemma balanced_star_inner_pos {A₁ A₂ A₃ O : Plane} {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hO1 : O ≠ A₁) (hO2 : O ≠ A₂) (hO3 : O ≠ A₃)
    (h12 : A₁ ≠ A₂)
    (hacute : 0 < @inner ℝ _ _ (A₂ - A₁) (A₃ - A₁))
    (hbal : w₁ • unitDir O A₁ + w₂ • unitDir O A₂ + w₃ • unitDir O A₃ = 0) :
    0 < @inner ℝ _ _ (O - A₁) (A₂ - A₁) := by
  set c₁ := w₁ * (‖A₁ - O‖)⁻¹
  set c₂ := w₂ * (‖A₂ - O‖)⁻¹
  set c₃ := w₃ * (‖A₃ - O‖)⁻¹
  have hc₁ : 0 < c₁ := mul_pos hw₁ (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hO1.symm)))
  have hc₂ : 0 < c₂ := mul_pos hw₂ (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hO2.symm)))
  have hc₃ : 0 < c₃ := mul_pos hw₃ (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hO3.symm)))
  have hid : (c₁ + c₂ + c₃) • (O - A₁) = c₂ • (A₂ - A₁) + c₃ • (A₃ - A₁) := by
    have hbal' : c₁ • (A₁ - O) + c₂ • (A₂ - O) + c₃ • (A₃ - O) = 0 := by
      simpa [c₁, c₂, c₃, unitDir, smul_smul] using hbal
    have hdiff : c₂ • (A₂ - A₁) + c₃ • (A₃ - A₁) - (c₁ + c₂ + c₃) • (O - A₁) =
        c₁ • (A₁ - O) + c₂ • (A₂ - O) + c₃ • (A₃ - O) := by
      module
    rw [hbal'] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  have hinner := congrArg (fun z : Plane => @inner ℝ _ _ z (A₂ - A₁)) hid
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm (A₂ - A₁) (A₃ - A₁)] at hinner
  have hnorm2 : 0 < ‖A₂ - A₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h12.symm))
  have hrhs : 0 < c₂ * ‖A₂ - A₁‖ ^ 2 + c₃ * @inner ℝ _ _ (A₂ - A₁) (A₃ - A₁) :=
    add_pos (mul_pos hc₂ hnorm2) (mul_pos hc₃ hacute)
  have hsum_pos : 0 < c₁ + c₂ + c₃ := by linarith
  nlinarith

/-- Main geometric construction: every acute triangle belongs to `Σ` (admits connected geodesic
multinets with `3` unbalanced vertices and arbitrarily many balanced vertices of degree `3`). -/
theorem acute_subset_sigma : AcuteTriangles ⊆ SigmaSet := by
  classical
  rintro ⟨A₁, A₂, A₃⟩ hacute
  have hdist := acute_vertices_distinct hacute
  rcases hdist with ⟨h12, h23, h13⟩
  refine ⟨h12, h23, h13, fun k => ?_⟩
  let m : ℕ := max k 1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1)
  have hkm : k ≤ m := le_max_left k 1
  let N : ℕ := 3 * m
  -- For each j ∈ Fin m, obtain a weighted Fermat point O_j with weights (N + j + 1, N, N).
  have hex : ∀ j : Fin m, ∃ O : Plane, O ≠ A₁ ∧ O ≠ A₂ ∧ O ≠ A₃ ∧
      ((N + j.1 + 1 : ℕ) : ℝ) • unitDir O A₁ + (N : ℝ) • unitDir O A₂ +
        (N : ℝ) • unitDir O A₃ = 0 := by
    intro j
    have hN : 0 < N := Nat.mul_pos (by norm_num) hm_pos
    have hw1 : 0 < N + j.1 + 1 := by omega
    have hj_le : (j.1 + 1 : ℝ) ≤ m := by exact_mod_cast j.2
    have hN_eq : (N : ℝ) = 3 * (m : ℝ) := by unfold N; push_cast; ring
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hsq1 : ((N + j.1 + 1 : ℕ) : ℝ) ^ 2 < (N : ℝ) ^ 2 + (N : ℝ) ^ 2 := by
      have hle : ((N + j.1 + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
        push_cast; linarith
      have hnn : (0 : ℝ) ≤ ((N + j.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsq2 : (N : ℝ) ^ 2 < (N : ℝ) ^ 2 + ((N + j.1 + 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((N + j.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hw1
      nlinarith
    have hsq3 : (N : ℝ) ^ 2 < ((N + j.1 + 1 : ℕ) : ℝ) ^ 2 + (N : ℝ) ^ 2 := by linarith
    exact exists_weighted_fermat hacute hw1 hN hN hsq1 hsq2 hsq3
  choose O hO1 hO2 hO3 hObal using hex
  -- Distinctness of O_j: subtracting two balancing equations at the same point forces (j - j') u₁ = 0.
  have hO_inj : Function.Injective O := by
    intro j₁ j₂ heq
    have hb1 := hObal j₁
    have hb2 := hObal j₂
    rw [heq] at hb1
    have hsub : (((N + j₁.1 + 1 : ℕ) : ℝ) - ((N + j₂.1 + 1 : ℕ) : ℝ)) • unitDir (O j₂) A₁ = 0 := by
      rw [sub_smul]
      have : (((N + j₁.1 + 1 : ℕ) : ℝ) • unitDir (O j₂) A₁ + (N : ℝ) • unitDir (O j₂) A₂ +
            (N : ℝ) • unitDir (O j₂) A₃) -
          (((N + j₂.1 + 1 : ℕ) : ℝ) • unitDir (O j₂) A₁ + (N : ℝ) • unitDir (O j₂) A₂ +
            (N : ℝ) • unitDir (O j₂) A₃) = 0 := by
        rw [hb1, hb2, sub_self]
      rw [← this]
      abel
    rcases smul_eq_zero.mp hsub with hcoef | hu0
    · have : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by
        push_cast at hcoef
        linarith
      exact Fin.ext (Nat.cast_injective this)
    · exact absurd hu0 (unitDir_ne_zero (hO1 j₂))
  let B : Finset Plane := Finset.univ.image O
  have hB_card : B.card = m := by
    rw [Finset.card_image_of_injective _ hO_inj, Finset.card_fin]
  have hB_disj : ∀ b ∈ B, b ≠ A₁ ∧ b ≠ A₂ ∧ b ≠ A₃ := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    exact ⟨hO1 j, hO2 j, hO3 j⟩
  let S : Finset Plane := {A₁, A₂, A₃}
  -- Complete bipartite graph K_{3, m} between B and S = {A₁, A₂, A₃}.
  let adj : Plane → Plane → Prop := fun u v => (u ∈ B ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ B)
  -- Symmetric weight function: weight (O j) A₁ = N + j + 1, weight (O j) A₂ = N, weight (O j) A₃ = N.
  let wBS : Plane → Plane → ℕ := fun b a =>
    if h : ∃ j : Fin m, O j = b then
      if a = A₁ then N + (Classical.choose h).1 + 1 else N
    else 1
  let weight : Plane → Plane → ℕ := fun u v =>
    if u ∈ B ∧ v ∈ S then wBS u v
    else if v ∈ B ∧ u ∈ S then wBS v u
    else 1
  have hwBS_val : ∀ j : Fin m, wBS (O j) A₁ = N + j.1 + 1 ∧
      wBS (O j) A₂ = N ∧ wBS (O j) A₃ = N := by
    intro j
    have hexj : ∃ j' : Fin m, O j' = O j := ⟨j, rfl⟩
    have hch : Classical.choose hexj = j := hO_inj (Classical.choose_spec hexj)
    refine ⟨?_, ?_, ?_⟩
    · simp only [wBS, dif_pos hexj, hch, if_true]
    · simp only [wBS, dif_pos hexj, hch, if_neg h12.symm]
    · simp only [wBS, dif_pos hexj, hch, if_neg h13.symm]
  have hA_not_B : A₁ ∉ B ∧ A₂ ∉ B ∧ A₃ ∉ B := by
    refine ⟨fun h => (hB_disj A₁ h).1 rfl,
            fun h => (hB_disj A₂ h).2.1 rfl,
            fun h => (hB_disj A₃ h).2.2 rfl⟩
  have hfilter_B : ∀ b ∈ B, (B ∪ S).filter (adj b) = S := by
    intro b hb
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, adj]
    constructor
    · rintro ⟨_, ⟨_, hvS⟩ | ⟨hbS, _⟩⟩
      · exact hvS
      · exfalso
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hbS
        rcases hbS with rfl | rfl | rfl
        · exact hA_not_B.1 hb
        · exact hA_not_B.2.1 hb
        · exact hA_not_B.2.2 hb
    · intro hvS
      exact ⟨Or.inr hvS, Or.inl ⟨hb, hvS⟩⟩
  have hfilter_S : ∀ a ∈ S, (B ∪ S).filter (adj a) = B := by
    intro a ha
    have ha_not_B : a ∉ B := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hA_not_B.1
      · exact hA_not_B.2.1
      · exact hA_not_B.2.2
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, adj]
    constructor
    · rintro ⟨_, ⟨haB, _⟩ | ⟨_, hvB⟩⟩
      · exact absurd haB ha_not_B
      · exact hvB
    · intro hvB
      exact ⟨Or.inl hvB, Or.inr ⟨ha, hvB⟩⟩
  refine ⟨{
    B := B
    hB_disj := hB_disj
    adj := adj
    adj_symm := by
      intro u v h
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inr ⟨hv, hu⟩
      · exact Or.inl ⟨hv, hu⟩
    adj_irrefl := by
      intro u h
      rcases h with ⟨huB, huS⟩ | ⟨huS, huB⟩ <;>
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
        rcases huS with rfl | rfl | rfl
        · exact hA_not_B.1 huB
        · exact hA_not_B.2.1 huB
        · exact hA_not_B.2.2 huB
    adj_mem := by
      intro u v h
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨Finset.mem_union_left S hu, Finset.mem_union_right B hv⟩
      · exact ⟨Finset.mem_union_right B hu, Finset.mem_union_left S hv⟩
    no_boundary_edges := by
      intro u hu v hv hadj
      rcases hadj with ⟨huB, _⟩ | ⟨_, hvB⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hA_not_B.1 huB
        · exact hA_not_B.2.1 huB
        · exact hA_not_B.2.2 huB
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hA_not_B.1 hvB
        · exact hA_not_B.2.1 hvB
        · exact hA_not_B.2.2 hvB
    weight := weight
    weight_symm := by
      intro u v
      have hBS_disj : ∀ x, ¬ (x ∈ B ∧ x ∈ S) := by
        intro x ⟨hxB, hxS⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl | rfl
        · exact hA_not_B.1 hxB
        · exact hA_not_B.2.1 hxB
        · exact hA_not_B.2.2 hxB
      by_cases huv : u ∈ B ∧ v ∈ S
      · have hvu : ¬ (v ∈ B ∧ u ∈ S) := fun h => hBS_disj u ⟨huv.1, h.2⟩
        simp only [weight, if_pos huv, if_neg hvu]
      · by_cases hvu : v ∈ B ∧ u ∈ S
        · simp only [weight, if_neg huv, if_pos hvu]
        · simp only [weight, if_neg huv, if_neg hvu]
    weight_pos := by
      intro u v hadj
      have hN : 0 < N := Nat.mul_pos (by norm_num) hm_pos
      rcases hadj with ⟨huB, hvS⟩ | ⟨huS, hvB⟩
      · have huv : u ∈ B ∧ v ∈ S := ⟨huB, hvS⟩
        simp only [weight, if_pos huv, wBS]
        split_ifs <;> omega
      · have hu_not_B : ¬ (u ∈ B ∧ v ∈ S) := by
          intro ⟨huB, _⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
          rcases huS with rfl | rfl | rfl
          · exact hA_not_B.1 huB
          · exact hA_not_B.2.1 huB
          · exact hA_not_B.2.2 huB
        have hvu : v ∈ B ∧ u ∈ S := ⟨hvB, huS⟩
        simp only [weight, if_neg hu_not_B, if_pos hvu, wBS]
        split_ifs <;> omega
    deg_ge_three := by
      intro b hb
      dsimp only
      rw [show @Finset.filter Plane (adj b) (Classical.decRel adj b) (B ∪ {A₁, A₂, A₃}) = S by
        convert hfilter_B b hb]
      have hcard : S.card = 3 := by
        simp [S, h12, h23, h13]
      omega
    connected := by
      intro v hv
      have hO0_mem : O ⟨0, hm_pos⟩ ∈ B := Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, rfl⟩
      have hA1_O0 : adj A₁ (O ⟨0, hm_pos⟩) := Or.inr ⟨by simp [S], hO0_mem⟩
      rcases Finset.mem_union.mp hv with hvB | hvS
      · exact Relation.ReflTransGen.single (Or.inr ⟨by simp [S], hvB⟩)
      · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hA1_O0)
          (Relation.ReflTransGen.single (Or.inl ⟨hO0_mem, hvS⟩))
    balanced := by
      intro b hb
      dsimp only
      rw [show @Finset.filter Plane (adj b) (Classical.decRel adj b) (B ∪ {A₁, A₂, A₃}) = S by
        convert hfilter_B b hb]
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      have hS_sum : ∑ v ∈ S, (weight (O j) v : ℝ) • unitDir (O j) v =
          (weight (O j) A₁ : ℝ) • unitDir (O j) A₁ +
          (weight (O j) A₂ : ℝ) • unitDir (O j) A₂ +
          (weight (O j) A₃ : ℝ) • unitDir (O j) A₃ := by
        simp only [S]
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
        abel
      rw [hS_sum]
      have hOjB : O j ∈ B := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      have hw := hwBS_val j
      have hA1S : A₁ ∈ S := by simp [S]
      have hA2S : A₂ ∈ S := by simp [S]
      have hA3S : A₃ ∈ S := by simp [S]
      simp only [weight, if_pos (And.intro hOjB hA1S), if_pos (And.intro hOjB hA2S),
        if_pos (And.intro hOjB hA3S), hw.1, hw.2.1, hw.2.2]
      exact hObal j
    unbalanced := by
      intro a ha
      dsimp only
      rw [show @Finset.filter Plane (adj a) (Classical.decRel adj a) (B ∪ {A₁, A₂, A₃}) = B by
        convert hfilter_S a ha]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.mul_pos (by norm_num) hm_pos)
      have hA1S : A₁ ∈ S := by simp [S]
      have hA2S : A₂ ∈ S := by simp [S]
      have hA3S : A₃ ∈ S := by simp [S]
      rcases hacute with ⟨ha1, ha2, ha3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha
      · -- At A₁: inner product with (A₂ - A₁) is strictly positive
        rw [ha]
        intro h0
        have hin := congrArg (fun z : Plane => @inner ℝ _ _ z (A₂ - A₁)) h0
        rw [inner_zero_left, sum_inner] at hin
        have hpos_sum : 0 < ∑ v ∈ B, @inner ℝ _ _ ((weight A₁ v : ℝ) • unitDir A₁ v) (A₂ - A₁) := by
          apply Finset.sum_pos
          · intro b hb
            rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
            have hOjB : O j ∈ B := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            have hwj := hwBS_val j
            have hwt : weight A₁ (O j) = N + j.1 + 1 := by
              have hnot : ¬ (A₁ ∈ B ∧ O j ∈ S) := fun h => hA_not_B.1 h.1
              simp only [weight, if_neg hnot, if_pos (And.intro hOjB hA1S), hwj.1]
            rw [hwt, unitDir, smul_smul, real_inner_smul_left]
            have hw1r : (0 : ℝ) < (N + j.1 + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
            have hnorm_pos : 0 < ‖O j - A₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hO1 j))
            have hinner_j := balanced_star_inner_pos hw1r hN_pos hN_pos
              (hO1 j) (hO2 j) (hO3 j) h12 ha1 (hObal j)
            exact mul_pos (mul_pos hw1r (inv_pos.mpr hnorm_pos)) hinner_j
          · exact ⟨O ⟨0, hm_pos⟩, Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, rfl⟩⟩
        linarith
      · -- At A₂: inner product with (A₁ - A₂) is strictly positive
        rw [ha]
        intro h0
        have hin := congrArg (fun z : Plane => @inner ℝ _ _ z (A₁ - A₂)) h0
        rw [inner_zero_left, sum_inner] at hin
        have hpos_sum : 0 < ∑ v ∈ B, @inner ℝ _ _ ((weight A₂ v : ℝ) • unitDir A₂ v) (A₁ - A₂) := by
          apply Finset.sum_pos
          · intro b hb
            rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
            have hOjB : O j ∈ B := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            have hwj := hwBS_val j
            have hwt : weight A₂ (O j) = N := by
              have hnot : ¬ (A₂ ∈ B ∧ O j ∈ S) := fun h => hA_not_B.2.1 h.1
              simp only [weight, if_neg hnot, if_pos (And.intro hOjB hA2S), hwj.2.1]
            rw [hwt, unitDir, smul_smul, real_inner_smul_left]
            have hw1r : (0 : ℝ) < (N + j.1 + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
            have hnorm_pos : 0 < ‖O j - A₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hO2 j))
            have hbal' : (N : ℝ) • unitDir (O j) A₂ +
                ((N + j.1 + 1 : ℕ) : ℝ) • unitDir (O j) A₁ +
                (N : ℝ) • unitDir (O j) A₃ = 0 := by
              rw [← hObal j]; abel
            have hinner_j := balanced_star_inner_pos hN_pos hw1r hN_pos
              (hO2 j) (hO1 j) (hO3 j) h12.symm ha2 hbal'
            exact mul_pos (mul_pos hN_pos (inv_pos.mpr hnorm_pos)) hinner_j
          · exact ⟨O ⟨0, hm_pos⟩, Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, rfl⟩⟩
        linarith
      · -- At A₃: inner product with (A₁ - A₃) is strictly positive
        rw [ha]
        intro h0
        have hin := congrArg (fun z : Plane => @inner ℝ _ _ z (A₁ - A₃)) h0
        rw [inner_zero_left, sum_inner] at hin
        have hpos_sum : 0 < ∑ v ∈ B, @inner ℝ _ _ ((weight A₃ v : ℝ) • unitDir A₃ v) (A₁ - A₃) := by
          apply Finset.sum_pos
          · intro b hb
            rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
            have hOjB : O j ∈ B := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            have hwj := hwBS_val j
            have hwt : weight A₃ (O j) = N := by
              have hnot : ¬ (A₃ ∈ B ∧ O j ∈ S) := fun h => hA_not_B.2.2 h.1
              simp only [weight, if_neg hnot, if_pos (And.intro hOjB hA3S), hwj.2.2]
            rw [hwt, unitDir, smul_smul, real_inner_smul_left]
            have hw1r : (0 : ℝ) < (N + j.1 + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
            have hnorm_pos : 0 < ‖O j - A₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hO3 j))
            have hbal' : (N : ℝ) • unitDir (O j) A₃ +
                ((N + j.1 + 1 : ℕ) : ℝ) • unitDir (O j) A₁ +
                (N : ℝ) • unitDir (O j) A₂ = 0 := by
              rw [← hObal j]; abel
            have hinner_j := balanced_star_inner_pos hN_pos hw1r hN_pos
              (hO3 j) (hO1 j) (hO2 j) h13.symm ha3 hbal'
            exact mul_pos (mul_pos hN_pos (inv_pos.mpr hnorm_pos)) hinner_j
          · exact ⟨O ⟨0, hm_pos⟩, Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, rfl⟩⟩
        linarith
  }, by simpa [hB_card] using hkm⟩

/-- **Main Theorem (Disproof of Problem 3.1.3 of arXiv:1904.00483v1):**
The set `Σ ⊆ (ℝ²)³` of triples of points admitting geodesic multinets with `3` unbalanced
vertices and arbitrarily many balanced vertices is **not** a set of Lebesgue measure zero. -/
theorem sigma_not_measure_zero : MeasureTheory.volume SigmaSet ≠ 0 := by
  obtain ⟨⟨A₁, A₂, A₃⟩, hmem⟩ := nonempty_acuteTriangles
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_acuteTriangles (A₁, A₂, A₃) hmem
  have hsub :
      Metric.ball A₁ r ×ˢ (Metric.ball A₂ r ×ˢ Metric.ball A₃ r) ⊆ AcuteTriangles := by
    intro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    rw [Metric.mem_ball] at hx hy hz
    exact max_lt hx (max_lt hy hz)
  have hball_pos : ∀ c : Plane, 0 < MeasureTheory.volume (Metric.ball c r) := by
    intro c
    rw [EuclideanSpace.volume_ball]
    positivity
  have hprod_pos :
      0 < MeasureTheory.volume (Metric.ball A₁ r ×ˢ (Metric.ball A₂ r ×ˢ Metric.ball A₃ r)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (hball_pos A₁).ne'
      (ENNReal.mul_pos (hball_pos A₂).ne' (hball_pos A₃).ne').ne'
  have hle : MeasureTheory.volume (Metric.ball A₁ r ×ˢ (Metric.ball A₂ r ×ˢ Metric.ball A₃ r)) ≤
      MeasureTheory.volume SigmaSet :=
    measure_mono (hsub.trans acute_subset_sigma)
  exact ne_of_gt (lt_of_lt_of_le hprod_pos hle)

end ARXM30053
