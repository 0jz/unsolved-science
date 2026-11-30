import Mathlib

/-!
# MATH-10137: reductions and small cases of the Erdős–Oler conjecture

**This file does not resolve the Erdős–Oler conjecture.** `ErdosOlerConjecture` is stated as a
`Prop` and is never assumed or proved in general.

Reference: N. Oler, *A finite packing problem*, Canad. Math. Bull. 4 (1961),
https://doi.org/10.4153/cmb-1961-018-7

## Setting

`T(s)` is the closed equilateral triangle with vertices `(0, 0)`, `(s, 0)`, `(s/2, √3 s/2)`.
A point packing is a family of `n` points of `T(s)` at pairwise (squared) distance at least `1`.
The conjecture says that `T_k - 1` such points need side at least `k - 1`, where
`T_k = k(k+1)/2`.

## Contents

1. Unit disks contained in `T(L)` with disjoint interiors are equivalent to point packings in
   `T((L - 2√3)/2)` (`unitCirclePacking_iff_pointPacking`, `erdosOlerCircle_iff`).
2. Monotonicity in the number of points and in the side length.
3. The triangular lattice packs `T_k` points in `T(k - 1)` (`triangular_lattice_packing`).
4. Splitting `T(s)` into `m²` triangles of side `s/m` gives: `m² + 1` points need `s ≥ m`
   (`pigeonhole_subtriangle_bound`). This settles `k = 2, 3` of the conjecture and the value for
   `T_4 = 10` points. It does **not** settle `k = 4` of the conjecture (`9` points).
5. Reductions: the conjecture is equivalent to excluding, for every `k ≥ 4`, configurations of
   `T_k - 1` points in `T(k - 1)` with all pairwise distances strictly greater than `1`.

The cases treated here (`k = 2, 3`) are classical; the point of the file is a checked
formalisation, not a new mathematical result.
-/

namespace MATH10137

noncomputable section

/-! ## Definitions -/

/-- Squared Euclidean distance in the plane. -/
def distSq (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- The `k`-th triangular number. -/
def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

/-- Membership in the closed equilateral triangle of side `s` with base `[0, s]` on the x-axis. -/
def InEqTri (s : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.2 ∧ p.2 ≤ Real.sqrt 3 * p.1 ∧ p.2 ≤ Real.sqrt 3 * (s - p.1)

/-- `n` points of `T(s)` at pairwise distance at least `1`. -/
def IsPointPacking (n : ℕ) (s : ℝ) (P : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, InEqTri s (P i)) ∧ (∀ i j, i ≠ j → 1 ≤ distSq (P i) (P j))

/-- There is a packing of `n` points in `T(s)`. -/
def HasPointPacking (n : ℕ) (s : ℝ) : Prop := ∃ P : Fin n → ℝ × ℝ, IsPointPacking n s P

/-- There are `n` points of `T(s)` at pairwise distance strictly greater than `1`. -/
def HasStrictPacking (n : ℕ) (s : ℝ) : Prop :=
  ∃ P : Fin n → ℝ × ℝ, (∀ i, InEqTri s (P i)) ∧ (∀ i j, i ≠ j → 1 < distSq (P i) (P j))

/-- The Erdős–Oler conjecture, point-packing form. Open in general. -/
def ErdosOlerConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ s : ℝ, HasPointPacking (triangular k - 1) s → (k : ℝ) - 1 ≤ s

/-- Oler's bound for triangular numbers of points. It is a theorem in the literature, but it is
**not** proved in this file for general `k`; it only appears as an explicit hypothesis or side of
an equivalence. -/
def OlerTriangularBound : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ s : ℝ, HasPointPacking (triangular k) s → (k : ℝ) - 1 ≤ s

/-- "`T_k - 1` points need the same triangles as `T_k` points". -/
def SameFeasibleSides : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ s : ℝ,
    HasPointPacking (triangular k - 1) s ↔ HasPointPacking (triangular k) s

/-! ## Lattice coordinates -/

lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- Coefficient of the basis vector `(1, 0)`. -/
def coordU (p : ℝ × ℝ) : ℝ := p.1 - p.2 / Real.sqrt 3

/-- Coefficient of the basis vector `(1/2, √3/2)`. -/
def coordV (p : ℝ × ℝ) : ℝ := 2 * p.2 / Real.sqrt 3

/-- The point `u (1, 0) + v (1/2, √3/2)`. -/
def latticePoint (u v : ℝ) : ℝ × ℝ := (u + v / 2, Real.sqrt 3 / 2 * v)

lemma latticePoint_coord (p : ℝ × ℝ) : latticePoint (coordU p) (coordV p) = p := by
  have h := sqrt3_pos.ne'
  unfold latticePoint coordU coordV
  refine Prod.ext ?_ ?_
  · dsimp only
    ring
  · dsimp only
    field_simp

lemma coordU_latticePoint (u v : ℝ) : coordU (latticePoint u v) = u := by
  have h := sqrt3_pos.ne'
  unfold coordU latticePoint
  dsimp only
  field_simp
  ring

lemma coordV_latticePoint (u v : ℝ) : coordV (latticePoint u v) = v := by
  have h := sqrt3_pos.ne'
  unfold coordV latticePoint
  dsimp only
  field_simp

lemma distSq_latticePoint (u v u' v' : ℝ) :
    distSq (latticePoint u v) (latticePoint u' v')
      = (u - u') ^ 2 + (u - u') * (v - v') + (v - v') ^ 2 := by
  unfold distSq latticePoint
  dsimp only
  linear_combination ((v - v') ^ 2 / 4) * sqrt3_sq

lemma distSq_eq_coord (p q : ℝ × ℝ) :
    distSq p q = (coordU p - coordU q) ^ 2
      + (coordU p - coordU q) * (coordV p - coordV q) + (coordV p - coordV q) ^ 2 := by
  have h := distSq_latticePoint (coordU p) (coordV p) (coordU q) (coordV q)
  rwa [latticePoint_coord, latticePoint_coord] at h

/-- In lattice coordinates `T(s)` is the standard simplex of size `s`. -/
lemma inEqTri_iff_coord (s : ℝ) (p : ℝ × ℝ) :
    InEqTri s p ↔ 0 ≤ coordU p ∧ 0 ≤ coordV p ∧ coordU p + coordV p ≤ s := by
  have h := sqrt3_pos
  have h1 : 0 ≤ coordU p ↔ p.2 ≤ Real.sqrt 3 * p.1 := by
    unfold coordU
    rw [sub_nonneg, div_le_iff₀ h, mul_comm]
  have h2 : 0 ≤ coordV p ↔ 0 ≤ p.2 := by
    unfold coordV
    rw [le_div_iff₀ h]
    constructor <;> intro <;> linarith
  have h3 : coordU p + coordV p ≤ s ↔ p.2 ≤ Real.sqrt 3 * (s - p.1) := by
    have e : coordU p + coordV p = p.1 + p.2 / Real.sqrt 3 := by
      unfold coordU coordV
      ring
    rw [e, ← le_sub_iff_add_le', div_le_iff₀ h, mul_comm]
  unfold InEqTri
  rw [h1, h2, h3]
  tauto

/-! ## Diameter of an equilateral triangle -/

/-- Diameter of the simplex of size `r` in the quadratic form `x² + xy + y²`. -/
lemma triangle_form_le {r a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ r)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d ≤ r) :
    (a - c) ^ 2 + (a - c) * (b - d) + (b - d) ^ 2 ≤ r ^ 2 := by
  have key : ∀ x y : ℝ, -r ≤ x → x ≤ r → -r ≤ y → y ≤ r → -r ≤ x + y → x + y ≤ r →
      x ^ 2 + x * y + y ^ 2 ≤ r ^ 2 := by
    intro x y h1 h2 h3 h4 h5 h6
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · have : (x + y) ^ 2 ≤ r ^ 2 := sq_le_sq' h5 h6
      nlinarith [mul_nonneg hx hy]
    · rcases le_total 0 (x + y) with h | h
      · have : x ^ 2 ≤ r ^ 2 := sq_le_sq' h1 h2
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hy h]
      · have : y ^ 2 ≤ r ^ 2 := sq_le_sq' h3 h4
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hx h]
    · rcases le_total 0 (x + y) with h | h
      · have : y ^ 2 ≤ r ^ 2 := sq_le_sq' h3 h4
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hx h]
      · have : x ^ 2 ≤ r ^ 2 := sq_le_sq' h1 h2
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hy h]
    · have : (x + y) ^ 2 ≤ r ^ 2 := sq_le_sq' h5 h6
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hx hy]
  exact key (a - c) (b - d) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

lemma inEqTri_side_nonneg {s : ℝ} {p : ℝ × ℝ} (h : InEqTri s p) : 0 ≤ s := by
  obtain ⟨h1, h2, h3⟩ := (inEqTri_iff_coord s p).mp h
  linarith

/-- Two points of `T(s)` are at distance at most `s`. -/
theorem inEqTri_diam {s : ℝ} {p q : ℝ × ℝ} (hp : InEqTri s p) (hq : InEqTri s q) :
    distSq p q ≤ s ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := (inEqTri_iff_coord s p).mp hp
  obtain ⟨h4, h5, h6⟩ := (inEqTri_iff_coord s q).mp hq
  rw [distSq_eq_coord]
  exact triangle_form_le h1 h2 h3 h4 h5 h6

/-! ## Monotonicity -/

/-- Deleting points preserves a packing. -/
theorem hasPointPacking_mono_n {m n : ℕ} {s : ℝ} (h : m ≤ n) :
    HasPointPacking n s → HasPointPacking m s := by
  rintro ⟨P, hin, hsep⟩
  refine ⟨fun i => P (Fin.castLE h i), fun i => hin _, fun i j hij => hsep _ _ ?_⟩
  intro e
  exact hij (Fin.castLE_injective h e)

/-- Enlarging the triangle preserves a packing. -/
theorem hasPointPacking_mono_s {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    HasPointPacking n s₁ → HasPointPacking n s₂ := by
  rintro ⟨P, hin, hsep⟩
  refine ⟨P, fun i => ?_, hsep⟩
  obtain ⟨h1, h2, h3⟩ := (inEqTri_iff_coord s₁ (P i)).mp (hin i)
  exact (inEqTri_iff_coord s₂ (P i)).mpr ⟨h1, h2, h3.trans h⟩

/-! ## The triangular lattice packing -/

lemma card_rows (k : ℕ) : Fintype.card (Σ j : Fin k, Fin (j.val + 1)) = triangular k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => j + 1)]
  have h : (∑ j ∈ Finset.range k, (j + 1)) * 2 = k * (k + 1) := by
    clear * -
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  unfold triangular
  rw [← h, Nat.mul_div_cancel _ two_pos]

/-- A nonzero vector of the triangular lattice has length at least `1`. -/
lemma int_form_ge_one (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : 1 ≤ x ^ 2 + x * y + y ^ 2 := by
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 := by
    rcases h with h | h
    · nlinarith [mul_self_pos.mpr h, sq_nonneg (x + 2 * y)]
    · nlinarith [mul_self_pos.mpr h, sq_nonneg (2 * x + y)]
  have := Int.add_one_le_of_lt hpos
  linarith

/-- The triangular lattice places `T_k` points in `T(k - 1)`. -/
theorem triangular_lattice_packing (k : ℕ) (_hk : 1 ≤ k) :
    HasPointPacking (triangular k) ((k : ℝ) - 1) := by
  let e := (Fintype.equivFinOfCardEq (card_rows k)).symm
  refine ⟨fun n => latticePoint ((e n).2.val : ℝ) ((k : ℝ) - 1 - ((e n).1.val : ℝ)), ?_, ?_⟩
  · intro n
    have hj : ((e n).1.val : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (e n).1.isLt
    have hi : ((e n).2.val : ℝ) ≤ ((e n).1.val : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (e n).2.isLt
    rw [inEqTri_iff_coord, coordU_latticePoint, coordV_latticePoint]
    exact ⟨Nat.cast_nonneg _, by linarith, by linarith⟩
  · intro a b hab
    have hne : e a ≠ e b := e.injective.ne hab
    dsimp only
    rw [distSq_latticePoint]
    generalize e a = A at hne ⊢
    generalize e b = B at hne ⊢
    obtain ⟨ja, ia⟩ := A
    obtain ⟨jb, ib⟩ := B
    dsimp only
    have hxy : ((ia.val : ℤ) - (ib.val : ℤ)) ≠ 0 ∨ ((jb.val : ℤ) - (ja.val : ℤ)) ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      obtain ⟨hi, hj⟩ := h
      have hj' : ja = jb := Fin.ext (by omega)
      subst hj'
      have hi' : ia = ib := Fin.ext (by omega)
      subst hi'
      exact hne rfl
    have h1 := int_form_ge_one _ _ hxy
    have h2 : (1 : ℝ) ≤ ((ia.val : ℝ) - (ib.val : ℝ)) ^ 2
        + ((ia.val : ℝ) - (ib.val : ℝ)) * ((jb.val : ℝ) - (ja.val : ℝ))
        + ((jb.val : ℝ) - (ja.val : ℝ)) ^ 2 := by
      exact_mod_cast h1
    have e1 : (k : ℝ) - 1 - (ja.val : ℝ) - ((k : ℝ) - 1 - (jb.val : ℝ))
        = (jb.val : ℝ) - (ja.val : ℝ) := by ring
    rw [e1]
    exact h2

/-- `T_k - 1` points always fit in `T(k - 1)`. -/
theorem lattice_packing_sub_one (k : ℕ) (hk : 2 ≤ k) :
    HasPointPacking (triangular k - 1) ((k : ℝ) - 1) :=
  hasPointPacking_mono_n (Nat.sub_le _ _) (triangular_lattice_packing k (by omega))

/-! ## The subdivision / pigeonhole bound -/

/-- Row of the sub-triangle containing the point with normalised coordinate `v`. -/
def rowIdx (m : ℕ) (v : ℝ) : ℕ := min ⌊v⌋₊ (m - 1)

/-- Column of the sub-triangle containing the point with normalised coordinates `(u, v)`. -/
def colIdx (m : ℕ) (u v : ℝ) : ℕ := min ⌊u⌋₊ (m - 1 - rowIdx m v)

/-- A label in `{0, …, m-1}²` for the `m²` sub-triangles: upward triangles get labels with
coordinate sum `< m`, downward triangles get labels with coordinate sum `≥ m`. -/
def cellCode (m : ℕ) (u v : ℝ) : ℕ × ℕ :=
  if (u - colIdx m u v) + (v - rowIdx m v) ≤ 1 then (colIdx m u v, rowIdx m v)
  else (m - 1 - colIdx m u v, m - 1 - rowIdx m v)

lemma cell_bounds {m : ℕ} (hm : 1 ≤ m) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ m) :
    colIdx m u v + rowIdx m v < m ∧
      (colIdx m u v : ℝ) ≤ u ∧ u ≤ colIdx m u v + 1 ∧
      (rowIdx m v : ℝ) ≤ v ∧ v ≤ rowIdx m v + 1 := by
  have hb1 : rowIdx m v ≤ m - 1 := min_le_right _ _
  have ha1 : colIdx m u v ≤ m - 1 - rowIdx m v := min_le_right _ _
  have hbv : (rowIdx m v : ℝ) ≤ v :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hv)
  have hau : (colIdx m u v : ℝ) ≤ u :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hu)
  have hvb : v ≤ rowIdx m v + 1 := by
    rcases le_total ⌊v⌋₊ (m - 1) with h | h
    · have e : rowIdx m v = ⌊v⌋₊ := min_eq_left h
      rw [e]
      exact (Nat.lt_floor_add_one v).le
    · have e : rowIdx m v = m - 1 := min_eq_right h
      rw [e, Nat.cast_sub hm]
      push_cast
      linarith
  have hua : u ≤ colIdx m u v + 1 := by
    rcases le_total ⌊u⌋₊ (m - 1 - rowIdx m v) with h | h
    · have e : colIdx m u v = ⌊u⌋₊ := min_eq_left h
      rw [e]
      exact (Nat.lt_floor_add_one u).le
    · have e : colIdx m u v = m - 1 - rowIdx m v := min_eq_right h
      rw [e, Nat.cast_sub hb1, Nat.cast_sub hm]
      push_cast
      linarith
  exact ⟨by omega, hau, hua, hbv, hvb⟩

lemma cellCode_mem {m : ℕ} (hm : 1 ≤ m) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ m) : cellCode m u v ∈ Finset.range m ×ˢ Finset.range m := by
  have h := (cell_bounds hm hu hv huv).1
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  unfold cellCode
  split_ifs <;> dsimp only <;> omega

/-- Two points with the same label lie in a common unit sub-triangle, so are at distance `≤ 1`. -/
lemma same_cell_close {m : ℕ} (hm : 1 ≤ m) {u v u' v' : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ m)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (huv' : u' + v' ≤ m)
    (h : cellCode m u v = cellCode m u' v') :
    (u - u') ^ 2 + (u - u') * (v - v') + (v - v') ^ 2 ≤ 1 := by
  obtain ⟨hs, ha, ha1, hb, hb1⟩ := cell_bounds hm hu hv huv
  obtain ⟨hs', ha', ha1', hb', hb1'⟩ := cell_bounds hm hu' hv' huv'
  -- a downward triangle can only occur strictly inside the last diagonal
  have down : ∀ (x y : ℝ) (a b : ℕ), x + y ≤ m → ¬ (x - a) + (y - b) ≤ 1 → a + b + 1 < m := by
    intro x y a b hxy hd
    have : ((a + b + 1 : ℕ) : ℝ) < (m : ℝ) := by
      push_cast
      linarith [not_le.mp hd]
    exact_mod_cast this
  unfold cellCode at h
  split_ifs at h with h1 h2 h2
  · obtain ⟨ea, eb⟩ := Prod.mk.injEq .. ▸ h
    rw [← ea] at ha' ha1' h2
    rw [← eb] at hb' hb1' h2
    have := triangle_form_le (r := 1)
      (a := u - colIdx m u v) (b := v - rowIdx m v)
      (c := u' - colIdx m u v) (d := v' - rowIdx m v)
      (by linarith) (by linarith) h1 (by linarith) (by linarith) h2
    ring_nf at this ⊢
    linarith
  · obtain ⟨ea, eb⟩ := Prod.mk.injEq .. ▸ h
    have := down u' v' _ _ huv' h2
    omega
  · obtain ⟨ea, eb⟩ := Prod.mk.injEq .. ▸ h
    have := down u v _ _ huv h1
    omega
  · obtain ⟨ea, eb⟩ := Prod.mk.injEq .. ▸ h
    have ea' : colIdx m u' v' = colIdx m u v := by omega
    have eb' : rowIdx m v' = rowIdx m v := by omega
    rw [ea'] at ha' ha1' h2
    rw [eb'] at hb' hb1' h2
    have := triangle_form_le (r := 1)
      (a := 1 - (u' - colIdx m u v)) (b := 1 - (v' - rowIdx m v))
      (c := 1 - (u - colIdx m u v)) (d := 1 - (v - rowIdx m v))
      (by linarith) (by linarith) (by linarith [not_le.mp h2])
      (by linarith) (by linarith) (by linarith [not_le.mp h1])
    ring_nf at this ⊢
    linarith

/-- `m² + 1` points at pairwise distance `≥ 1` need an equilateral triangle of side `≥ m`
(pigeonhole over the `m²` sub-triangles of side `s / m`). -/
theorem pigeonhole_subtriangle_bound (m : ℕ) (hm : 1 ≤ m) (s : ℝ) :
    HasPointPacking (m ^ 2 + 1) s → (m : ℝ) ≤ s := by
  rintro ⟨P, hin, hsep⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < s := by
    have h0 : 0 ≤ s := inEqTri_side_nonneg (hin 0)
    have h2 : 1 < m ^ 2 + 1 := by
      have : 0 < m ^ 2 := pow_pos hm 2
      omega
    have hne : (⟨0, by omega⟩ : Fin (m ^ 2 + 1)) ≠ ⟨1, h2⟩ := by
      simp [Fin.ext_iff]
    have h1 : 1 ≤ s ^ 2 := le_trans (hsep _ _ hne) (inEqTri_diam (hin _) (hin _))
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = s / m := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ div_pos hs hm0
  have htm : (m : ℝ) * t = s := by
    rw [ht]
    field_simp
  have hcoord : ∀ i, 0 ≤ coordU (P i) / t ∧ 0 ≤ coordV (P i) / t ∧
      coordU (P i) / t + coordV (P i) / t ≤ m := by
    intro i
    obtain ⟨h1, h2, h3⟩ := (inEqTri_iff_coord s (P i)).mp (hin i)
    refine ⟨div_nonneg h1 ht0.le, div_nonneg h2 ht0.le, ?_⟩
    rw [← add_div, div_le_iff₀ ht0, htm]
    exact h3
  have hcard : (Finset.range m ×ˢ Finset.range m).card
      < (Finset.univ : Finset (Fin (m ^ 2 + 1))).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin, sq]
    exact Nat.lt_succ_self _
  obtain ⟨i, -, j, -, hij, hcell⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun i => cellCode m (coordU (P i) / t) (coordV (P i) / t))
      (fun i _ => cellCode_mem hm (hcoord i).1 (hcoord i).2.1 (hcoord i).2.2)
  have hclose := same_cell_close hm (hcoord i).1 (hcoord i).2.1 (hcoord i).2.2
    (hcoord j).1 (hcoord j).2.1 (hcoord j).2.2 hcell
  have hscale : distSq (P i) (P j) = t ^ 2 *
      ((coordU (P i) / t - coordU (P j) / t) ^ 2
        + (coordU (P i) / t - coordU (P j) / t) * (coordV (P i) / t - coordV (P j) / t)
        + (coordV (P i) / t - coordV (P j) / t) ^ 2) := by
    rw [distSq_eq_coord]
    field_simp
  have h1 : 1 ≤ t ^ 2 := by
    calc (1 : ℝ) ≤ distSq (P i) (P j) := hsep i j hij
      _ = _ := hscale
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hclose (sq_nonneg t)
      _ = t ^ 2 := mul_one _
  have h2 : 1 ≤ t := (one_le_sq_iff₀ ht0.le).mp h1
  calc (m : ℝ) = m * 1 := (mul_one _).symm
    _ ≤ m * t := mul_le_mul_of_nonneg_left h2 hm0.le
    _ = s := htm

/-! ## Exact values -/

/-- Exact minimal side `m` for every `n` with `m² + 1 ≤ n ≤ T_{m+1}`.
Such `n` exist only for `m ≤ 3`. -/
theorem exact_side (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (h1 : m ^ 2 + 1 ≤ n)
    (h2 : n ≤ triangular (m + 1)) (s : ℝ) : HasPointPacking n s ↔ (m : ℝ) ≤ s := by
  constructor
  · intro h
    exact pigeonhole_subtriangle_bound m hm s (hasPointPacking_mono_n h1 h)
  · intro h
    have hl := triangular_lattice_packing (m + 1) (by omega)
    have e : ((m + 1 : ℕ) : ℝ) - 1 = m := by
      push_cast
      ring
    rw [e] at hl
    exact hasPointPacking_mono_n h2 (hasPointPacking_mono_s h hl)

/-- `k = 2`: two points need side `≥ 1`. -/
theorem oler_k2 (s : ℝ) (h : HasPointPacking 2 s) : (1 : ℝ) ≤ s := by
  have := pigeonhole_subtriangle_bound 1 le_rfl s (by simpa using h)
  simpa using this

/-- `k = 3`: five points need side `≥ 2`. -/
theorem oler_k3 (s : ℝ) (h : HasPointPacking 5 s) : (2 : ℝ) ≤ s := by
  have := pigeonhole_subtriangle_bound 2 (by norm_num) s (by simpa using h)
  simpa using this

theorem hasPointPacking_two_iff (s : ℝ) : HasPointPacking 2 s ↔ 1 ≤ s := by
  simpa using exact_side 1 le_rfl 2 (by norm_num) (by decide) s

theorem hasPointPacking_three_iff (s : ℝ) : HasPointPacking 3 s ↔ 1 ≤ s := by
  simpa using exact_side 1 le_rfl 3 (by norm_num) (by decide) s

theorem hasPointPacking_five_iff (s : ℝ) : HasPointPacking 5 s ↔ 2 ≤ s := by
  simpa using exact_side 2 (by norm_num) 5 (by norm_num) (by decide) s

theorem hasPointPacking_six_iff (s : ℝ) : HasPointPacking 6 s ↔ 2 ≤ s := by
  simpa using exact_side 2 (by norm_num) 6 (by norm_num) (by decide) s

/-- Ten (`= T_4`) points: exact minimal side `3`. This is not the `k = 4` case of the
conjecture, which concerns nine points. -/
theorem hasPointPacking_ten_iff (s : ℝ) : HasPointPacking 10 s ↔ 3 ≤ s := by
  simpa using exact_side 3 (by norm_num) 10 (by norm_num) (by decide) s

/-- The cases `k = 2` and `k = 3` of the conjecture, with the exact set of feasible sides. -/
theorem erdosOler_le_three (k : ℕ) (hk : 2 ≤ k) (hk3 : k ≤ 3) (s : ℝ) :
    HasPointPacking (triangular k - 1) s ↔ (k : ℝ) - 1 ≤ s := by
  obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
  · have e : triangular 2 - 1 = 2 := by decide
    have e' : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [e, e']
    exact hasPointPacking_two_iff s
  · have e : triangular 3 - 1 = 5 := by decide
    have e' : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    rw [e, e']
    exact hasPointPacking_five_iff s

lemma three_le_triangular (k : ℕ) (hk : 2 ≤ k) : 3 ≤ triangular k := by
  have h : 2 * 3 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
  unfold triangular
  omega

/-- Unconditional (weak, for large `k`) lower bound valid for every `k ≥ 2`. -/
theorem unconditional_lower_bound (k : ℕ) (hk : 2 ≤ k) (s : ℝ)
    (h : HasPointPacking (triangular k - 1) s) :
    (Nat.sqrt (triangular k - 2) : ℝ) ≤ s := by
  have h3 := three_le_triangular k hk
  have hm : 1 ≤ Nat.sqrt (triangular k - 2) := Nat.le_sqrt.mpr (by omega)
  have hsq := Nat.sqrt_le' (triangular k - 2)
  exact pigeonhole_subtriangle_bound _ hm s (hasPointPacking_mono_n (by omega) h)

/-! ## Scaling and the reductions -/

lemma inEqTri_scale {c s : ℝ} {p : ℝ × ℝ} (hc : 0 ≤ c) (h : InEqTri s p) :
    InEqTri (c * s) (c * p.1, c * p.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨mul_nonneg hc h1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h2 hc
    dsimp only
    linarith
  · have := mul_le_mul_of_nonneg_left h3 hc
    dsimp only
    linarith

lemma distSq_scale (c : ℝ) (p q : ℝ × ℝ) :
    distSq (c * p.1, c * p.2) (c * q.1, c * q.2) = c ^ 2 * distSq p q := by
  unfold distSq
  ring

/-- For at least two points: a packing in a triangle smaller than `T(t)` exists iff `T(t)`
contains a configuration with all distances strictly greater than `1`. -/
theorem exists_smaller_packing_iff_strict (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    (∃ s < t, HasPointPacking n s) ↔ HasStrictPacking n t := by
  constructor
  · rintro ⟨s, hst, h⟩
    have hs1 : 1 ≤ s := oler_k2 s (hasPointPacking_mono_n hn h)
    have hs : 0 < s := lt_of_lt_of_le one_pos hs1
    obtain ⟨P, hin, hsep⟩ := h
    have hc : 1 < t / s := (one_lt_div hs).mpr hst
    have hc0 : 0 ≤ t / s := le_trans zero_le_one hc.le
    have hcs : t / s * s = t := by field_simp
    refine ⟨fun i => (t / s * (P i).1, t / s * (P i).2), fun i => ?_, fun i j hij => ?_⟩
    · have := inEqTri_scale hc0 (hin i)
      rwa [hcs] at this
    · dsimp only
      rw [distSq_scale]
      have h1 : 1 < (t / s) ^ 2 := one_lt_pow₀ hc two_ne_zero
      calc (1 : ℝ) < (t / s) ^ 2 := h1
        _ = (t / s) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (t / s) ^ 2 * distSq (P i) (P j) :=
          mul_le_mul_of_nonneg_left (hsep i j hij) (sq_nonneg _)
  · rintro ⟨P, hin, hsep⟩
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hne : (Finset.univ.offDiag : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simpa [Finset.mem_offDiag] using h01⟩
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _
      (fun x : Fin n × Fin n => distSq (P x.1) (P x.2)) hne
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = distSq (P x.1) (P x.2) := ⟨_, rfl⟩
    have hd1 : 1 < d := hd ▸ hsep _ _ (Finset.mem_offDiag.mp hx).2.2
    have hr1 : 1 < Real.sqrt d := by
      rw [Real.lt_sqrt zero_le_one]
      simpa using hd1
    have hr0 : 0 < Real.sqrt d := lt_trans one_pos hr1
    have ht : 0 < t := by
      have h0 : 0 ≤ t := inEqTri_side_nonneg (hin ⟨0, by omega⟩)
      have h1 := lt_of_lt_of_le (hsep _ _ h01) (inEqTri_diam (hin _) (hin _))
      nlinarith
    have hc0 : 0 ≤ (Real.sqrt d)⁻¹ := inv_nonneg.mpr hr0.le
    have hc1 : (Real.sqrt d)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    refine ⟨(Real.sqrt d)⁻¹ * t, ?_,
      fun i => ((Real.sqrt d)⁻¹ * (P i).1, (Real.sqrt d)⁻¹ * (P i).2),
      fun i => inEqTri_scale hc0 (hin i), fun i j hij => ?_⟩
    · calc (Real.sqrt d)⁻¹ * t < 1 * t := mul_lt_mul_of_pos_right hc1 ht
        _ = t := one_mul t
    · dsimp only
      rw [distSq_scale, inv_pow, Real.sq_sqrt (le_trans zero_le_one hd1.le)]
      have hle : d ≤ distSq (P i) (P j) := by
        rw [hd]
        exact hmin (i, j) (by simpa [Finset.mem_offDiag] using hij)
      rw [inv_mul_eq_div, one_le_div (lt_trans one_pos hd1)]
      exact hle

/-- The conjecture says exactly that `k - 1` is the minimal side for `T_k - 1` points. -/
theorem erdosOler_iff_isLeast :
    ErdosOlerConjecture ↔
      ∀ k : ℕ, 2 ≤ k →
        IsLeast {s : ℝ | HasPointPacking (triangular k - 1) s} ((k : ℝ) - 1) := by
  constructor
  · intro h k hk
    exact ⟨lattice_packing_sub_one k hk, fun s hs => h k hk s hs⟩
  · intro h k hk s hs
    exact (h k hk).2 hs

/-- It suffices (and is necessary) to exclude packings in smaller triangles for `k ≥ 4`. -/
theorem erdosOler_iff_no_smaller_packing_from_four :
    ErdosOlerConjecture ↔
      ∀ k : ℕ, 4 ≤ k → ∀ s : ℝ, s < (k : ℝ) - 1 → ¬ HasPointPacking (triangular k - 1) s := by
  constructor
  · intro h k hk s hs hp
    exact not_le.mpr hs (h k (by omega) s hp)
  · intro h k hk s hp
    rcases le_or_gt k 3 with h3 | h4
    · exact (erdosOler_le_three k hk h3 s).mp hp
    · exact le_of_not_gt fun hs => h k h4 s hs hp

/-- **Main reduction.** `T_k - 1` points always fit in `T(k - 1)`, and the conjecture is
equivalent to the non-existence, for each `k ≥ 4`, of `T_k - 1` points in `T(k - 1)` with all
pairwise distances strictly greater than `1`. -/
theorem erdosOler_iff_no_strict_packing :
    (∀ k : ℕ, 2 ≤ k → HasPointPacking (triangular k - 1) ((k : ℝ) - 1)) ∧
      (ErdosOlerConjecture ↔
        ∀ k : ℕ, 4 ≤ k → ¬ HasStrictPacking (triangular k - 1) ((k : ℝ) - 1)) := by
  refine ⟨lattice_packing_sub_one, ?_⟩
  have hn : ∀ k : ℕ, 4 ≤ k → 2 ≤ triangular k - 1 := by
    intro k hk
    have := three_le_triangular k (by omega)
    omega
  rw [erdosOler_iff_no_smaller_packing_from_four]
  constructor
  · intro h k hk hstrict
    obtain ⟨s, hs, hp⟩ := (exists_smaller_packing_iff_strict _ (hn k hk) _).mpr hstrict
    exact h k hk s hs hp
  · intro h k hk s hs hp
    exact h k hk ((exists_smaller_packing_iff_strict _ (hn k hk) _).mp ⟨s, hs, hp⟩)

/-- The conjecture splits into Oler's triangular-number bound and the "same size" statement. -/
theorem erdosOler_iff_olerBound_and_sameSides :
    ErdosOlerConjecture ↔ OlerTriangularBound ∧ SameFeasibleSides := by
  constructor
  · intro h
    refine ⟨fun k hk s hs => h k hk s (hasPointPacking_mono_n (Nat.sub_le _ _) hs),
      fun k hk s => ⟨fun hs => ?_, hasPointPacking_mono_n (Nat.sub_le _ _)⟩⟩
    exact hasPointPacking_mono_s (h k hk s hs) (triangular_lattice_packing k (by omega))
  · rintro ⟨hO, hS⟩ k hk s hs
    exact hO k hk s ((hS k hk s).mp hs)

/-! ## Unit circles in an equilateral triangle -/

/-- The closed unit disk centred at `c` is contained in `T(L)`. -/
def UnitDiskInTri (L : ℝ) (c : ℝ × ℝ) : Prop := ∀ q, distSq c q ≤ 1 → InEqTri L q

/-- The open unit disks centred at `c` and `d` are disjoint. -/
def OpenUnitDisksDisjoint (c d : ℝ × ℝ) : Prop := ∀ q, ¬ (distSq c q < 1 ∧ distSq d q < 1)

/-- A packing of `n` unit circles in `T(L)`, given by the centres. -/
def IsUnitCirclePacking (n : ℕ) (L : ℝ) (C : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, UnitDiskInTri L (C i)) ∧ (∀ i j, i ≠ j → OpenUnitDisksDisjoint (C i) (C j))

/-- There is a packing of `n` unit circles in `T(L)`. -/
def HasUnitCirclePacking (n : ℕ) (L : ℝ) : Prop :=
  ∃ C : Fin n → ℝ × ℝ, IsUnitCirclePacking n L C

/-- The conjecture in its unit-circle form. Open in general. -/
def ErdosOlerCircleConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ L : ℝ, HasUnitCirclePacking (triangular k - 1) L →
    2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3 ≤ L

/-- A unit disk lies in `T(L)` iff its centre has distance `≥ 1` from the three side lines. -/
lemma unitDiskInTri_iff (L : ℝ) (c : ℝ × ℝ) :
    UnitDiskInTri L c ↔
      1 ≤ c.2 ∧ c.2 + 2 ≤ Real.sqrt 3 * c.1 ∧ c.2 + 2 ≤ Real.sqrt 3 * (L - c.1) := by
  have h3 := sqrt3_sq
  constructor
  · intro h
    have h1 := h (c.1, c.2 - 1) (le_of_eq (by unfold distSq; dsimp only; ring))
    have h2 := h (c.1 - Real.sqrt 3 / 2, c.2 + 1 / 2)
      (le_of_eq (by unfold distSq; dsimp only; linear_combination (1 / 4 : ℝ) * sqrt3_sq))
    have h4 := h (c.1 + Real.sqrt 3 / 2, c.2 + 1 / 2)
      (le_of_eq (by unfold distSq; dsimp only; linear_combination (1 / 4 : ℝ) * sqrt3_sq))
    have a := h1.1
    have b := h2.2.1
    have d := h4.2.2
    dsimp only at a b d
    exact ⟨by linarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h4⟩ q hq
    unfold distSq at hq
    have hv : -1 ≤ q.2 - c.2 := by nlinarith [sq_nonneg (c.1 - q.1)]
    have hl : (Real.sqrt 3 * (q.1 - c.1) - (q.2 - c.2)) ^ 2 ≤ 2 ^ 2 := by
      have e : (Real.sqrt 3 * (q.1 - c.1) - (q.2 - c.2)) ^ 2
          + ((q.1 - c.1) + Real.sqrt 3 * (q.2 - c.2)) ^ 2
          = 4 * ((c.1 - q.1) ^ 2 + (c.2 - q.2) ^ 2) := by
        linear_combination ((q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2) * h3
      nlinarith [sq_nonneg ((q.1 - c.1) + Real.sqrt 3 * (q.2 - c.2))]
    have hr : (Real.sqrt 3 * (q.1 - c.1) + (q.2 - c.2)) ^ 2 ≤ 2 ^ 2 := by
      have e : (Real.sqrt 3 * (q.1 - c.1) + (q.2 - c.2)) ^ 2
          + ((q.1 - c.1) - Real.sqrt 3 * (q.2 - c.2)) ^ 2
          = 4 * ((c.1 - q.1) ^ 2 + (c.2 - q.2) ^ 2) := by
        linear_combination ((q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2) * h3
      nlinarith [sq_nonneg ((q.1 - c.1) - Real.sqrt 3 * (q.2 - c.2))]
    have hl' := (abs_le_of_sq_le_sq' hl (by norm_num)).1
    have hr' := (abs_le_of_sq_le_sq' hr (by norm_num)).2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Open unit disks are disjoint iff the centres are at distance `≥ 2`. -/
lemma openUnitDisksDisjoint_iff (c d : ℝ × ℝ) :
    OpenUnitDisksDisjoint c d ↔ 4 ≤ distSq c d := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    apply h ((c.1 + d.1) / 2, (c.2 + d.2) / 2)
    have e1 : distSq c ((c.1 + d.1) / 2, (c.2 + d.2) / 2) = distSq c d / 4 := by
      unfold distSq
      ring
    have e2 : distSq d ((c.1 + d.1) / 2, (c.2 + d.2) / 2) = distSq c d / 4 := by
      unfold distSq
      ring
    rw [e1, e2]
    exact ⟨by linarith, by linarith⟩
  · rintro h q ⟨h1, h2⟩
    have : distSq c d ≤ 2 * (distSq c q + distSq d q) := by
      unfold distSq
      nlinarith [sq_nonneg (c.1 + d.1 - 2 * q.1), sq_nonneg (c.2 + d.2 - 2 * q.2)]
    linarith

/-- Map from circle centres in `T(L)` to points of `T((L - 2√3)/2)`. -/
def toPoint (c : ℝ × ℝ) : ℝ × ℝ := ((c.1 - Real.sqrt 3) / 2, (c.2 - 1) / 2)

/-- Inverse of `toPoint`. -/
def toCenter (p : ℝ × ℝ) : ℝ × ℝ := (2 * p.1 + Real.sqrt 3, 2 * p.2 + 1)

lemma toPoint_toCenter (p : ℝ × ℝ) : toPoint (toCenter p) = p := by
  unfold toPoint toCenter
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

lemma distSq_toPoint (c d : ℝ × ℝ) : distSq (toPoint c) (toPoint d) = distSq c d / 4 := by
  unfold distSq toPoint
  ring

lemma unitDiskInTri_iff_inEqTri (L : ℝ) (c : ℝ × ℝ) :
    UnitDiskInTri L c ↔ InEqTri ((L - 2 * Real.sqrt 3) / 2) (toPoint c) := by
  have e1 : Real.sqrt 3 * ((c.1 - Real.sqrt 3) / 2) = (Real.sqrt 3 * c.1 - 3) / 2 := by
    linear_combination (-1 / 2 : ℝ) * sqrt3_sq
  have e2 : Real.sqrt 3 * ((L - 2 * Real.sqrt 3) / 2 - (c.1 - Real.sqrt 3) / 2)
      = (Real.sqrt 3 * (L - c.1) - 3) / 2 := by
    linear_combination (-1 / 2 : ℝ) * sqrt3_sq
  rw [unitDiskInTri_iff]
  unfold InEqTri toPoint
  dsimp only
  rw [e1, e2]
  constructor <;> rintro ⟨a, b, d⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem isUnitCirclePacking_iff (n : ℕ) (L : ℝ) (C : Fin n → ℝ × ℝ) :
    IsUnitCirclePacking n L C ↔
      IsPointPacking n ((L - 2 * Real.sqrt 3) / 2) (fun i => toPoint (C i)) := by
  unfold IsUnitCirclePacking IsPointPacking
  refine and_congr (forall_congr' fun i => unitDiskInTri_iff_inEqTri L (C i))
    (forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_)
  rw [openUnitDisksDisjoint_iff, distSq_toPoint]
  constructor <;> intro h <;> linarith

/-- **Radius-shifting equivalence** between unit-circle packings and point packings. -/
theorem unitCirclePacking_iff_pointPacking (n : ℕ) (L : ℝ) :
    HasUnitCirclePacking n L ↔ HasPointPacking n ((L - 2 * Real.sqrt 3) / 2) := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨_, (isUnitCirclePacking_iff n L C).mp hC⟩
  · rintro ⟨P, hP⟩
    refine ⟨fun i => toCenter (P i), (isUnitCirclePacking_iff n L _).mpr ?_⟩
    simpa only [toPoint_toCenter] using hP

/-- The unit-circle and point-packing forms of the conjecture are equivalent. -/
theorem erdosOlerCircle_iff : ErdosOlerCircleConjecture ↔ ErdosOlerConjecture := by
  constructor
  · intro h k hk s hs
    have e : (2 * s + 2 * Real.sqrt 3 - 2 * Real.sqrt 3) / 2 = s := by ring
    have hc : HasUnitCirclePacking (triangular k - 1) (2 * s + 2 * Real.sqrt 3) := by
      rw [unitCirclePacking_iff_pointPacking, e]
      exact hs
    have := h k hk _ hc
    linarith
  · intro h k hk L hL
    have := h k hk _ ((unitCirclePacking_iff_pointPacking _ L).mp hL)
    linarith

/-- The cases `k = 2, 3` for unit circles. -/
theorem erdosOlerCircle_le_three (k : ℕ) (hk : 2 ≤ k) (hk3 : k ≤ 3) (L : ℝ) :
    HasUnitCirclePacking (triangular k - 1) L ↔
      2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3 ≤ L := by
  rw [unitCirclePacking_iff_pointPacking, erdosOler_le_three k hk hk3]
  constructor <;> intro h <;> linarith

end

end MATH10137
