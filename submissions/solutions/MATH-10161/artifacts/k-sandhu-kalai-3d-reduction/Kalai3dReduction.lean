import Mathlib

namespace Kalai3dReduction

open scoped BigOperators

/-!
# Combinatorial Reductions and Exact Regimes for Kalai's `3^d` Conjecture (MATH-10161)

We formalize in Lean 4.36.0 + Mathlib v4.36.0:
1. Product and polar-duality operations on non-empty face `f`-vectors (`totalNonemptyFaces_fProd`,
   `totalNonemptyFaces_fDual`, `kalai_prod_closure`, `kalai_dual_closure`).
2. The inductive class of Hanner polytopes (`HannerPolytope`), proving that EVERY Hanner
   `d`-polytope (including all `d`-cubes and `d`-cross-polytopes) has **exact** non-empty face
   count `3 ^ d` (`hanner_totalFaces_eq_three_pow`).
3. Low-dimensional bounds for `d = 1, 2, 3`:
   - `kalai_d3_counterexample`: shows that Euler's formula + `3V, 3F ≤ 2E` + `V, F ≥ 6` even
     alone admits `(V, E, F) = (6, 10, 6)` with total `23 < 27`,
   - `kalai_d3` and `kalai_d3_eq_iff`: adding the central-symmetry exclusion `¬ (V = 6 ∧ F = 6)`
     (6 antipodal vertices force an octahedron `F = 8`; 6 parallel facets force a cube `V = 8`)
     proves `V + E + F + 1 ≥ 27`, with equality iff `(8, 12, 6)` (cube) or `(6, 12, 8)` (octahedron).
4. Stanley's `h`-vector reduction for simplicial (and by duality, simple) centrally symmetric
   `d`-polytopes (`sum_fShiftedFromH_eq`, `sum_choose_mul_two_pow`,
   `kalai_simplicial_of_h_ge_choose`, `kalai_simplicial_eq_iff`).
-/

/-! ## Section 1: Non-Empty Face Count, Product, and Polar Duality -/

def totalNonemptyFaces (d : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (d + 1), f k

def fProd (d₁ d₂ : ℕ) (f₁ f₂ : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1),
    if i ≤ d₁ ∧ k - i ≤ d₂ then f₁ i * f₂ (k - i) else 0

def fDual (d : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < d then f (d - 1 - k) else if k = d then f d else 0

theorem totalNonemptyFaces_fProd (d₁ d₂ : ℕ) (f₁ f₂ : ℕ → ℕ) :
    totalNonemptyFaces (d₁ + d₂) (fProd d₁ d₂ f₁ f₂) =
      totalNonemptyFaces d₁ f₁ * totalNonemptyFaces d₂ f₂ := by
  unfold totalNonemptyFaces fProd
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let S := (Finset.range (d₁ + 1)) ×ˢ (Finset.range (d₂ + 1))
  let T := (Finset.range (d₁ + d₂ + 1)).sigma (fun k => Finset.range (k + 1))
  have hL : ∑ k ∈ Finset.range (d₁ + d₂ + 1),
      ∑ i ∈ Finset.range (k + 1), (if i ≤ d₁ ∧ k - i ≤ d₂ then f₁ i * f₂ (k - i) else 0) =
      ∑ p ∈ T.filter (fun p => p.2 ≤ d₁ ∧ p.1 - p.2 ≤ d₂), f₁ p.2 * f₂ (p.1 - p.2) := by
    rw [Finset.sum_filter, Finset.sum_sigma]
  rw [hL]
  refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [T, S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Prod.mk.injEq] at h
    rcases p₁ with ⟨k₁, i₁⟩
    rcases p₂ with ⟨k₂, i₂⟩
    dsimp at hp₁ hp₂ h
    have hk : k₁ = k₂ := by omega
    have hi : i₁ = i₂ := h.1
    subst hk; subst hi; rfl
  · intro q hq
    simp only [S, Finset.mem_product, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
      omega
    · simp
  · intro p _
    rfl

theorem totalNonemptyFaces_fDual (d : ℕ) (f : ℕ → ℕ) :
    totalNonemptyFaces d (fDual d f) = totalNonemptyFaces d f := by
  unfold totalNonemptyFaces fDual
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte]
  congr 1
  have hlt : ∑ k ∈ Finset.range d, (if k < d then f (d - 1 - k) else if k = d then f d else 0) =
      ∑ k ∈ Finset.range d, f (d - 1 - k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    simp [hk]
  rw [hlt]
  exact Finset.sum_range_reflect f d

theorem kalai_prod_closure (d₁ d₂ : ℕ) (f₁ f₂ : ℕ → ℕ)
    (h₁ : 3 ^ d₁ ≤ totalNonemptyFaces d₁ f₁) (h₂ : 3 ^ d₂ ≤ totalNonemptyFaces d₂ f₂) :
    3 ^ (d₁ + d₂) ≤ totalNonemptyFaces (d₁ + d₂) (fProd d₁ d₂ f₁ f₂) := by
  rw [totalNonemptyFaces_fProd, pow_add]
  exact Nat.mul_le_mul h₁ h₂

theorem kalai_dual_closure (d : ℕ) (f : ℕ → ℕ)
    (h : 3 ^ d ≤ totalNonemptyFaces d f) :
    3 ^ d ≤ totalNonemptyFaces d (fDual d f) := by
  rw [totalNonemptyFaces_fDual]
  exact h

/-! ## Section 2: Hanner Polytopes and Exact `3 ^ d` Attainment -/

inductive HannerPolytope : ℕ → Type
  | segment : HannerPolytope 1
  | prod {d₁ d₂ : ℕ} : HannerPolytope d₁ → HannerPolytope d₂ → HannerPolytope (d₁ + d₂)
  | dual {d : ℕ} : HannerPolytope d → HannerPolytope d

def HannerPolytope.fVec : ∀ {d : ℕ}, HannerPolytope d → (ℕ → ℕ)
  | _, .segment => fun k => if k = 0 then 2 else if k = 1 then 1 else 0
  | _, @HannerPolytope.prod d₁ d₂ P Q => fProd d₁ d₂ P.fVec Q.fVec
  | d, .dual P => fDual d P.fVec

theorem hanner_totalFaces_eq_three_pow {d : ℕ} (P : HannerPolytope d) :
    totalNonemptyFaces d P.fVec = 3 ^ d := by
  induction P with
  | segment =>
    simp [totalNonemptyFaces, HannerPolytope.fVec, Finset.sum_range_succ]
  | prod P Q ihP ihQ =>
    simp only [HannerPolytope.fVec, totalNonemptyFaces_fProd, ihP, ihQ, pow_add]
  | dual P ihP =>
    simp only [HannerPolytope.fVec, totalNonemptyFaces_fDual, ihP]

def cubeHanner : ∀ d : ℕ, HannerPolytope (d + 1)
  | 0 => .segment
  | d + 1 => .prod (cubeHanner d) .segment

def crossHanner (d : ℕ) : HannerPolytope (d + 1) :=
  (cubeHanner d).dual

theorem cubeHanner_totalFaces (d : ℕ) :
    totalNonemptyFaces (d + 1) (cubeHanner d).fVec = 3 ^ (d + 1) :=
  hanner_totalFaces_eq_three_pow (cubeHanner d)

theorem crossHanner_totalFaces (d : ℕ) :
    totalNonemptyFaces (d + 1) (crossHanner d).fVec = 3 ^ (d + 1) :=
  hanner_totalFaces_eq_three_pow (crossHanner d)

/-! ## Section 3: Exact Low-Dimensional Proofs (`d = 1, 2, 3`) -/

theorem kalai_d1 (V : ℕ) (hV : 2 ≤ V) : 3 ^ 1 ≤ V + 1 := by
  omega

theorem kalai_d2 (V E : ℕ) (hVE : V = E) (hV : 4 ≤ V) : 3 ^ 2 ≤ V + E + 1 := by
  norm_num; omega

/-- Pure Euler + degree + evenness `V, F ≥ 6` is NOT enough in `d = 3`:
    `(V, E, F) = (6, 10, 6)` satisfies all those inequalities yet has total `23 < 27`. -/
theorem kalai_d3_counterexample :
    ∃ V E F : ℕ, V + F = E + 2 ∧ 3 * V ≤ 2 * E ∧ 3 * F ≤ 2 * E ∧
      6 ≤ V ∧ 6 ≤ F ∧ Even V ∧ Even F ∧ ¬ 3 ^ 3 ≤ V + E + F + 1 := by
  exact ⟨6, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨3, rfl⟩, ⟨3, rfl⟩, by norm_num⟩

/-- In `d = 3`, adding the central-symmetry exclusion `¬ (V = 6 ∧ F = 6)` (6 centrally symmetric
    vertices force an octahedron with `F = 8`, and 6 centrally symmetric facets force a cube
    with `V = 8`) yields Kalai's bound `V + E + F + 1 ≥ 27`. -/
theorem kalai_d3 (V E F : ℕ) (heuler : V + F = E + 2)
    (h3V : 3 * V ≤ 2 * E) (h3F : 3 * F ≤ 2 * E)
    (hV : 6 ≤ V) (hF : 6 ≤ F) (hVe : Even V) (hFe : Even F)
    (hcs : ¬ (V = 6 ∧ F = 6)) :
    3 ^ 3 ≤ V + E + F + 1 := by
  obtain ⟨v, hv⟩ := hVe
  obtain ⟨f, hf⟩ := hFe
  norm_num
  omega

theorem kalai_d3_eq_iff (V E F : ℕ) (heuler : V + F = E + 2)
    (h3V : 3 * V ≤ 2 * E) (h3F : 3 * F ≤ 2 * E)
    (hV : 6 ≤ V) (hF : 6 ≤ F) (hVe : Even V) (hFe : Even F) :
    V + E + F + 1 = 3 ^ 3 ↔
      (V = 8 ∧ E = 12 ∧ F = 6) ∨ (V = 6 ∧ E = 12 ∧ F = 8) := by
  obtain ⟨v, hv⟩ := hVe
  obtain ⟨f, hf⟩ := hFe
  norm_num
  omega

/-! ## Section 4: Stanley `h`-Vector Reduction for Simplicial & Simple Polytopes -/

/-- Shifted face count `f_{k-1}` expressed from the `h`-vector of a simplicial `d`-polytope. -/
def fShiftedFromH (d : ℕ) (h : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), h i * Nat.choose (d - i) (k - i)

theorem sum_fShiftedFromH_eq (d : ℕ) (h : ℕ → ℕ) :
    ∑ k ∈ Finset.range (d + 1), fShiftedFromH d h k =
      ∑ i ∈ Finset.range (d + 1), h i * 2 ^ (d - i) := by
  unfold fShiftedFromH
  have h1 : ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1), h i * Nat.choose (d - i) (k - i) =
      ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1),
        if i ≤ k then h i * Nat.choose (d - i) (k - i) else 0 := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [← Finset.sum_filter]
  have hbij : ∑ k ∈ (Finset.range (d + 1)).filter (fun k => i ≤ k),
      h i * Nat.choose (d - i) (k - i) =
      ∑ j ∈ Finset.range (d - i + 1), h i * Nat.choose (d - i) j := by
    refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j + i, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro _ _; rfl
  rw [hbij, ← Finset.mul_sum, Nat.sum_range_choose]

theorem sum_choose_mul_two_pow (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), Nat.choose d i * 2 ^ (d - i) = 3 ^ d := by
  have h := add_pow (1 : ℕ) 2 d
  simp only [one_pow, one_mul, Nat.cast_id] at h
  have h3 : (1 + 2 : ℕ) ^ d = 3 ^ d := by norm_num
  rw [h3] at h
  rw [h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem kalai_simplicial_of_h_ge_choose (d : ℕ) (h : ℕ → ℕ)
    (hge : ∀ i ≤ d, Nat.choose d i ≤ h i) :
    3 ^ d ≤ ∑ k ∈ Finset.range (d + 1), fShiftedFromH d h k := by
  rw [sum_fShiftedFromH_eq, ← sum_choose_mul_two_pow d]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact Nat.mul_le_mul_right _ (hge i (by omega))

theorem kalai_simplicial_eq_iff (d : ℕ) (h : ℕ → ℕ)
    (hge : ∀ i ≤ d, Nat.choose d i ≤ h i) :
    (∑ k ∈ Finset.range (d + 1), fShiftedFromH d h k = 3 ^ d) ↔
      ∀ i ≤ d, h i = Nat.choose d i := by
  rw [sum_fShiftedFromH_eq, ← sum_choose_mul_two_pow d]
  constructor
  · intro heq i hi
    have hle : ∀ j ∈ Finset.range (d + 1), Nat.choose d j * 2 ^ (d - j) ≤ h j * 2 ^ (d - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      exact Nat.mul_le_mul_right _ (hge j (by omega))
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp heq.symm
    have hmul := hall i (Finset.mem_range.mpr (by omega))
    have hpos : 0 < 2 ^ (d - i) := pow_pos (by omega) _
    exact (Nat.mul_right_cancel hpos hmul).symm
  · intro hall
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [hall i (by omega)]

end Kalai3dReduction
