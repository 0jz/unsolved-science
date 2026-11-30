import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Counterexample to Problem 2.1 of arXiv:2003.11441v1 (published as
Problem 3.1). The coordinates of the ambient space are ordered x, y, z. -/

open Filter Set MeasureTheory
open scoped Topology Matrix ContDiff
noncomputable section

namespace LevelSurface

abbrev Point := Fin 3 → ℝ

private theorem hasDerivAt_positivePow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ (n + 2))
      ((n + 2 : ℕ) * max x 0 ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : (fun t : ℝ => max t 0 ^ (n + 2)) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds hx] with t ht
      simp [max_eq_right ht.le]
    simpa [max_eq_right hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · have hleft : HasDerivWithinAt (fun t : ℝ => max t 0 ^ (n + 2)) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun t ht => by simp [max_eq_right (show t ≤ 0 from ht)]) (by simp)
    have hpow : HasDerivAt (fun t : ℝ => t ^ (n + 2)) 0 0 := by
      simpa using (hasDerivAt_pow (𝕜 := ℝ) (n + 2) (0 : ℝ))
    have hright : HasDerivWithinAt (fun t : ℝ => max t 0 ^ (n + 2)) 0 (Ici 0) 0 :=
      hpow.hasDerivWithinAt.congr (fun t ht => by rw [max_eq_left ht]) (by simp)
    have hunion : Iic (0 : ℝ) ∪ Ici 0 = univ := by
      ext t
      simp
    simpa [hunion, hasDerivWithinAt_univ] using hleft.union hright
  · have heq : (fun t : ℝ => max t 0 ^ (n + 2)) =ᶠ[𝓝 x] (fun t => t ^ (n + 2)) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [max_eq_left ht.le]
    simpa [max_eq_left hx.le] using
      (hasDerivAt_pow (𝕜 := ℝ) (n + 2) x).congr_of_eventuallyEq heq

/-- The second finite difference of the positive-part power. -/
def hinge (n : ℕ) (x : ℝ) : ℝ :=
  max x 0 ^ n - 2 * max (x - 1) 0 ^ n + max (x - 2) 0 ^ n

private theorem hinge_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (hinge (n + 2)) ((n + 2 : ℕ) * hinge (n + 1) x) x := by
  have hshift (c : ℝ) : HasDerivAt (fun t : ℝ => max (t - c) 0 ^ (n + 2))
      ((n + 2 : ℕ) * max (x - c) 0 ^ (n + 1)) x := by
    simpa only [mul_one, Function.comp_def, id_eq] using
      (hasDerivAt_positivePow n (x - c)).comp x ((hasDerivAt_id x).sub_const c)
  unfold hinge
  convert ((hasDerivAt_positivePow n x).sub ((hshift 1).const_mul 2)).add (hshift 2)
    using 1; ring

private theorem hinge_continuous (n : ℕ) : Continuous (hinge n) := by
  unfold hinge
  fun_prop

private theorem hinge_one_bounds (x : ℝ) : 0 ≤ hinge 1 x ∧ hinge 1 x ≤ 1 := by
  unfold hinge
  by_cases hx0 : x ≤ 0
  · simp [max_eq_right hx0, max_eq_right (show x - 1 ≤ 0 by linarith),
      max_eq_right (show x - 2 ≤ 0 by linarith)]
  have hx : 0 ≤ x := le_of_lt (lt_of_not_ge hx0)
  by_cases hx1 : x ≤ 1
  · simp [max_eq_right (show x - 2 ≤ 0 by linarith), hx, hx1]
  have hx1' : 0 ≤ x - 1 := by linarith
  by_cases hx2 : x ≤ 2
  · simp [max_eq_left hx, max_eq_left hx1', max_eq_right (show x - 2 ≤ 0 by linarith)]
    constructor <;> linarith
  · simp [max_eq_left hx, max_eq_left hx1', max_eq_left (show 0 ≤ x - 2 by linarith)]
    constructor <;> linarith

private theorem hinge_two_bounds (x : ℝ) : 0 ≤ hinge 2 x ∧ hinge 2 x ≤ 2 := by
  unfold hinge
  by_cases hx0 : x ≤ 0
  · simp [max_eq_right hx0, max_eq_right (show x - 1 ≤ 0 by linarith),
      max_eq_right (show x - 2 ≤ 0 by linarith)]
  have hx : 0 ≤ x := le_of_lt (lt_of_not_ge hx0)
  by_cases hx1 : x ≤ 1
  · simp [max_eq_left hx, max_eq_right (show x - 1 ≤ 0 by linarith),
      max_eq_right (show x - 2 ≤ 0 by linarith)]
    exact ⟨sq_nonneg x, (pow_le_one₀ hx hx1).trans (by norm_num : (1 : ℝ) ≤ 2)⟩
  have hx1' : 0 ≤ x - 1 := by linarith
  by_cases hx2 : x ≤ 2
  · simp [max_eq_left hx, max_eq_left hx1', max_eq_right (show x - 2 ≤ 0 by linarith)]
    have hc : (2 - x) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    constructor <;> nlinarith [sq_nonneg (2 - x)]
  · simp [max_eq_left hx, max_eq_left hx1', max_eq_left (show 0 ≤ x - 2 by linarith)]
    constructor <;> nlinarith

def profile (x : ℝ) : ℝ := hinge 4 x / 24

def coupling (x : ℝ) : ℝ := -(hinge 2 x) / 4

private theorem profile_derivative (x : ℝ) :
    HasDerivAt profile (hinge 3 x / 6) x := by
  unfold profile
  have h := (hinge_derivative 2 x).div_const 24
  norm_num at h
  convert h using 1; ring

private theorem profile_first_derivative (x : ℝ) :
    HasDerivAt (fun t => hinge 3 t / 6) (-2 * coupling x) x := by
  unfold coupling
  have h := (hinge_derivative 1 x).div_const 6
  norm_num at h
  convert h using 1; ring

private theorem coupling_derivative (x : ℝ) :
    HasDerivAt coupling (-(hinge 1 x) / 2) x := by
  unfold coupling
  have h := ((hinge_derivative 0 x).neg).div_const 4
  norm_num at h
  convert h using 1; ring

private theorem profile_C1 : ContDiff ℝ 1 profile := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (profile_derivative x).differentiableAt, ?_⟩
  rw [show deriv profile = _ from funext fun x => (profile_derivative x).deriv]
  exact (hinge_continuous 3).div_const 6

private theorem coupling_C1 : ContDiff ℝ 1 coupling := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (coupling_derivative x).differentiableAt, ?_⟩
  rw [show deriv coupling = _ from funext fun x => (coupling_derivative x).deriv]
  exact (hinge_continuous 1).neg.div_const 2

private theorem coupling_lipschitz : LipschitzWith (1 / 2) coupling := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (coupling_derivative x).differentiableAt) ?_
  intro x
  rw [(coupling_derivative x).deriv, ← NNReal.coe_le_coe]
  simp only [coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.norm_eq_abs,
    abs_div, abs_neg, abs_of_nonneg (hinge_one_bounds x).1, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact div_le_div_of_nonneg_right (hinge_one_bounds x).2 (by norm_num)

def A (p : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, coupling (p 0); 0, coupling (p 0), 1]

def u (p : Point) : ℝ := p 2

def v (p : Point) : ℝ := p 1 * p 2 + profile (p 0)

/-- Ordinary coordinate partials, evaluated at the point whose coordinate is varied. -/
def partialDeriv (f : Point → ℝ) (i : Fin 3) (p : Point) : ℝ :=
  deriv (fun t : ℝ => f (Function.update p i t)) (p i)

def flux (B : Point → Matrix (Fin 3) (Fin 3) ℝ) (f : Point → ℝ) (p : Point) : Point :=
  (B p).mulVec (fun i => partialDeriv f i p)

def div (F : Point → Point) (p : Point) : ℝ :=
  ∑ i, partialDeriv (fun q => F q i) i p

theorem A_symmetric (p : Point) : (A p).transpose = A p := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise estimate in the coordinate maximum norm, hence Lipschitz in Euclidean norms. -/
theorem A_lipschitz (p q : Point) (i j : Fin 3) :
    |A p i j - A q i j| ≤ (1 / 2) * ‖p - q‖ := by
  have heval : |p 0 - q 0| ≤ ‖p - q‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (p - q) (0 : Fin 3)
  have hb := coupling_lipschitz.dist_le_mul (p 0) (q 0)
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hb
  have h := hb.trans (mul_le_mul_of_nonneg_left heval (by norm_num : 0 ≤ (1 / 2 : ℝ)))
  fin_cases i <;> fin_cases j <;> simp [A] <;> simpa using h

theorem A_elliptic (p ξ : Point) :
    (1 / 2) * (∑ i, ξ i ^ 2) ≤ ∑ i, ξ i * (A p).mulVec ξ i ∧
    (∑ i, ξ i * (A p).mulVec ξ i) ≤ 2 * (∑ i, ξ i ^ 2) := by
  have hb := hinge_two_bounds (p 0)
  have hcoef : |coupling (p 0)| ≤ 1 / 2 := by
    rw [coupling, abs_div, abs_neg, abs_of_nonneg hb.1]
    norm_num
    linarith [hb.2]
  have hcross : |2 * coupling (p 0) * (ξ 1 * ξ 2)| ≤ (ξ 1 ^ 2 + ξ 2 ^ 2) / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_mul]
    calc
      2 * |coupling (p 0)| * (|ξ 1| * |ξ 2|) ≤ 2 * (1 / 2) * (|ξ 1| * |ξ 2|) := by gcongr
      _ ≤ (ξ 1 ^ 2 + ξ 2 ^ 2) / 2 := by nlinarith [sq_nonneg (|ξ 1| - |ξ 2|),
        (sq_abs (ξ 1)), (sq_abs (ξ 2))]
  have h := abs_le.mp hcross
  simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct, A]
  constructor <;> nlinarith [h.1, h.2, sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]

private theorem profile_first_C1 : ContDiff ℝ 1 (fun x => hinge 3 x / 6) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (profile_first_derivative x).differentiableAt, ?_⟩
  rw [show deriv (fun x => hinge 3 x / 6) = _ from
    funext fun x => (profile_first_derivative x).deriv]
  exact continuous_const.mul coupling_C1.continuous

private theorem partials_u (p : Point) :
    (fun i => partialDeriv u i p) = ![0, 0, 1] := by
  ext i
  fin_cases i <;> norm_num [partialDeriv, u, Function.update]

private theorem partials_v (p : Point) :
    (fun i => partialDeriv v i p) = ![hinge 3 (p 0) / 6, p 2, p 1] := by
  ext i
  fin_cases i <;> norm_num [partialDeriv, v, Function.update, deriv_mul_const,
    deriv_const_mul, deriv_add_const]
  exact (profile_derivative (p 0)).deriv

private theorem flux_u (p : Point) : flux A u p = ![0, coupling (p 0), 1] := by
  rw [flux, partials_u]
  ext i
  fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem flux_v (p : Point) :
    flux A v p =
      ![hinge 3 (p 0) / 6, p 2 + coupling (p 0) * p 1, coupling (p 0) * p 2 + p 1] := by
  rw [flux, partials_v]
  ext i
  fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- A classical solution with a continuously differentiable flux. -/
def IsSolution (B : Point → Matrix (Fin 3) (Fin 3) ℝ) (f : Point → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ContDiff ℝ 1 (flux B f) ∧ ∀ p, div (flux B f) p = 0

theorem u_solves : IsSolution A u := by
  have hcoord (i : Fin 3) : ContDiff ℝ 1 (fun p : Point => p i) := contDiff_apply ℝ _ i
  refine ⟨hcoord 2, ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp only [flux_u]
    · exact contDiff_const
    · exact coupling_C1.comp (hcoord 0)
    · exact contDiff_const
  · intro p
    simp [div, Fin.sum_univ_three, partialDeriv, flux_u, Function.update]

theorem v_solves : IsSolution A v := by
  have hcoord (i : Fin 3) : ContDiff ℝ 1 (fun p : Point => p i) := contDiff_apply ℝ _ i
  have hb := coupling_C1.comp (hcoord 0)
  refine ⟨((hcoord 1).mul (hcoord 2)).add (profile_C1.comp (hcoord 0)), ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp only [flux_v]
    · exact profile_first_C1.comp (hcoord 0)
    · exact (hcoord 2).add (hb.mul (hcoord 1))
    · exact (hb.mul (hcoord 2)).add (hcoord 1)
  · intro p
    simp [div, Fin.sum_univ_three, partialDeriv, flux_v, Function.update, deriv_add_const,
      deriv_const_add, (profile_first_derivative (p 0)).deriv]
    ring

private theorem partialDeriv_eq_fderiv {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (i : Fin 3) :
    partialDeriv f i p = fderiv ℝ f p (Pi.single i 1) := by
  let line : ℝ → Point :=
    (fun _ => p) + fun t => (t - p i) • (Pi.single i 1 : Point)
  have hline : HasDerivAt line (Pi.single i 1 : Point) (p i) := by
    simpa only [line, zero_add, one_smul, id_eq] using (hasDerivAt_const (p i) p).add
      (((hasDerivAt_id (p i)).sub_const (p i)).smul_const (Pi.single i 1 : Point))
  have hupdate (t : ℝ) : line t = Function.update p i t := by
    ext j
    by_cases h : j = i
    · subst j
      simp [line]
    · simp [line, Pi.single_eq_of_ne h, Function.update_of_ne h]
  have hval : p = line (p i) := by simp [hupdate]
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq (p i) hline hval
  simpa [partialDeriv, Function.comp_def, hupdate] using hcomp.deriv

/-- Distributional form of the same PDE, for every compactly supported C¹ test function. -/
theorem IsSolution.weak {B : Point → Matrix (Fin 3) (Fin 3) ℝ} {f : Point → ℝ}
    (hf : IsSolution B f) (test : Point → ℝ) (ht : ContDiff ℝ 1 test)
    (hs : HasCompactSupport test) :
    (∫ p : Point, ∑ i, flux B f p i * partialDeriv test i p) = 0 := by
  have hflux (i : Fin 3) : ContDiff ℝ 1 (fun p => flux B f p i) :=
    contDiff_pi.mp hf.2.1 i
  have hpart {g : Point → ℝ} (hg : ContDiff ℝ 1 g) (i : Fin 3) :
      partialDeriv g i = fun p => fderiv ℝ g p (Pi.single i 1) :=
    funext fun p => partialDeriv_eq_fderiv (hg.differentiable (by norm_num) p) i
  have hr (i : Fin 3) : Integrable (fun p => flux B f p i * partialDeriv test i p) := by
    rw [hpart ht]
    exact Continuous.integrable_of_hasCompactSupport
      ((hflux i).continuous.mul ((ht.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (hs.fderiv_apply ℝ (Pi.single i 1)).mul_left
  have hl (i : Fin 3) : Integrable (fun p => partialDeriv (fun q => flux B f q i) i p * test p) := by
    rw [hpart (hflux i)]
    exact Continuous.integrable_of_hasCompactSupport
      ((((hflux i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul ht.continuous)
      hs.mul_left
  have hip (i : Fin 3) :
      (∫ p, flux B f p i * partialDeriv test i p) =
        -(∫ p, partialDeriv (fun q => flux B f q i) i p * test p) := by
    rw [hpart ht, hpart (hflux i)]
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
    · simpa only [hpart (hflux i)] using hl i
    · simpa only [hpart ht] using hr i
    · exact ((hflux i).continuous.mul ht.continuous).integrable_of_hasCompactSupport hs.mul_left
    · exact fun p _ => (hflux i).differentiable (by norm_num) p
    · exact fun p _ => ht.differentiable (by norm_num) p
  calc
    (∫ p : Point, ∑ i, flux B f p i * partialDeriv test i p) =
        ∑ i, ∫ p, flux B f p i * partialDeriv test i p := by
      simpa only [Finset.sum_apply] using integral_finsetSum Finset.univ (fun i _ => hr i)
    _ = -(∑ i, ∫ p, partialDeriv (fun q => flux B f q i) i p * test p) := by
      simp_rw [hip, Finset.sum_neg_distrib]
    _ = -(∫ p, ∑ i, partialDeriv (fun q => flux B f q i) i p * test p) := by
      congr 1
      symm
      simpa only [Finset.sum_apply] using integral_finsetSum Finset.univ (fun i _ => hl i)
    _ = 0 := by
      simp only [← Finset.sum_mul]
      change -(∫ p, div (flux B f) p * test p) = 0
      simp [hf.2.2]

def S : Set Point := {p | p 2 = 0}

def Sigma : Set Point := {p | p ∈ S ∧ p 0 < 0}

def planeParam (xy : ℝ × ℝ) : Point := ![xy.1, xy.2, 0]

theorem planeParam_smooth : ContDiff ℝ ∞ planeParam := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd
  · exact contDiff_const

/-- The ambient projection is a smooth left inverse of the plane parametrization. -/
theorem planeParam_smooth_leftInverse :
    ContDiff ℝ ∞ (fun p : Point => (p 0, p 1)) ∧
    Function.LeftInverse (fun p : Point => (p 0, p 1)) planeParam :=
  ⟨(contDiff_apply ℝ _ 0).prodMk (contDiff_apply ℝ _ 1), fun _ => rfl⟩

theorem planeParam_embedding : Topology.IsEmbedding planeParam :=
  planeParam_smooth_leftInverse.2.isEmbedding
    planeParam_smooth_leftInverse.1.continuous planeParam_smooth.continuous

theorem planeParam_range : range planeParam = S := by
  ext p
  constructor
  · rintro ⟨xy, rfl⟩
    rfl
  · intro hp
    change p 2 = 0 at hp
    refine ⟨(p 0, p 1), ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hp.symm

theorem S_connected : IsConnected S := by
  rw [← planeParam_range, ← image_univ]
  exact isConnected_univ.image planeParam planeParam_smooth.continuous.continuousOn

theorem Sigma_relatively_open : IsOpen ((↑) ⁻¹' Sigma : Set S) := by
  have h : Continuous (fun p : S => (p : Point) 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  convert isOpen_lt h (continuous_const (y := (0 : ℝ))) using 1
  ext p
  simp [Sigma]

theorem witness_value : v ![1, 0, 0] = 1 / 24 := by
  norm_num [v, profile, hinge]

/-- All coefficient, solution and nodal conditions are witnessed simultaneously on ℝ³. -/
theorem counterexample :
    (∀ p, (A p).transpose = A p) ∧
    (∀ p q i j, |A p i j - A q i j| ≤ (1 / 2) * ‖p - q‖) ∧
    (∀ p ξ, (1 / 2) * (∑ i, ξ i ^ 2) ≤ ∑ i, ξ i * (A p).mulVec ξ i ∧
      (∑ i, ξ i * (A p).mulVec ξ i) ≤ 2 * (∑ i, ξ i ^ 2)) ∧
    IsSolution A u ∧ IsSolution A v ∧
    (∃ p q, u p ≠ u q) ∧ (∃ p q, v p ≠ v q) ∧
    IsConnected S ∧ IsOpen ((↑) ⁻¹' Sigma : Set S) ∧ Sigma.Nonempty ∧ Sigma ⊂ S ∧
    (∀ p ∈ S, u p = 0) ∧ (∀ p ∈ Sigma, v p = 0) ∧ (∃ p ∈ S, v p ≠ 0) := by
  have htest : ![1, 0, 0] ∈ S ∧ v ![1, 0, 0] ≠ 0 := by
    exact ⟨rfl, by rw [witness_value]; norm_num⟩
  refine ⟨A_symmetric, A_lipschitz, A_elliptic, u_solves, v_solves, ?_, ?_,
    S_connected, Sigma_relatively_open, ?_, ?_, fun _ hp => hp, ?_,
    ⟨![1, 0, 0], htest⟩⟩
  · exact ⟨![0, 0, 0], ![0, 0, 1], by norm_num [u]⟩
  · exact ⟨![1, 0, 0], ![0, 0, 0], by norm_num [v, profile, hinge]⟩
  · exact ⟨![-1, 0, 0], by norm_num [Sigma, S]⟩
  · refine ssubset_of_subset_of_ne (fun _ hp => hp.1) ?_
    intro heq
    have hmem : ![1, 0, 0] ∈ Sigma := heq ▸ htest.1
    norm_num [Sigma] at hmem
  · intro p hp
    rw [v, hp.1, mul_zero, zero_add, profile, hinge]
    simp [max_eq_right (show p 0 ≤ 0 from hp.2.le),
      max_eq_right (show p 0 - 1 ≤ 0 by linarith [hp.2]),
      max_eq_right (show p 0 - 2 ≤ 0 by linarith [hp.2])]

end LevelSurface
