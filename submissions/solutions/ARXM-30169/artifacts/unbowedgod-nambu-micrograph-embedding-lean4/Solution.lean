import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! ARXM-30169. Preservation of universal Nambu micro-graph identities under embedding.
    The graph evaluation is the finite tensor contraction of the symmetric jets at one point. -/

namespace NambuEmbedding

open scoped BigOperators
open Function Matrix

noncomputable section

abbrev Space (d : ℕ) := Fin d → ℝ

def basisVector {d : ℕ} (i : Fin d) : Space d := Pi.basisFun ℝ (Fin d) i

def epsilon {d : ℕ} (p : Fin d → Fin d) : ℝ :=
  (Matrix.of (fun i => basisVector (p i))).det

-- Sum over the new leaf index is written as the last row of the determinant.
def liftedEpsilon {d : ℕ} (a : Space (d + 1) →ₗ[ℝ] ℝ)
    (p : Fin d → Fin (d + 1)) : ℝ :=
  (Matrix.of (Fin.snoc (fun i => basisVector (p i))
    (fun j => a (basisVector j)))).det

theorem basis_expansion {d : ℕ} (x : Space d) :
    (∑ i, x i • basisVector i) = x := by
  simpa [basisVector] using (Pi.basisFun ℝ (Fin d)).sum_repr x

theorem liftedEpsilon_eq_sum {d : ℕ} (a : Space (d + 1) →ₗ[ℝ] ℝ)
    (p : Fin d → Fin (d + 1)) :
    liftedEpsilon a p =
      ∑ j : Fin (d + 1), a (basisVector j) * epsilon (Fin.snoc p j) := by
  let D := (Matrix.detRowAlternating :
    Space (d + 1) [⋀^Fin (d + 1)]→ₗ[ℝ] ℝ).toMultilinearMap
  let old : Fin d → Space (d + 1) := fun i => basisVector (p i)
  let x : Fin (d + 1) → Space (d + 1) := Fin.snoc old 0
  let row : Space (d + 1) := fun j => a (basisVector j)
  let g : Fin (d + 1) → Space (d + 1) := fun j => row j • basisVector j
  change D (Fin.snoc old row) = _
  calc
    D (Fin.snoc old row) = D (Function.update x (Fin.last d) (∑ j, g j)) := by
      rw [show ∑ j, g j = row from basis_expansion row]
      change D (Fin.snoc old row) = D (Function.update (Fin.snoc old 0) (Fin.last d) row)
      rw [Fin.update_snoc_last]
    _ = ∑ j, D (Function.update x (Fin.last d) (g j)) :=
      D.map_update_sum Finset.univ (Fin.last d) g x
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change D (Function.update x (Fin.last d) (row j • basisVector j)) = _
      rw [D.map_update_smul]
      change row j • D (Function.update (Fin.snoc old 0) (Fin.last d) (basisVector j)) = _
      rw [Fin.update_snoc_last]
      have he : Fin.snoc old (basisVector j) =
          (fun i => basisVector (Fin.snoc (α := fun _ => Fin (d + 1)) p j i)) := by
        funext i
        refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [old]
      rw [he]
      rfl

private theorem det_last_row {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (h : ∀ j : Fin d, A (Fin.last d) j.castSucc = 0)
    (h₁ : A (Fin.last d) (Fin.last d) = 1) :
    A.det = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row A (Fin.last d), Fin.sum_univ_castSucc]
  simp [h, h₁, pow_add, ← mul_pow]

private theorem row_mul {d : ℕ} (a : Space d →ₗ[ℝ] ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d) : (∑ i, a (basisVector i) * B i j) = a (B.col j) := by
  rw [← basis_expansion (B.col j), map_sum]
  simp [Matrix.col, smul_eq_mul, mul_comm]

private theorem adapted_columns {d : ℕ} (a : Space (d + 1) →ₗ[ℝ] ℝ) (ha : a ≠ 0) :
    ∃ B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      B.det ≠ 0 ∧ (∀ j : Fin d, a (B.col j.castSucc) = 0) ∧ a (B.col (Fin.last d)) = 1 := by
  have hdim : Module.finrank ℝ a.ker = d := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero ha
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  let e : Space d ≃ₗ[ℝ] a.ker := LinearEquiv.ofFinrankEq _ _ (by simpa using hdim.symm)
  let v : Fin d → Space (d + 1) := fun j => (e (basisVector j)).val
  have hv : ∀ j, a (v j) = 0 := fun j => (e (basisVector j)).property
  obtain ⟨w, hw⟩ := (LinearMap.surjective ha) 1
  have hi : LinearIndependent ℝ v :=
    ((Pi.basisFun ℝ (Fin d)).linearIndependent.map' e.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.injective)).map' a.ker.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hs : w ∉ Submodule.span ℝ (Set.range v) := by
    intro hw'
    have hle : Submodule.span ℝ (Set.range v) ≤ a.ker :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hv j)
    have hz : a w = 0 := hle hw'
    exact one_ne_zero (hw.symm.trans hz)
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (Matrix.of (Fin.snoc v w))ᵀ
  have hb : LinearIndependent ℝ B.col := hi.finSnoc hs
  refine ⟨B, ?_, ?_, ?_⟩
  · exact ((Matrix.isUnit_iff_isUnit_det B).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hb))).ne_zero
  · intro j
    change a (Fin.snoc (α := fun _ => Space (d + 1)) v w j.castSucc) = 0
    simpa using hv j
  · change a (Fin.snoc (α := fun _ => Space (d + 1)) v w (Fin.last d)) = 1
    simpa using hw

theorem liftedEpsilon_factor {d : ℕ} (a : Space (d + 1) →ₗ[ℝ] ℝ) :
    ∃ (L : Space d →ₗ[ℝ] Space (d + 1)) (c : ℝ), ∀ (p : Fin d → Fin (d + 1)),
      liftedEpsilon a p = c * (Matrix.of (fun i j => L (basisVector j) (p i))).det := by
  by_cases ha : a = 0
  · refine ⟨0, 0, fun p => ?_⟩
    rw [zero_mul, liftedEpsilon]
    exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last d) (by simp [ha])
  obtain ⟨B, hB, hfirst, hlast⟩ := adapted_columns a ha
  let L : Space d →ₗ[ℝ] Space (d + 1) :=
    (B.submatrix id Fin.castSucc).mulVecLin
  have hL (i : Fin (d + 1)) (j : Fin d) : L (basisVector j) i = B i j.castSucc := by
    simp [L, basisVector, Pi.basisFun_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨L, B.det⁻¹, fun p => ?_⟩
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of (Fin.snoc (fun i => basisVector (p i)) (fun j => a (basisVector j)))
  have hRow (j) : (A * B) (Fin.last d) j = a (B.col j) := by
    simpa [A, Matrix.mul_apply] using row_mul a B j
  have hMinor : (A * B).submatrix Fin.castSucc Fin.castSucc =
      Matrix.of (fun i j => L (basisVector j) (p i)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hL]
    simp [A, Matrix.mul_apply, basisVector, Pi.basisFun_apply, Pi.single_apply]
  change A.det = _
  rw [← hMinor, ← det_last_row (A * B) (fun j => (hRow _).trans (hfirst j))
    ((hRow _).trans hlast), Matrix.det_mul]
  field_simp


private theorem det_columns_expand {d m : ℕ} (L : Space d →ₗ[ℝ] Space m)
    (p : Fin d → Fin m) :
    (Matrix.of (fun i j => L (basisVector j) (p i))).det =
      ∑ q : Fin d → Fin d, epsilon q * ∏ i, L (basisVector (q i)) (p i) := by
  let D := (Matrix.detRowAlternating :
    (Space d) [⋀^Fin d]→ₗ[ℝ] ℝ).toMultilinearMap
  have hh : (fun i : Fin d => ∑ j : Fin d, (L (basisVector j) (p i)) • basisVector j) =
      fun i j => L (basisVector j) (p i) := funext fun i => basis_expansion _
  have h := D.map_sum (α := fun _ => Fin d)
    (fun i j => (L (basisVector j) (p i)) • basisVector j)
  rw [hh] at h
  change (D fun i j => L (basisVector j) (p i)) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  rw [D.map_smul_univ]
  exact mul_comm _ _

abbrev Slots (n d : ℕ) := Fin n × Fin d

private def contraction {n d m : ℕ}
    (volume : (Fin d → Fin m) → ℝ)
    (F : (Slots n d → Space m) →ₘₗ[ℝ] ℝ) : ℝ :=
  ∑ p : Fin n → Fin d → Fin m,
    (∏ u, volume (p u)) * F (fun e => basisVector (p e.1 e.2))

private theorem expand_inputs {n d m : ℕ} (L : Space d →ₗ[ℝ] Space m)
    (F : (Slots n d → Space m) →ₘₗ[ℝ] ℝ) (q : Fin n → Fin d → Fin d) :
    (∑ p : Fin n → Fin d → Fin m,
      (∏ u : Fin n, ∏ i : Fin d, L (basisVector (q u i)) (p u i)) *
        F (fun e => basisVector (p e.1 e.2))) =
      F (fun e => L (basisVector (q e.1 e.2))) := by
  classical
  have h := F.map_sum (α := fun _ => Fin m)
    (fun e j => (L (basisVector (q e.1 e.2)) j) • basisVector j)
  simp_rw [basis_expansion] at h
  rw [h]
  apply Fintype.sum_equiv (Equiv.curry _ _ _).symm
  intro p
  rw [F.map_smul_univ]
  rw [Fintype.prod_prod_type]
  rfl

private theorem contraction_restrict {n d m : ℕ} (L : Space d →ₗ[ℝ] Space m)
    (F : (Slots n d → Space m) →ₘₗ[ℝ] ℝ) :
    contraction (fun p => (Matrix.of (fun i j => L (basisVector j) (p i))).det) F =
      contraction epsilon (F.compLinearMap (fun _ => L)) := by
  classical
  unfold contraction
  simp_rw [det_columns_expand, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp_rw [mul_assoc, ← Finset.mul_sum, expand_inputs]
  rfl

-- A family of pointwise derivative tensors, shared by all graphs.
-- The label none is the inverse density.
structure Jets (Label : Type) (m : ℕ) where
  form : (label : Option Label) → (r : ℕ) → (Fin r → Space m) →ₘₗ[ℝ] ℝ

private def densityScale {Label : Type} (c : ℝ) (label : Option Label) : ℝ :=
  if label.isNone then c else 1

def Jets.restrict {Label : Type} {d m : ℕ} (J : Jets Label m)
    (L : Space d →ₗ[ℝ] Space m) (c : ℝ) : Jets Label d where
  form label r := densityScale c label • (J.form label r).compLinearMap (fun _ => L)

-- An incoming slot is specified by its old target and its position among arrows at that target.
-- There is one density target for every Levi-Civita source. All other targets have a named label.
structure Graph (Label : Type) (d : ℕ) where
  sources : ℕ
  otherTargets : ℕ
  arity : Fin sources ⊕ Fin otherTargets → ℕ
  label : Fin otherTargets → Label
  wiring : (Σ t, Fin (arity t)) ≃ Slots sources d

private def Graph.targetLabel {Label : Type} {d : ℕ} (G : Graph Label d) :
    Fin G.sources ⊕ Fin G.otherTargets → Option Label :=
  Sum.elim (fun _ => none) (fun t => some (G.label t))

private def Graph.jetProduct {Label : Type} {d m : ℕ} (G : Graph Label d) (J : Jets Label m) :
    (Slots G.sources d → Space m) →ₘₗ[ℝ] ℝ :=
  ((MultilinearMap.mkPiAlgebra ℝ (Fin G.sources ⊕ Fin G.otherTargets) ℝ).compMultilinearMap
    (fun t => J.form (G.targetLabel t) (G.arity t))).domDomCongr G.wiring

private theorem Graph.jetProduct_apply {Label : Type} {d m : ℕ} (G : Graph Label d)
    (J : Jets Label m) (x : Slots G.sources d → Space m) :
    G.jetProduct J x = ∏ t, J.form (G.targetLabel t) (G.arity t) (fun i => x (G.wiring ⟨t, i⟩)) :=
  rfl

def Graph.value {Label : Type} {d : ℕ} (G : Graph Label d) (J : Jets Label d) : ℝ :=
  contraction epsilon (G.jetProduct J)

def Graph.embeddedValue {Label : Type} {d : ℕ} (G : Graph Label d)
    (J : Jets Label (d + 1)) (a : Space (d + 1) →ₗ[ℝ] ℝ) : ℝ :=
  contraction (liftedEpsilon a) (G.jetProduct J)

private theorem Graph.jetProduct_restrict {Label : Type} {d m : ℕ} (G : Graph Label d)
    (J : Jets Label m) (L : Space d →ₗ[ℝ] Space m) (c : ℝ) (x : Slots G.sources d → Space d) :
    G.jetProduct (J.restrict L c) x = c ^ G.sources * G.jetProduct J (fun e => L (x e)) := by
  simp only [Graph.jetProduct_apply, Jets.restrict, smul_apply, smul_eq_mul,
    MultilinearMap.compLinearMap_apply, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [Graph.targetLabel, densityScale]

/-- A single pair of restriction map and density scaling works for every graph. -/
theorem exists_restriction {d : ℕ} (a : Space (d + 1) →ₗ[ℝ] ℝ) :
    ∃ (L : Space d →ₗ[ℝ] Space (d + 1)) (c : ℝ),
      ∀ {Label : Type} (G : Graph Label d) (J : Jets Label (d + 1)),
        G.embeddedValue J a = G.value (J.restrict L c) := by
  classical
  obtain ⟨L, c, h⟩ := liftedEpsilon_factor a
  refine ⟨L, c, fun G J => ?_⟩
  unfold Graph.embeddedValue Graph.value
  have hl :
      contraction (liftedEpsilon a) (G.jetProduct J) =
        c ^ G.sources *
          contraction (fun p => (Matrix.of (fun i j => L (basisVector j) (p i))).det)
            (G.jetProduct J) := by
    simp only [contraction, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_assoc, Finset.mul_sum]
  rw [hl, contraction_restrict]
  simp only [contraction, Finset.mul_sum, MultilinearMap.compLinearMap_apply,
    Graph.jetProduct_restrict]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The dimensional embedding preserves all universal finite linear identities. -/
theorem embedding_preserves_vanishing {d : ℕ} {Label : Type} {I : Type} [Fintype I]
    (G : I → Graph Label d) (weight : I → ℝ)
    (h : ∀ J : Jets Label d, (∑ i, weight i * (G i).value J) = 0)
    (J : Jets Label (d + 1)) (a : Space (d + 1) →ₗ[ℝ] ℝ) :
    (∑ i, weight i * (G i).embeddedValue J a) = 0 := by
  obtain ⟨L, c, hL⟩ := exists_restriction a
  simpa only [hL] using h (J.restrict L c)


open scoped ContDiff

structure SmoothData (Label : Type) (m : ℕ) where
  fn : Option Label → Space m → ℝ
  smooth : ∀ label, ContDiff ℝ ∞ (fn label)

def SmoothData.jets {Label : Type} {m : ℕ} (f : SmoothData Label m) (x : Space m) :
    Jets Label m where
  form label r := (iteratedFDeriv ℝ r (f.fn label) x).toMultilinearMap

def SmoothData.restrict {Label : Type} {d m : ℕ} (f : SmoothData Label m)
    (x : Space m) (L : Space d →ₗ[ℝ] Space m) (c : ℝ) : SmoothData Label d where
  fn label y := densityScale c label • f.fn label (x + L y)
  smooth label :=
    ((f.smooth label).comp (contDiff_const.add L.toContinuousLinearMap.contDiff)).const_smul _

theorem SmoothData.restrict_jets {Label : Type} {d m : ℕ} (f : SmoothData Label m)
    (x : Space m) (L : Space d →ₗ[ℝ] Space m) (c : ℝ) :
    (f.restrict x L c).jets 0 = (f.jets x).restrict L c := by
  change Jets.mk _ = Jets.mk _
  congr 1
  funext label r
  apply MultilinearMap.ext
  intro v
  let l := L.toContinuousLinearMap
  let g : Space m → ℝ := fun y => f.fn label (x + y)
  have hg : ContDiff ℝ ∞ g :=
    (f.smooth label).comp (contDiff_const.add contDiff_id)
  have hgl : ContDiff ℝ r (g ∘ l) := contDiff_infty.mp (hg.comp l.contDiff) r
  change iteratedFDeriv ℝ r (densityScale c label • (g ∘ l)) 0 v = _
  rw [iteratedFDeriv_const_smul_apply hgl.contDiffAt,
    l.iteratedFDeriv_comp_right hg 0 (by simp),
    map_zero, iteratedFDeriv_comp_add_left, add_zero]
  rfl

/-- The universal identity for smooth Nambu data and arbitrary smooth sinks persists
    under the dimensional embedding. The new Casimir is differentiated just once at
    every new leaf, so its first derivative is the same linear functional at every source. -/
theorem smooth_embedding_preserves_vanishing {d : ℕ} {Label : Type} {I : Type} [Fintype I]
    (G : I → Graph Label d) (weight : I → ℝ)
    (h : ∀ (f : SmoothData Label d) (x : Space d),
      (∑ i, weight i * (G i).value (f.jets x)) = 0)
    (f : SmoothData Label (d + 1)) (newCasimir : Space (d + 1) → ℝ)
    (_hsmooth : ContDiff ℝ ∞ newCasimir) (x : Space (d + 1)) :
    (∑ i, weight i * (G i).embeddedValue (f.jets x) (fderiv ℝ newCasimir x).toLinearMap) = 0 := by
  obtain ⟨L, c, he⟩ := exists_restriction (fderiv ℝ newCasimir x).toLinearMap
  simpa only [he, SmoothData.restrict_jets] using h (f.restrict x L c) 0

end

end NambuEmbedding
