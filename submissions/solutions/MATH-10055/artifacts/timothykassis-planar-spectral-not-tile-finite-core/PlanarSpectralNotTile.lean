import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Theorem 4.1 of arXiv:2607.15632v1 in the stated finite group.
The coordinates below use the maps (22) and (29). -/
namespace PlanarAudit

abbrev G := ZMod 60 × ZMod 12
abbrev Index := Fin 5 × Fin 6 × Fin 2
abbrev DualIndex := Fin 12 × Fin 5

def base (t : Fin 5) : G := (36 * t.val, 0)
def step (t : Fin 5) : G :=
  if t = 3 then (100, 2) else if t = 4 then (25, 1) else (0, 1)
def jump (t : Fin 5) : G :=
  if t = 3 then (25, 2) else 6 • step t

def point (i : Index) : G :=
  base i.1 + i.2.1.val • step i.1 + i.2.2.val • jump i.1

def graphValue (y : Fin 12) : Nat := ![0,5,0,7,9,2,10,4,7,8,10,10] y
def freq (j : DualIndex) : G := (5 * graphValue j.1 + 12 * j.2.val, j.1.val)
def A : Finset G := Finset.univ.image point
def Λ : Finset G := Finset.univ.image freq

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

private def recoverPoint (x : G) : Index :=
  let t : Fin 5 := Fin.ofNat 5 x.1.val
  let b := if t = 3 then x.1.val % 4 else x.2.val / 6
  let k := if t = 3 then ((x.2.val + 12 - 2*b) % 12) / 2 else x.2.val
  (t, Fin.ofNat 6 k, Fin.ofNat 2 b)

theorem point_inj : Function.Injective point :=
  Function.LeftInverse.injective (f := point) (g := recoverPoint)
    (by change ∀ i : Index, recoverPoint (point i) = i; decide +kernel)

theorem freq_inj : Function.Injective freq :=
  Function.LeftInverse.injective (f := freq)
    (g := fun x => (Fin.ofNat 12 x.2.val, Fin.ofNat 5 (3*x.1.val)))
    (by change ∀ j : DualIndex, (_, _) = j; decide +kernel)

theorem sizes : A.card = 60 ∧ Λ.card = 60 := by
  simp [A, Λ, Finset.card_image_of_injective, point_inj, freq_inj, Fintype.card_prod]

def lift12 (a : ZMod 12) : ZMod 60 := 5 * a.val
def phase (d x : G) : ZMod 60 := d.1 * x.1 + lift12 (d.2 * x.2)

private theorem lift_add : ∀ a b, lift12 (a+b) = lift12 a + lift12 b := by decide +kernel
private theorem phase_add (d x y : G) : phase d (x+y) = phase d x + phase d y := by
  simp [phase, mul_add, lift_add, add_add_add_comm]
private theorem phase_smul (d x : G) (k : Nat) : phase d (k • x) = k • phase d x := by
  induction k with
  | zero => simp [phase, lift12]
  | succ k ih => rw [succ_nsmul, succ_nsmul, phase_add, ih]

noncomputable def χ (d x : G) : ℂ := ZMod.stdAddChar (phase d x)

private theorem geometric_sum_zero (n : Nat) (a : ZMod 60) (ha : a ≠ 0) (hn : n • a = 0) :
    (∑ k : Fin n, ZMod.stdAddChar a ^ k.val) = 0 := by
  let ψ : AddChar (ZMod 60) ℂ := ZMod.stdAddChar
  have hne : ψ a ≠ 1 := by
    rw [← ψ.map_zero_eq_one]
    exact fun e => ha (ZMod.injective_stdAddChar e)
  have hp : ψ a ^ n = 1 := by rw [← ψ.map_nsmul_eq_pow, hn, ψ.map_zero_eq_one]
  rw [Fin.sum_univ_eq_sum_range]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul, hp, sub_self] :
    (∑ i ∈ Finset.range n, ψ a ^ i) * (ψ a - 1) = 0)).resolve_right (sub_ne_zero.mpr hne)

private theorem six_or_two {d : G} {t : Fin 5}
    (h : (phase d (step t) ≠ 0 ∧ 6 • phase d (step t) = 0) ∨
      (phase d (jump t) ≠ 0 ∧ 2 • phase d (jump t) = 0)) :
    (∑ k : Fin 6, ∑ b : Fin 2, χ d (point (t,k,b))) = 0 := by
  let ψ : AddChar (ZMod 60) ℂ := ZMod.stdAddChar
  change (∑ k : Fin 6, ∑ b : Fin 2, ψ (phase d (point (t,k,b)))) = 0
  simp only [point, phase_add, phase_smul, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rcases h with h | h
  · simp [ψ, geometric_sum_zero 6 _ h.1 h.2]
  · simp [ψ, geometric_sum_zero 2 _ h.1 h.2]

private theorem seed_test : ∀ y z : Fin 12, y ≠ z → ∀ t : Fin 5,
    let d := freq (y,0) - freq (z,0)
    (phase d (step t) ≠ 0 ∧ 6 • phase d (step t) = 0) ∨
    (phase d (jump t) ≠ 0 ∧ 2 • phase d (jump t) = 0) := by decide +kernel

private theorem ignore_fifth (y z : Fin 12) (r s : Fin 5) (x : G) (hx : 12 * x.1 = 0) :
    phase (freq (y,r) - freq (z,s)) x = phase (freq (y,0) - freq (z,0)) x := by
  simp [phase, freq, sub_mul, add_mul, mul_assoc, mul_left_comm (12 : ZMod 60), hx]

private theorem fifth_only (y : Fin 12) (r s : Fin 5) (t : Fin 5) (k : Fin 6) (b : Fin 2) :
    phase (freq (y,r) - freq (y,s)) (point (t,k,b)) =
      t.val • ((36 : ZMod 60) * (12 * (r.val - (s.val : ZMod 60)))) := by
  rw [point, phase_add, phase_add, phase_smul, phase_smul,
    ignore_fifth y y r s (step t) (by revert t; decide),
    ignore_fifth y y r s (jump t) (by revert t; decide)]
  simp [phase, base, freq, lift12, nsmul_eq_mul]
  ring

theorem orthogonal {l m : G} (hl : l ∈ Λ) (hm : m ∈ Λ) (hne : l ≠ m) :
    ∑ x ∈ A, χ (l-m) x = 0 := by
  obtain ⟨⟨y,r⟩, _, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨⟨z,s⟩, _, rfl⟩ := Finset.mem_image.mp hm
  rw [A, Finset.sum_image (fun i _ j _ h => point_inj h)]
  simp only [Fintype.sum_prod_type]
  by_cases hy : y = z
  · subst z
    have hrs : r ≠ s := fun e => hne (by rw [e])
    let a : ZMod 60 := 36 * (12 * (r.val - (s.val : ZMod 60)))
    have hz : a ≠ 0 := (by decide : ∀ r s : Fin 5, r ≠ s →
      (36 : ZMod 60) * (12 * (r.val - (s.val : ZMod 60))) ≠ 0) r s hrs
    let ψ : AddChar (ZMod 60) ℂ := ZMod.stdAddChar
    have ha : 5 • a = 0 :=
      (by decide : ∀ r s : Fin 5,
        5 • ((36 : ZMod 60) * (12 * (r.val - (s.val : ZMod 60)))) = 0) r s
    have hs := geometric_sum_zero 5 a hz ha
    change (∑ t : Fin 5, ψ a ^ t.val) = 0 at hs
    have term (t : Fin 5) (k : Fin 6) (b : Fin 2) :
        χ (freq (y,r) - freq (y,s)) (point (t,k,b)) = ψ a ^ t.val := by
      unfold χ
      rw [fifth_only, AddChar.map_nsmul_eq_pow]
    simp only [term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hs, mul_zero]
  · apply Finset.sum_eq_zero
    intro t _
    apply six_or_two
    rw [ignore_fifth y z r s (step t) (by revert t; decide),
        ignore_fifth y z r s (jump t) (by revert t; decide)]
    exact seed_test y z hy t

/-- Restricted characters in the complex function space with counting measure. -/
noncomputable def restricted (l : Λ) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun x => χ l.val x.val)

private theorem character_product (l m x : G) :
    χ l x * star (χ m x) = χ (l-m) x := by
  have hsub : ∀ a b, lift12 (a-b) = lift12 a - lift12 b := by decide +kernel
  have hphase : phase (l-m) x = phase l x - phase m x := by
    simp [phase, sub_mul, hsub]
    abel
  have hc (a : ZMod 60) : star (ZMod.stdAddChar a) = (ZMod.stdAddChar a)⁻¹ :=
    (Circle.coe_inv_eq_conj _).symm.trans (Circle.coe_inv _)
  rw [χ, χ, χ, hphase, AddChar.map_sub_eq_div, div_eq_mul_inv, hc]

theorem gram (l m : Λ) :
    inner ℂ (restricted l) (restricted m) = if l = m then 60 else 0 := by
  change (∑ x : A, χ m.val x.val * star (χ l.val x.val)) = _
  simp only [character_product]
  rw [Finset.sum_coe_sort A (fun x => χ (m.val-l.val) x)]
  split_ifs with he
  · subst m
    simp [χ, phase, lift12, sizes.1]
  · exact orthogonal m.property l.property (fun e => he (Subtype.ext e.symm))

theorem character_basis :
    ∃ b : Module.Basis Λ ℂ (EuclideanSpace ℂ A), ∀ l, b l = restricted l := by
  have hi : LinearIndependent ℂ restricted := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro l h
      have := gram l l
      simp [h] at this
    · intro l m h
      simp [gram, h]
  have hc : Fintype.card Λ = Module.finrank ℂ (EuclideanSpace ℂ A) := by
    simp [sizes.1, sizes.2]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' restricted hi hc,
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' restricted hi hc)⟩

/-- Every group element has exactly one representation as a translated point. -/
def Tiles (S : Finset G) : Prop :=
  ∃ C : Finset G, Function.Bijective (fun p : C × S => p.2.val + p.1.val)

abbrev Q := ZMod 4 × ZMod 2
def project (x : G) : Q :=
  (ZMod.castHom (by decide : 4 ∣ 60) (ZMod 4) x.1,
   ZMod.castHom (by decide : 2 ∣ 60) (ZMod 2) x.1 +
   ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) x.2)

private theorem project_add (x y : G) : project (x+y) = project x + project y := by
  ext <;> simp [project, add_add_add_comm]

/-- An eight-cell coloring with weights in the additive group modulo sixteen. -/
def weight (q : Q) : ZMod 16 :=
  (![(![15,3] : Fin 2 → ZMod 16), ![3,9], ![15,15], ![3,13]] :
    Fin 4 → Fin 2 → ZMod 16) q.1 q.2

private theorem tile_weight : ∀ q : Q, ∑ i : Index, weight (project (point i) + q) = 0 := by
  decide +kernel

private theorem total_weight : ∑ x : G, weight (project x) = 8 := by
  decide +kernel

theorem does_not_tile : ¬ Tiles A := by
  rintro ⟨C, hC⟩
  have ht (c : C) : ∑ x : A, weight (project (x.val + c.val)) = 0 := by
    rw [Finset.sum_coe_sort A (fun x : G => weight (project (x + c.val)))]
    unfold A
    rw [Finset.sum_image (fun i _ j _ e => point_inj e)]
    simpa only [project_add] using tile_weight (project c.val)
  have h := Fintype.sum_bijective _ hC _ (fun x => weight (project x)) (fun _ => rfl)
  rw [Fintype.sum_prod_type, total_weight] at h
  simp only [ht, Finset.sum_const_zero] at h
  exact (by decide : (0 : ZMod 16) ≠ 8) h

theorem finite_result :
    A.card = 60 ∧ Λ.card = 60 ∧
    (∀ l ∈ Λ, ∀ m ∈ Λ, l ≠ m → ∑ x ∈ A, χ (l-m) x = 0) ∧ ¬ Tiles A :=
  ⟨sizes.1, sizes.2, fun _ hl _ hm h => orthogonal hl hm h, does_not_tile⟩

end PlanarAudit
