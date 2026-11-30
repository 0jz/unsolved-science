import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Defs

/-!
# ARXM-30044, Problem 5

A distal group of homeomorphisms of a compact Hausdorff space is left
bounded in the topology of pointwise convergence. The proof uses the
Ellis enveloping semigroup and the compact semigroup idempotent lemma.
-/

open Set Filter Topology

namespace ARXM30044

variable {X : Type*} [TopologicalSpace X]

/-- View a subgroup of homeomorphisms as a family of self-maps. -/
def evaluate (H : Subgroup (X ≃ₜ X)) (g : H) : X → X :=
  g.val

/-- The neighborhood formulation of distality used in Problem 5. -/
def Distal (H : Subgroup (X ≃ₜ X)) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∀ z : X,
    ∃ U ∈ 𝓝 z, ∀ g : H, ¬ (evaluate H g x ∈ U ∧ evaluate H g y ∈ U)

/-- Left boundedness in the topology induced from the product space of all self-maps. -/
def PointwiseLeftBounded (H : Subgroup (X ≃ₜ X)) : Prop :=
  letI : TopologicalSpace H := TopologicalSpace.induced (evaluate H) inferInstance
  ∀ U ∈ 𝓝 (1 : H), ∃ F : Finset H, ∀ g : H, ∃ f ∈ F, ∃ u ∈ U, g = f * u

private theorem continuous_comp_right (p : X → X) :
    Continuous (fun q : X → X => q ∘ p) :=
  continuous_pi fun x => continuous_apply (p x)

private theorem continuous_comp_left {p : X → X} (hp : Continuous p) :
    Continuous (fun q : X → X => p ∘ q) :=
  continuous_pi fun x => hp.comp (continuous_apply x)

/-- The enveloping semigroup, with closure in all maps in the pointwise topology. -/
private def enveloping (H : Subgroup (X ≃ₜ X)) : Set (X → X) :=
  closure (range (evaluate H))

private theorem map_mem_enveloping (H : Subgroup (X ≃ₜ X)) (g : H) :
    evaluate H g ∈ enveloping H :=
  subset_closure (mem_range_self g)

private theorem comp_mem_enveloping (H : Subgroup (X ≃ₜ X)) {p q : X → X}
    (hp : p ∈ enveloping H) (hq : q ∈ enveloping H) :
    p ∘ q ∈ enveloping H := by
  have homeomorph_comp (g : H) : evaluate H g ∘ q ∈ enveloping H := by
    have hc : Continuous (fun r : X → X => evaluate H g ∘ r) :=
      continuous_comp_left g.val.continuous
    apply closure_minimal _ isClosed_closure (mem_closure_image hc.continuousAt hq)
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact map_mem_enveloping H (g * h)
  apply closure_minimal _ isClosed_closure (mem_closure_image (continuous_comp_right q).continuousAt hp)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact homeomorph_comp g

private theorem injective_of_mem_enveloping {H : Subgroup (X ≃ₜ X)}
    (hd : Distal H) {p : X → X} (hp : p ∈ enveloping H) :
    Function.Injective p := by
  intro x y heq
  by_contra hne
  obtain ⟨U, hU, hsep⟩ := hd hne (p x)
  obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.mp hU
  have hy : p y ∈ V := heq ▸ hx
  have hopen : IsOpen ((fun q : X → X => q x) ⁻¹' V ∩ (fun q : X → X => q y) ⁻¹' V) :=
    (hV.preimage (continuous_apply x)).inter (hV.preimage (continuous_apply y))
  obtain ⟨_, ⟨hvx, hvy⟩, ⟨g, rfl⟩⟩ := mem_closure_iff.mp hp _ hopen ⟨hx, hy⟩
  exact hsep g ⟨hVU hvx, hVU hvy⟩

variable [CompactSpace X] [T2Space X]

private theorem exists_left_inverse_in_enveloping {H : Subgroup (X ≃ₜ X)}
    (hd : Distal H) {p : X → X} (hp : p ∈ enveloping H) :
    ∃ q ∈ enveloping H, q ∘ p = id := by
  letI : Semigroup (X → X) :=
    { mul := Function.comp
      mul_assoc := fun _ _ _ => rfl }
  let E := enveloping H
  have hEc : IsCompact E := isClosed_closure.isCompact
  have hEn : E.Nonempty := ⟨_, map_mem_enveloping H 1⟩
  let Ep := (fun q : X → X => q ∘ p) '' E
  have hEpn : Ep.Nonempty := hEn.image _
  have hEpc : IsCompact Ep := hEc.image (continuous_comp_right p)
  have hEp_mul : ∀ a ∈ Ep, ∀ b ∈ Ep, a * b ∈ Ep := by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
    exact ⟨(q ∘ p) ∘ r, comp_mem_enveloping H (comp_mem_enveloping H hq hp) hr, rfl⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ :=
    exists_idempotent_in_compact_subsemigroup continuous_comp_right Ep hEpn hEpc hEp_mul
  have hinj := injective_of_mem_enveloping hd (comp_mem_enveloping H hq hp)
  refine ⟨q, hq, funext fun x => hinj ?_⟩
  exact congrFun he x

/-- An affirmative answer to Problem 5 for compact Hausdorff spaces.
Transitivity is unnecessary for the left-boundedness conclusion. -/
theorem distal_pointwise_left_bounded (H : Subgroup (X ≃ₜ X))
    (hd : Distal H) : PointwiseLeftBounded H := by
  classical
  intro U hU
  obtain ⟨W₀, hW₀, hWU⟩ := (mem_nhds_induced (evaluate H) (1 : H) U).mp hU
  have hW₀' : W₀ ∈ 𝓝 (id : X → X) := hW₀
  obtain ⟨W, hWW₀, hWo, hid⟩ := mem_nhds_iff.mp hW₀'
  let V (f : H) : Set (X → X) := (fun p => evaluate H f⁻¹ ∘ p) ⁻¹' W
  have hVo (f : H) : IsOpen (V f) :=
    hWo.preimage (continuous_comp_left (f⁻¹).val.continuous)
  have hcover : enveloping H ⊆ ⋃ f, V f := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := exists_left_inverse_in_enveloping hd hp
    have hpre := hWo.preimage (continuous_comp_right p)
    have hqpre : q ∈ (fun r : X → X => r ∘ p) ⁻¹' W := by
      change q ∘ p ∈ W
      rwa [hqp]
    obtain ⟨_, hgw, ⟨g, rfl⟩⟩ := mem_closure_iff.mp hq _ hpre hqpre
    refine mem_iUnion.mpr ⟨g⁻¹, ?_⟩
    change evaluate H (g⁻¹)⁻¹ ∘ p ∈ W
    rwa [inv_inv]
  have hcompact : IsCompact (enveloping H) := isClosed_closure.isCompact
  obtain ⟨F, hF⟩ := hcompact.elim_finite_subcover V hVo hcover
  refine ⟨F, fun g => ?_⟩
  obtain ⟨f, hf, hfg⟩ := mem_iUnion₂.mp (hF (map_mem_enveloping H g))
  have hfg' : evaluate H (f⁻¹ * g) ∈ W := hfg
  exact ⟨f, hf, f⁻¹ * g, hWU (hWW₀ hfg'), (mul_inv_cancel_left f g).symm⟩

end ARXM30044
