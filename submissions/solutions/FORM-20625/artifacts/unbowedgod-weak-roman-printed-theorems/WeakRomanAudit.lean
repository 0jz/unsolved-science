import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The printed characterizations of Amjadi, Chellali, Sheikholeslami, Soroudi (2019) are false

Source: "On two open problems concerning weak Roman domination in trees",
Australas. J. Combin. 74(1) (2019), 61-73.

Theorem 3.7 (p. 67): a tree `T` of order `n ≥ 3` satisfies `γ_r(T) = γ_r2(T)` iff `T ∈ 𝒯`.
Theorem 4.6 (p. 71): a tree `T` of order `n ≥ 3` satisfies `γ_r(T) = γ_R(T)` iff `T ∈ ℱ`.

The families `𝒯` and `ℱ` below follow pp. 64, 65, 69 operation by operation.  The path `P₄` is
produced from `P₃` by `O₄` (and by `T₄`), and the path `P₇` is produced from `P₃` by two uses of
`O₂`, but neither satisfies the claimed equality.  Forbidding `O₄`/`T₄` does not help: `P₇` refutes
Theorem 3.7 through `O₂` alone, and a ten-vertex tree refutes Theorem 4.6 through `T₂`, `T₃`.
-/

namespace WeakRomanAudit

open SimpleGraph

variable {V W : Type}

/-! ## Domination parameters (pp. 62-63) -/

/-- Roman dominating function. -/
def IsRDF (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ u, f u = 0 → ∃ v, G.Adj u v ∧ f v = 2

/-- 2-rainbow dominating function `f : V → 𝒫({1,2})`; the two colors are `Fin 2`. -/
def Is2rDF (G : SimpleGraph V) (f : V → Finset (Fin 2)) : Prop :=
  ∀ v, f v = ∅ → ∀ c, ∃ u, G.Adj v u ∧ c ∈ f u

/-- `v` is undefended with respect to `f`. -/
def Undefended (G : SimpleGraph V) (f : V → ℕ) (v : V) : Prop :=
  f v = 0 ∧ ¬ ∃ w, G.Adj v w ∧ 0 < f w

/-- `f'` is the function obtained from `f` when `w` defends `v`. -/
def IsMove (f f' : V → ℕ) (v w : V) : Prop :=
  f' v = 1 ∧ f' w = f w - 1 ∧ ∀ u, u ≠ v → u ≠ w → f' u = f u

/-- The zero vertex `v` has a neighbor that can defend it without leaving an undefended vertex. -/
def Defended (G : SimpleGraph V) (f : V → ℕ) (v : V) : Prop :=
  ∃ w, G.Adj v w ∧ 0 < f w ∧ ∃ f', IsMove f f' v w ∧ ¬ ∃ u, Undefended G f' u

/-- Weak Roman dominating function. -/
def IsWRDF (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 → Defended G f v

section numbers
variable [Fintype V]

/-- `γ_R(G)`. -/
noncomputable def gammaR (G : SimpleGraph V) : ℕ := sInf {k | ∃ f, IsRDF G f ∧ ∑ v, f v = k}

/-- `γ_r(G)`. -/
noncomputable def gammaWR (G : SimpleGraph V) : ℕ := sInf {k | ∃ f, IsWRDF G f ∧ ∑ v, f v = k}

/-- `γ_r2(G)`. -/
noncomputable def gammaR2 (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ f, Is2rDF G f ∧ ∑ v, (f v).card = k}

/-! ## The sets `W¹, …, W⁵` (Definitions 2.5 - 2.9, pp. 64-65) -/

/-- Definition 2.5: `W¹ = {v | γ_r2(G; v) = γ_r2(G)}`. -/
def W1 (G : SimpleGraph V) : Set V :=
  {v | sInf {k | ∃ f : V → Finset (Fin 2),
      (∀ x, x ≠ v → f x = ∅ → ∀ c, ∃ u, G.Adj x u ∧ c ∈ f u) ∧ ∑ x, (f x).card = k} = gammaR2 G}

/-- "`w` can defend `x`" inside Definition 2.6.  `ex = false`: after the move no vertex at all is
undefended (the printed text).  `ex = true`: the special vertex `v` itself is exempt. -/
def DefendedAt (ex : Bool) (G : SimpleGraph V) (v : V) (f : V → ℕ) (x : V) : Prop :=
  ∃ w, G.Adj x w ∧ 0 < f w ∧ ∃ f', IsMove f f' x w ∧
    ¬ ∃ u, (ex = true → u ≠ v) ∧ Undefended G f' u

/-- Definition 2.6: `W² = {v | γ_r(G; v) = γ_r(G)}`. -/
def W2 (ex : Bool) (G : SimpleGraph V) : Set V :=
  {v | sInf {k | ∃ f : V → ℕ, (∀ x, f x ≤ 2) ∧ (∀ x, x ≠ v → f x = 0 → DefendedAt ex G v f x) ∧
      ∑ x, f x = k} = gammaWR G}

/-- Definition 2.7: `W³`, vertices that are nonempty in some `γ_r2(G)`-function. -/
def W3 (G : SimpleGraph V) : Set V :=
  {v | ∃ f, Is2rDF G f ∧ ∑ x, (f x).card = gammaR2 G ∧ f v ≠ ∅}

/-- Definition 2.8: `W⁴ = {v | γ_R(G; v) = γ_R(G)}`. -/
def W4 (G : SimpleGraph V) : Set V :=
  {v | sInf {k | ∃ f : V → ℕ, (∀ x, f x ≤ 2) ∧
      (∀ x, x ≠ v → f x = 0 → ∃ y, G.Adj x y ∧ f y = 2) ∧ ∑ x, f x = k} = gammaR G}

/-- Definition 2.9: `W⁵`, vertices that are nonzero in some `γ_R(G)`-function. -/
def W5 (G : SimpleGraph V) : Set V :=
  {v | ∃ f, IsRDF G f ∧ ∑ x, f x = gammaR G ∧ f v ≠ 0}

end numbers

/-! ## Leaves, supports, attaching a graph by one edge -/

/-- A leaf is a vertex of degree one. -/
def IsLeaf (G : SimpleGraph V) (v : V) : Prop := ∃! u, G.Adj v u

/-- A support vertex is the neighbor of a leaf. -/
def IsSupport (G : SimpleGraph V) (v : V) : Prop := ∃ u, G.Adj v u ∧ IsLeaf G u

/-- A strong support vertex is adjacent to at least two leaves. -/
def IsStrongSupport (G : SimpleGraph V) (v : V) : Prop :=
  ∃ u w, u ≠ w ∧ (G.Adj v u ∧ IsLeaf G u) ∧ (G.Adj v w ∧ IsLeaf G w)

/-- Disjoint union of `G` and `H` together with the edge `xy`. -/
def attach (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | .inl a, .inr b => a = x ∧ b = y
    | .inr b, .inl a => a = x ∧ b = y
  symm := ⟨by rintro (a | a) (b | b) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h.ne rfl⟩

/-- The star `K_{1,3}` with center `0`. -/
def star3 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro i (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact h' h⟩

/-- The family `𝒯` (p. 65), with the operations restricted to those whose number lies in `A`.
`𝒯` itself is `FamT false Set.univ`; `ex` selects the reading of Definition 2.6.  Trees are unlabeled, so the family is closed under isomorphism. -/
inductive FamT (ex : Bool) (A : Set ℕ) : (V : Type) → [Fintype V] → SimpleGraph V → Prop
  | base : FamT ex A (Fin 3) (pathGraph 3)
  | iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
      (e : G ≃g H) : FamT ex A V G → FamT ex A W H
  | op1 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 1 ∈ A → FamT ex A V G →
      IsStrongSupport G x → FamT ex A (V ⊕ Fin 1) (attach G ⊥ x 0)
  | op2 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 2 ∈ A → FamT ex A V G →
      x ∈ W3 G → FamT ex A (V ⊕ Fin 2) (attach G (pathGraph 2) x 0)
  | op3 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 3 ∈ A → FamT ex A V G →
      x ∈ W1 G ∩ W2 ex G → FamT ex A (V ⊕ Fin 3) (attach G (pathGraph 3) x 1)
  | op4 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 4 ∈ A → FamT ex A V G →
      ¬ IsSupport G x → (∃ z, G.Adj x z ∧ IsStrongSupport G z) →
      FamT ex A (V ⊕ Fin 1) (attach G ⊥ x 0)
  | op5 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 5 ∈ A → FamT ex A V G →
      FamT ex A (V ⊕ Fin 4) (attach G star3 x 1)

/-- The family `ℱ` (p. 69), same convention. -/
inductive FamF (ex : Bool) (A : Set ℕ) : (V : Type) → [Fintype V] → SimpleGraph V → Prop
  | base : FamF ex A (Fin 3) (pathGraph 3)
  | iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
      (e : G ≃g H) : FamF ex A V G → FamF ex A W H
  | op1 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 1 ∈ A → FamF ex A V G →
      IsStrongSupport G x → FamF ex A (V ⊕ Fin 1) (attach G ⊥ x 0)
  | op2 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 2 ∈ A → FamF ex A V G →
      x ∈ W5 G → FamF ex A (V ⊕ Fin 2) (attach G (pathGraph 2) x 0)
  | op3 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 3 ∈ A → FamF ex A V G →
      x ∈ W2 ex G ∩ W4 G → FamF ex A (V ⊕ Fin 3) (attach G (pathGraph 3) x 1)
  | op4 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 4 ∈ A → FamF ex A V G →
      ¬ IsSupport G x → (∃ z, G.Adj x z ∧ IsStrongSupport G z) →
      FamF ex A (V ⊕ Fin 1) (attach G ⊥ x 0)
  | op5 {V : Type} [Fintype V] {G : SimpleGraph V} (x : V) : 5 ∈ A → FamF ex A V G →
      FamF ex A (V ⊕ Fin 4) (attach G star3 x 1)

/-! ## Paths and their parameters -/

instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun _ _ => decidable_of_iff _ pathGraph_adj.symm

/-- A 2-rainbow dominating function satisfies `2 |f v| + Σ_{u ∈ N(v)} |f u| ≥ 2`
(here: `v` has at most the neighbors `a`, `b`). -/
lemma rainbow_ineq {G : SimpleGraph V} {f : V → Finset (Fin 2)} (hf : Is2rDF G f) (v : V)
    (a b : V) (h : ∀ u, G.Adj v u → u = a ∨ u = b) :
    2 ≤ 2 * (f v).card + (f a).card + (f b).card := by
  by_cases hv : f v = ∅
  · have key : (Finset.univ : Finset (Fin 2)) ⊆ f a ∪ f b := by
      intro c _
      obtain ⟨u, hu, hc⟩ := hf v hv c
      rcases h u hu with rfl | rfl
      · exact Finset.mem_union_left _ hc
      · exact Finset.mem_union_right _ hc
    have h1 := Finset.card_le_card key
    have h2 := Finset.card_union_le (f a) (f b)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hv)
    omega

/-- The same inequality at a vertex with a single neighbor. -/
lemma rainbow_leaf {G : SimpleGraph V} {f : V → Finset (Fin 2)} (hf : Is2rDF G f) (v : V)
    (a : V) (h : ∀ u, G.Adj v u → u = a) : 2 ≤ 2 * (f v).card + (f a).card := by
  by_cases hv : f v = ∅
  · have key : (Finset.univ : Finset (Fin 2)) ⊆ f a := by
      intro c _
      obtain ⟨u, hu, hc⟩ := hf v hv c
      rwa [h u hu] at hc
    have h1 := Finset.card_le_card key
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hv)
    omega

lemma gammaR2_le [Fintype V] {G : SimpleGraph V} (f : V → Finset (Fin 2)) (hf : Is2rDF G f) :
    gammaR2 G ≤ ∑ v, (f v).card := Nat.sInf_le ⟨f, hf, rfl⟩

lemma le_gammaR2 [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ f, Is2rDF G f → k ≤ ∑ v, (f v).card) : k ≤ gammaR2 G := by
  refine le_csInf ⟨_, fun _ => Finset.univ, ?_, rfl⟩ ?_
  · intro v hv
    exact absurd hv (show (Finset.univ : Finset (Fin 2)) ≠ ∅ by decide)
  · rintro _ ⟨f, hf, rfl⟩
    exact h f hf

lemma gammaWR_le [Fintype V] {G : SimpleGraph V} (f : V → ℕ) (hf : IsWRDF G f) :
    gammaWR G ≤ ∑ v, f v := Nat.sInf_le ⟨f, hf, rfl⟩

lemma le_gammaR [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ f, IsRDF G f → k ≤ ∑ v, f v) : k ≤ gammaR G := by
  refine le_csInf ⟨_, fun _ => 2, ⟨fun _ => le_rfl, fun v hv => absurd hv two_ne_zero⟩, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact h f hf

lemma two_le_gammaR2_P3 : 2 ≤ gammaR2 (pathGraph 3) := by
  refine le_gammaR2 fun f hf => ?_
  have h0 := rainbow_leaf hf 0 1 (by decide)
  have h1 := rainbow_ineq hf 1 0 2 (by decide)
  have h2 := rainbow_leaf hf 2 1 (by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 2 ≤ (f 0).card + ((f 1).card + ((f 2).card + 0))
  omega

lemma three_le_gammaR2_P4 : 3 ≤ gammaR2 (pathGraph 4) := by
  refine le_gammaR2 fun f hf => ?_
  have h0 := rainbow_leaf hf 0 1 (by decide)
  have h1 := rainbow_ineq hf 1 0 2 (by decide)
  have h2 := rainbow_ineq hf 2 1 3 (by decide)
  have h3 := rainbow_leaf hf 3 2 (by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 3 ≤ (f 0).card + ((f 1).card + ((f 2).card + ((f 3).card + 0)))
  omega

lemma three_le_gammaR2_P5 : 3 ≤ gammaR2 (pathGraph 5) := by
  refine le_gammaR2 fun f hf => ?_
  have h0 := rainbow_leaf hf 0 1 (by decide)
  have h1 := rainbow_ineq hf 1 0 2 (by decide)
  have h2 := rainbow_ineq hf 2 1 3 (by decide)
  have h3 := rainbow_ineq hf 3 2 4 (by decide)
  have h4 := rainbow_leaf hf 4 3 (by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 3 ≤ (f 0).card + ((f 1).card + ((f 2).card + ((f 3).card + ((f 4).card + 0))))
  omega

lemma four_le_gammaR2_P7 : 4 ≤ gammaR2 (pathGraph 7) := by
  refine le_gammaR2 fun f hf => ?_
  have h0 := rainbow_leaf hf 0 1 (by decide)
  have h1 := rainbow_ineq hf 1 0 2 (by decide)
  have h2 := rainbow_ineq hf 2 1 3 (by decide)
  have h3 := rainbow_ineq hf 3 2 4 (by decide)
  have h4 := rainbow_ineq hf 4 3 5 (by decide)
  have h5 := rainbow_ineq hf 5 4 6 (by decide)
  have h6 := rainbow_leaf hf 6 5 (by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 4 ≤ (f 0).card + ((f 1).card + ((f 2).card + ((f 3).card + ((f 4).card +
    ((f 5).card + ((f 6).card + 0))))))
  omega

lemma three_le_gammaR_P4 : 3 ≤ gammaR (pathGraph 4) := by
  refine le_gammaR fun f hf => ?_
  have nb0 : ∀ u, (pathGraph 4).Adj 0 u → u = 1 := by decide
  have nb1 : ∀ u, (pathGraph 4).Adj 1 u → u = 0 ∨ u = 2 := by decide
  have nb2 : ∀ u, (pathGraph 4).Adj 2 u → u = 1 ∨ u = 3 := by decide
  have nb3 : ∀ u, (pathGraph 4).Adj 3 u → u = 2 := by decide
  have h0 : f 0 = 0 → f 1 = 2 := fun e => by
    obtain ⟨u, hu, h⟩ := hf.2 0 e
    rwa [nb0 u hu] at h
  have h1 : f 1 = 0 → f 0 = 2 ∨ f 2 = 2 := fun e => by
    obtain ⟨u, hu, h⟩ := hf.2 1 e
    rcases nb1 u hu with rfl | rfl
    · exact .inl h
    · exact .inr h
  have h2 : f 2 = 0 → f 1 = 2 ∨ f 3 = 2 := fun e => by
    obtain ⟨u, hu, h⟩ := hf.2 2 e
    rcases nb2 u hu with rfl | rfl
    · exact .inl h
    · exact .inr h
  have h3 : f 3 = 0 → f 2 = 2 := fun e => by
    obtain ⟨u, hu, h⟩ := hf.2 3 e
    rwa [nb3 u hu] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 3 ≤ f 0 + (f 1 + (f 2 + (f 3 + 0)))
  omega

instance (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (f : V → ℕ) (v : V) :
    Decidable (Undefended G f v) := by unfold Undefended; infer_instance

instance [DecidableEq V] [Fintype V] (f f' : V → ℕ) (v w : V) : Decidable (IsMove f f' v w) := by
  unfold IsMove; infer_instance

lemma gammaWR_P4_le : gammaWR (pathGraph 4) ≤ 2 := by
  refine (gammaWR_le ![0, 1, 1, 0] ⟨by decide, ?_⟩).trans (by decide)
  intro v hv
  fin_cases v
  · exact ⟨1, by decide, by decide, ![1, 0, 1, 0], by decide, by decide⟩
  · exact absurd hv (by decide)
  · exact absurd hv (by decide)
  · exact ⟨2, by decide, by decide, ![0, 1, 0, 1], by decide, by decide⟩

lemma gammaWR_P7_le : gammaWR (pathGraph 7) ≤ 3 := by
  refine (gammaWR_le ![0, 1, 0, 1, 0, 1, 0] ⟨by decide, ?_⟩).trans (by decide)
  intro v hv
  fin_cases v
  · exact ⟨1, by decide, by decide, ![1, 0, 0, 1, 0, 1, 0], by decide, by decide⟩
  · exact absurd hv (by decide)
  · exact ⟨3, by decide, by decide, ![0, 1, 1, 0, 0, 1, 0], by decide, by decide⟩
  · exact absurd hv (by decide)
  · exact ⟨3, by decide, by decide, ![0, 1, 0, 0, 1, 1, 0], by decide, by decide⟩
  · exact absurd hv (by decide)
  · exact ⟨5, by decide, by decide, ![0, 1, 0, 1, 0, 0, 1], by decide, by decide⟩

/-! ## Membership in the families -/

/-- Attaching a graph at a vertex of a path, when the result is a longer path. -/
def pathIso (m k : ℕ) (H : SimpleGraph (Fin k)) (x : Fin m) (y : Fin k)
    (h : ∀ a b, (attach (pathGraph m) H x y).Adj a b ↔
      (pathGraph (m + k)).Adj (finSumFinEquiv a) (finSumFinEquiv b)) :
    attach (pathGraph m) H x y ≃g pathGraph (m + k) where
  toEquiv := finSumFinEquiv
  map_rel_iff' := fun {a b} => (h a b).symm

instance (m k : ℕ) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (x : Fin m) (y : Fin k) :
    DecidableRel (attach (pathGraph m) H x y).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable ((pathGraph m).Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl a, .inr b => inferInstanceAs (Decidable (a = x ∧ b = y))
  | .inr b, .inl a => inferInstanceAs (Decidable (a = x ∧ b = y))

lemma leaf0 : IsLeaf (pathGraph 3) 0 := ⟨1, by decide, by decide⟩
lemma leaf2 : IsLeaf (pathGraph 3) 2 := ⟨1, by decide, by decide⟩

/-- An end vertex of `P₃` meets the printed hypothesis of `O₄`/`T₄`. -/
lemma op4_hyp : ¬ IsSupport (pathGraph 3) 2 ∧
    ∃ z, (pathGraph 3).Adj 2 z ∧ IsStrongSupport (pathGraph 3) z := by
  refine ⟨?_, 1, by decide, 0, 2, by decide, ⟨by decide, leaf0⟩, by decide, leaf2⟩
  rintro ⟨u, hu, w, hw, huniq⟩
  have nb : ∀ u, (pathGraph 3).Adj 2 u → u = 1 := by decide
  have h1 := nb u hu
  subst h1
  have a := huniq 0 (by decide)
  have b := huniq 2 (by decide)
  exact absurd (a.trans b.symm) (by decide)

theorem P4_mem_T {ex : Bool} {A : Set ℕ} (hA : 4 ∈ A) : FamT ex A (Fin 4) (pathGraph 4) :=
  (FamT.op4 2 hA .base op4_hyp.1 op4_hyp.2).iso (pathIso 3 1 ⊥ 2 0 (by decide))

theorem P4_mem_F {ex : Bool} {A : Set ℕ} (hA : 4 ∈ A) : FamF ex A (Fin 4) (pathGraph 4) :=
  (FamF.op4 2 hA .base op4_hyp.1 op4_hyp.2).iso (pathIso 3 1 ⊥ 2 0 (by decide))

lemma last_mem_W3_P3 : (2 : Fin 3) ∈ W3 (pathGraph 3) := by
  have hf : Is2rDF (pathGraph 3) ![{0}, ∅, {1}] := by unfold Is2rDF; decide
  refine ⟨_, hf, le_antisymm ?_ (gammaR2_le _ hf), by decide⟩
  exact le_trans (by decide) two_le_gammaR2_P3

lemma last_mem_W3_P5 : (4 : Fin 5) ∈ W3 (pathGraph 5) := by
  have hf : Is2rDF (pathGraph 5) ![{0}, ∅, {1}, ∅, {0}] := by unfold Is2rDF; decide
  refine ⟨_, hf, le_antisymm ?_ (gammaR2_le _ hf), by decide⟩
  exact le_trans (by decide) three_le_gammaR2_P5

theorem P5_mem_T {ex : Bool} {A : Set ℕ} (hA : 2 ∈ A) : FamT ex A (Fin 5) (pathGraph 5) :=
  (FamT.op2 2 hA .base last_mem_W3_P3).iso (pathIso 3 2 (pathGraph 2) 2 0 (by decide))

theorem P7_mem_T {ex : Bool} {A : Set ℕ} (hA : 2 ∈ A) : FamT ex A (Fin 7) (pathGraph 7) :=
  (FamT.op2 4 hA (P5_mem_T hA) last_mem_W3_P5).iso (pathIso 5 2 (pathGraph 2) 4 0 (by decide))

/-! ## A ten-vertex tree in `ℱ` that uses only `T₂` and `T₃`

Vertices `0, 1, 2` are the initial `P₃` (center `1`).  `T₃` at `1` adds `3 - 4 - 5` (center `4`),
`T₂` at the leaf `3` adds `6 - 7`, and `T₂` at the leaf `5` adds `8 - 9`. -/

/-- Graph on `Fin n` with the listed edges. -/
def gOf (n : ℕ) (E : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (E : List (Fin n × Fin n)) : DecidableRel (gOf n E).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E)))

def G6 : SimpleGraph (Fin 6) := gOf 6 [(0, 1), (1, 2), (3, 4), (4, 5), (1, 4)]
def G8 : SimpleGraph (Fin 8) := gOf 8 [(0, 1), (1, 2), (3, 4), (4, 5), (1, 4), (3, 6), (6, 7)]
def G10 : SimpleGraph (Fin 10) :=
  gOf 10 [(0, 1), (1, 2), (3, 4), (4, 5), (1, 4), (3, 6), (6, 7), (5, 8), (8, 9)]

instance : DecidableRel G6.Adj := inferInstanceAs (DecidableRel (gOf _ _).Adj)
instance : DecidableRel G8.Adj := inferInstanceAs (DecidableRel (gOf _ _).Adj)
instance : DecidableRel G10.Adj := inferInstanceAs (DecidableRel (gOf _ _).Adj)

instance (m k : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (x : Fin m) (y : Fin k) : DecidableRel (attach G H x y).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl a, .inr b => inferInstanceAs (Decidable (a = x ∧ b = y))
  | .inr b, .inl a => inferInstanceAs (Decidable (a = x ∧ b = y))

def sumIso {m k : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin k)) (x : Fin m) (y : Fin k)
    (K : SimpleGraph (Fin (m + k)))
    (h : ∀ a b, (attach G H x y).Adj a b ↔ K.Adj (finSumFinEquiv a) (finSumFinEquiv b)) :
    attach G H x y ≃g K where
  toEquiv := finSumFinEquiv
  map_rel_iff' := fun {a b} => (h a b).symm

lemma gammaR_le [Fintype V] {G : SimpleGraph V} (f : V → ℕ) (hf : IsRDF G f) :
    gammaR G ≤ ∑ v, f v := Nat.sInf_le ⟨f, hf, rfl⟩

/-- Any function on `P₃` that defends both end vertices has weight at least `2`. -/
lemma almost_bound {ex : Bool} (f : Fin 3 → ℕ)
    (hf : ∀ x, x ≠ 1 → f x = 0 → DefendedAt ex (pathGraph 3) 1 f x) : 2 ≤ ∑ x, f x := by
  have nb0 : ∀ u, (pathGraph 3).Adj 0 u → u = 1 := by decide
  have nb2 : ∀ u, (pathGraph 3).Adj 2 u → u = 1 := by decide
  have end0 : f 0 = 0 → 1 ≤ f 1 := fun e => by
    obtain ⟨w, hw, hp, _⟩ := hf 0 (by decide) e
    rwa [nb0 w hw] at hp
  have end2 : f 2 = 0 → 1 ≤ f 1 := fun e => by
    obtain ⟨w, hw, hp, _⟩ := hf 2 (by decide) e
    rwa [nb2 w hw] at hp
  have both : f 0 = 0 → f 2 = 0 → 2 ≤ f 1 := fun e0 e2 => by
    obtain ⟨w, hw, hp, f', ⟨_, h1, h3⟩, hu⟩ := hf 0 (by decide) e0
    obtain rfl := nb0 w hw
    by_contra hlt
    refine hu ⟨2, fun _ => by decide, (h3 2 (by decide) (by decide)).trans e2, ?_⟩
    rintro ⟨x, hx, hpos⟩
    rw [nb2 x hx] at hpos
    omega
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 2 ≤ f 0 + (f 1 + (f 2 + 0))
  omega

/-- A Roman dominating function at a vertex with one neighbor. -/
lemma rdf1 {G : SimpleGraph V} {f : V → ℕ} (hf : IsRDF G f) (v a : V)
    (h : ∀ u, G.Adj v u → u = a) : f v = 0 → f a = 2 := fun e => by
  obtain ⟨u, hu, h2⟩ := hf.2 v e
  rwa [h u hu] at h2

/-- A Roman dominating function at a vertex with two neighbors. -/
lemma rdf2 {G : SimpleGraph V} {f : V → ℕ} (hf : IsRDF G f) (v a b : V)
    (h : ∀ u, G.Adj v u → u = a ∨ u = b) : f v = 0 → f a = 2 ∨ f b = 2 := fun e => by
  obtain ⟨u, hu, h2⟩ := hf.2 v e
  rcases h u hu with rfl | rfl
  · exact .inl h2
  · exact .inr h2

lemma two_le_gammaWR_P3 : 2 ≤ gammaWR (pathGraph 3) := by
  refine le_csInf ⟨_, fun _ => 2, ⟨fun _ => le_rfl, fun v hv => absurd hv two_ne_zero⟩, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  refine almost_bound (ex := false) f fun x _ hx => ?_
  obtain ⟨w, hw, hp, f', hm, hu⟩ := hf.2 x hx
  exact ⟨w, hw, hp, f', hm, fun ⟨u, _, h⟩ => hu ⟨u, h⟩⟩

lemma center_mem_W2 (ex : Bool) : (1 : Fin 3) ∈ W2 ex (pathGraph 3) := by
  have hle : gammaWR (pathGraph 3) ≤ 2 := by
    refine (gammaWR_le ![0, 2, 0] ⟨by decide, ?_⟩).trans (by decide)
    intro v hv
    fin_cases v
    · exact ⟨1, by decide, by decide, ![1, 1, 0], by decide, by decide⟩
    · exact absurd hv (by decide)
    · exact ⟨1, by decide, by decide, ![0, 1, 1], by decide, by decide⟩
  have h2 : gammaWR (pathGraph 3) = 2 := le_antisymm hle two_le_gammaWR_P3
  have hmem : ∃ f : Fin 3 → ℕ, (∀ x, f x ≤ 2) ∧
      (∀ x, x ≠ 1 → f x = 0 → DefendedAt ex (pathGraph 3) 1 f x) ∧ ∑ x, f x = 2 := by
    have hne : ∀ x : Fin 3, x ≠ 1 → (![1, 0, 1] : Fin 3 → ℕ) x ≠ 0 := by decide
    exact ⟨![1, 0, 1], by decide, fun x hx h => absurd h (hne x hx), by decide⟩
  rw [W2, Set.mem_ofPred_eq, h2]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ ?_)
  rintro _ ⟨f, _, hf, rfl⟩
  exact almost_bound f hf

lemma center_mem_W4 : (1 : Fin 3) ∈ W4 (pathGraph 3) := by
  have key : ∀ f : Fin 3 → ℕ, (∀ x, x ≠ 1 → f x = 0 → ∃ y, (pathGraph 3).Adj x y ∧ f y = 2) →
      2 ≤ ∑ x, f x := by
    intro f hf
    have nb0 : ∀ u, (pathGraph 3).Adj 0 u → u = 1 := by decide
    have nb2 : ∀ u, (pathGraph 3).Adj 2 u → u = 1 := by decide
    have h0 : f 0 = 0 → f 1 = 2 := fun e => by
      obtain ⟨u, hu, h⟩ := hf 0 (by decide) e
      rwa [nb0 u hu] at h
    have h2 : f 2 = 0 → f 1 = 2 := fun e => by
      obtain ⟨u, hu, h⟩ := hf 2 (by decide) e
      rwa [nb2 u hu] at h
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change 2 ≤ f 0 + (f 1 + (f 2 + 0))
    omega
  have hR : gammaR (pathGraph 3) = 2 := by
    refine le_antisymm ((gammaR_le ![0, 2, 0] ⟨by decide, by decide⟩).trans (by decide)) ?_
    exact le_gammaR fun f hf => key f fun x _ hx => hf.2 x hx
  have hmem : ∃ f : Fin 3 → ℕ, (∀ x, f x ≤ 2) ∧
      (∀ x, x ≠ 1 → f x = 0 → ∃ y, (pathGraph 3).Adj x y ∧ f y = 2) ∧ ∑ x, f x = 2 :=
    ⟨![1, 0, 1], by decide, by decide, by decide⟩
  rw [W4, Set.mem_ofPred_eq, hR]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ ?_)
  rintro _ ⟨f, _, hf, rfl⟩
  exact key f hf

lemma four_le_gammaR_G6 : 4 ≤ gammaR G6 := by
  refine le_gammaR fun f hf => ?_
  have h0 := rdf1 hf 0 1 (by decide)
  have h2 := rdf1 hf 2 1 (by decide)
  have h3 := rdf1 hf 3 4 (by decide)
  have h5 := rdf1 hf 5 4 (by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 4 ≤ f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + 0)))))
  omega

lemma five_le_gammaR_G8 : 5 ≤ gammaR G8 := by
  refine le_gammaR fun f hf => ?_
  have h0 := rdf1 hf 0 1 (by decide)
  have h2 := rdf1 hf 2 1 (by decide)
  have h5 := rdf1 hf 5 4 (by decide)
  have h6 := rdf2 hf 6 3 7 (by decide)
  have h7 := rdf1 hf 7 6 (by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 5 ≤ f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0)))))))
  omega

lemma six_le_gammaR_G10 : 6 ≤ gammaR G10 := by
  refine le_gammaR fun f hf => ?_
  have h0 := rdf1 hf 0 1 (by decide)
  have h2 := rdf1 hf 2 1 (by decide)
  have h6 := rdf2 hf 6 3 7 (by decide)
  have h7 := rdf1 hf 7 6 (by decide)
  have h8 := rdf2 hf 8 5 9 (by decide)
  have h9 := rdf1 hf 9 8 (by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 6 ≤ f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0)))))))))
  omega

lemma leaf_mem_W5_G6 : (3 : Fin 6) ∈ W5 G6 := by
  have hf : IsRDF G6 ![0, 2, 0, 1, 0, 1] := ⟨by decide, by decide⟩
  exact ⟨_, hf, le_antisymm (le_trans (by decide) four_le_gammaR_G6) (gammaR_le _ hf), by decide⟩

lemma leaf_mem_W5_G8 : (5 : Fin 8) ∈ W5 G8 := by
  have hf : IsRDF G8 ![0, 2, 0, 0, 0, 1, 2, 0] := ⟨by decide, by decide⟩
  exact ⟨_, hf, le_antisymm (le_trans (by decide) five_le_gammaR_G8) (gammaR_le _ hf), by decide⟩

theorem G10_mem_F {ex : Bool} {A : Set ℕ} (h2 : 2 ∈ A) (h3 : 3 ∈ A) : FamF ex A (Fin 10) G10 := by
  have s6 : FamF ex A (Fin 6) G6 :=
    (FamF.op3 1 h3 .base ⟨center_mem_W2 ex, center_mem_W4⟩).iso
      (sumIso (pathGraph 3) (pathGraph 3) 1 1 G6 (by decide))
  have s8 : FamF ex A (Fin 8) G8 :=
    (FamF.op2 3 h2 s6 leaf_mem_W5_G6).iso (sumIso G6 (pathGraph 2) 3 0 G8 (by decide))
  exact (FamF.op2 5 h2 s8 leaf_mem_W5_G8).iso (sumIso G8 (pathGraph 2) 5 0 G10 (by decide))

lemma gammaWR_G10_le : gammaWR G10 ≤ 5 := by
  refine (gammaWR_le ![0, 2, 0, 0, 1, 0, 1, 0, 1, 0] ⟨by decide, ?_⟩).trans (by decide)
  intro v hv
  fin_cases v
  · exact ⟨1, by decide, by decide, ![1, 1, 0, 0, 1, 0, 1, 0, 1, 0], by decide, by decide⟩
  · exact absurd hv (by decide)
  · exact ⟨1, by decide, by decide, ![0, 1, 1, 0, 1, 0, 1, 0, 1, 0], by decide, by decide⟩
  · exact ⟨4, by decide, by decide, ![0, 2, 0, 1, 0, 0, 1, 0, 1, 0], by decide, by decide⟩
  · exact absurd hv (by decide)
  · exact ⟨4, by decide, by decide, ![0, 2, 0, 0, 0, 1, 1, 0, 1, 0], by decide, by decide⟩
  · exact absurd hv (by decide)
  · exact ⟨6, by decide, by decide, ![0, 2, 0, 0, 1, 0, 0, 1, 1, 0], by decide, by decide⟩
  · exact absurd hv (by decide)
  · exact ⟨8, by decide, by decide, ![0, 2, 0, 0, 1, 0, 1, 0, 0, 1], by decide, by decide⟩

lemma G10_isTree : G10.IsTree := by
  rw [isTree_iff_connected_and_card]
  constructor
  · have a01 : G10.Adj 0 1 := by decide
    have a21 : G10.Adj 2 1 := by decide
    have a41 : G10.Adj 4 1 := by decide
    have a34 : G10.Adj 3 4 := by decide
    have a54 : G10.Adj 5 4 := by decide
    have a63 : G10.Adj 6 3 := by decide
    have a76 : G10.Adj 7 6 := by decide
    have a85 : G10.Adj 8 5 := by decide
    have a98 : G10.Adj 9 8 := by decide
    have r4 := a41.reachable
    have r3 := a34.reachable.trans r4
    have r5 := a54.reachable.trans r4
    have r6 := a63.reachable.trans r3
    have r8 := a85.reachable.trans r5
    have key : ∀ v, G10.Reachable v 1 := by
      intro v
      fin_cases v
      exacts [a01.reachable, Reachable.refl _, a21.reachable, r3, r4, r5, r6,
        a76.reachable.trans r6, r8, a98.reachable.trans r8]
    exact ⟨fun u v => (key u).trans (key v).symm⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    decide

/-! ## The printed theorems -/

/-- The "if" half of Theorem 3.7 for the family built with the operations numbered in `A`. -/
def SufficiencyT (ex : Bool) (A : Set ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree → 3 ≤ Fintype.card V →
    FamT ex A V G → gammaWR G = gammaR2 G

/-- The "if" half of Theorem 4.6 for the family built with the operations numbered in `A`. -/
def SufficiencyF (ex : Bool) (A : Set ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree → 3 ≤ Fintype.card V →
    FamF ex A V G → gammaWR G = gammaR G

/-- Any family that contains operation `O₄` as printed contains `P₄`. -/
theorem not_sufficiencyT_of_op4 {ex : Bool} {A : Set ℕ} (hA : 4 ∈ A) : ¬ SufficiencyT ex A := fun h => by
  have e := h (Fin 4) (pathGraph 4) (isTree_pathGraph_add_one 3) (by decide) (P4_mem_T hA)
  have := three_le_gammaR2_P4
  have := gammaWR_P4_le
  omega

/-- Independently of `O₄` and of Definition 2.6: operation `O₂` alone already produces `P₇`. -/
theorem not_sufficiencyT_of_op2 {ex : Bool} {A : Set ℕ} (hA : 2 ∈ A) : ¬ SufficiencyT ex A := fun h => by
  have e := h (Fin 7) (pathGraph 7) (isTree_pathGraph_add_one 6) (by decide) (P7_mem_T hA)
  have := four_le_gammaR2_P7
  have := gammaWR_P7_le
  omega

/-- Independently of `T₄`: operations `T₂` and `T₃` already produce a bad ten-vertex tree. -/
theorem not_sufficiencyF_of_op2_op3 {ex : Bool} {A : Set ℕ} (h2 : 2 ∈ A) (h3 : 3 ∈ A) : ¬ SufficiencyF ex A :=
  fun h => by
    have e := h (Fin 10) G10 G10_isTree (by decide) (G10_mem_F h2 h3)
    have := six_le_gammaR_G10
    have := gammaWR_G10_le
    omega

theorem not_sufficiencyF_of_op4 {ex : Bool} {A : Set ℕ} (hA : 4 ∈ A) : ¬ SufficiencyF ex A := fun h => by
  have e := h (Fin 4) (pathGraph 4) (isTree_pathGraph_add_one 3) (by decide) (P4_mem_F hA)
  have := three_le_gammaR_P4
  have := gammaWR_P4_le
  omega

/-- **Theorem 3.7 as printed is false.** -/
theorem theorem_3_7_as_printed_is_false :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree → 3 ≤ Fintype.card V →
      (gammaWR G = gammaR2 G ↔ FamT false Set.univ V G) :=
  fun h => not_sufficiencyT_of_op4 (Set.mem_univ 4) fun V _ G hG hV => (h V G hG hV).2

/-- Theorem 3.7 stays false after dropping `O₄` and for both readings of Definition 2.6. -/
theorem theorem_3_7_without_op4_is_false (ex : Bool) : ¬ SufficiencyT ex {1, 2, 3, 5} :=
  not_sufficiencyT_of_op2 (by simp)

/-- Theorem 4.6 stays false after dropping `T₄` and for both readings of Definition 2.6. -/
theorem theorem_4_6_without_op4_is_false (ex : Bool) : ¬ SufficiencyF ex {1, 2, 3, 5} :=
  not_sufficiencyF_of_op2_op3 (by simp) (by simp)

/-- **Theorem 4.6 as printed is false.** -/
theorem theorem_4_6_as_printed_is_false :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree → 3 ≤ Fintype.card V →
      (gammaWR G = gammaR G ↔ FamF false Set.univ V G) :=
  fun h => not_sufficiencyF_of_op4 (Set.mem_univ 4) fun V _ G hG hV => (h V G hG hV).2

end WeakRomanAudit
