import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Extremal Sombor Index under Connectivity Constraints (ARXM-30088)

Formalization in Lean 4 of the extremal graph theorems solving the open problem of
Hayat and Rehman (MATCH 89, 2023) on the Sombor index of graphs with vertex connectivity
or edge connectivity at most `k`, following Hechao Liu (arXiv:2208.11124v1).

## Main definitions
* `SomborIndex.somborIndex`: `SO(G) = ∑ uv ∈ E(G), √(d(u)^2 + d(v)^2)`.
* `SomborIndex.IsVertexConnected`: `k`-vertex-connectivity (`k < |V|` and removing `< k`
  vertices leaves a connected induced subgraph).
* `SomborIndex.knk`: the extremal graph `K_n^k = (K_1 ∪ K_{n-k-1}) ∨ K_k` on `Fin n`.
* `SomborIndex.somborMaxBound`: closed-form upper bound for `SO(G)`.
* `SomborIndex.somborMinBound`: closed-form lower bound `2√2(n - 3) + 2√5` for `n ≥ 3`.

## Main theorems
* `SomborIndex.whitney_connectivity`: `G.IsVertexConnected k → G.IsEdgeConnected k`.
* `SomborIndex.lemma_2_2_inc` & `SomborIndex.lemma_2_2_dec`: monotonicity of
  `√(x^2 + y^2) - √((x - a)^2 + y^2)`.
* `SomborIndex.somborIndex_lt_of_lt` (Lemma 2.3): adding edges strictly increases `SO`.
* `SomborIndex.lemma_2_4`: moving all private neighbors `N(u) \ N(v)` to `v` when
  `d(u) ≤ d(v)` and `¬ G.Adj u v` strictly increases `SO`.
* `SomborIndex.theorem_2_5`: shifting unbalanced cliques to `K_1 ∨ H_k ∨ K_{n-k-1}` increases `SO`.
* `SomborIndex.theorem_2_6` & `SomborIndex.corollary_2_7`: maximum Sombor index and unique
  extremal graph `K_n^k` among graphs with `κ(G) ≤ k` (resp. `κ'(G) ≤ k`).
* `SomborIndex.tree_somborIndex_ge` (Lemma 2.1): minimum Sombor index among trees is
  uniquely attained by `P_n`.
* `SomborIndex.theorem_2_8` & `SomborIndex.corollary_2_9`: minimum Sombor index and unique
  extremal graph `P_n` among connected graphs (`n ≥ 3`) with `κ(G) ≤ k` (resp. `κ'(G) ≤ k`),
  plus `theorem_2_8_all_n` for all `n ≥ 1`.
* `SomborIndex.hayat_rehman_counterexample`: monotonicity failure and exact 18-vertex graph
  counterexample for the α-operation of Hayat and Rehman (Section 3 of arXiv:2208.11124v1).
-/

open Finset

namespace SomborIndex

section Definitions

variable {V : Type*} [Fintype V]

/-- Symmetric edge weight `√(d(u)^2 + d(v)^2)` for the Sombor index. -/
noncomputable def edgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)

lemma edgeWeight_comm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeWeight G u v = edgeWeight G v u := by
  simp only [edgeWeight, add_comm]

lemma edgeWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    0 ≤ edgeWeight G u v :=
  Real.sqrt_nonneg _

lemma edgeWeight_pos_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : 0 < edgeWeight G u v := by
  rw [edgeWeight, Real.sqrt_pos]
  have hu : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨v, (G.mem_neighborFinset u v).mpr h⟩
  positivity

/-- The Sombor index `SO(G) = ∑_{uv ∈ E(G)} √(d(u)^2 + d(v)^2)`. -/
noncomputable def somborIndex (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeWeight G, edgeWeight_comm G⟩ e

lemma somborIndex_nonneg (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    0 ≤ somborIndex G :=
  Finset.sum_nonneg fun e _ => by
    induction e with | h u v => exact edgeWeight_nonneg G u v

private lemma decidable_eq {p : Prop} (a b : Decidable p) : a = b := by
  cases a with
  | isFalse ha => cases b with | isFalse hb => rfl | isTrue hb => exact absurd hb ha
  | isTrue ha => cases b with | isFalse hb => exact absurd ha hb | isTrue hb => rfl

/-- `somborIndex` is invariant under graph equality regardless of `DecidableRel` instances. -/
lemma somborIndex_eq_of_eq [DecidableEq V] {G H : SimpleGraph V}
    [instG : DecidableRel G.Adj] [instH : DecidableRel H.Adj]
    (h : G = H) : somborIndex G = somborIndex H := by
  subst h
  have hi : instG = instH := funext fun x => funext fun y => decidable_eq _ _
  subst hi
  rfl

/-- Express the Sombor index as half the sum over ordered adjacent pairs `(u, v)`. -/
theorem somborIndex_eq_half_sum (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    somborIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u, edgeWeight G u v := by
  have hdart_left :
      ∑ d : G.Dart, edgeWeight G d.fst d.snd =
        ∑ u : V, ∑ v ∈ G.neighborFinset u, edgeWeight G u v := by
    have hbij : ∑ d : G.Dart, edgeWeight G d.fst d.snd =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2),
          edgeWeight G p.1 p.2 := by
      refine Finset.sum_bij (fun d _ => (d.fst, d.snd))
        (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
        (fun d₁ _ d₂ _ h => by
          cases d₁; cases d₂
          simp only [Prod.mk.injEq] at h
          congr 1; ext <;> [exact h.1; exact h.2])
        (fun p hp => by
          have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
          exact ⟨⟨p, hadj⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  have hdart_right :
      ∑ d : G.Dart, edgeWeight G d.fst d.snd = 2 * somborIndex G := by
    rw [somborIndex, Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset G.Dart)) (t := G.edgeFinset)
      (g := SimpleGraph.Dart.edge)
      (fun d _ => G.mem_edgeFinset.mpr d.edge_mem)
      (f := fun d : G.Dart => edgeWeight G d.fst d.snd)
    rw [← hfib]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e with | h u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hne : u ≠ v := hadj.ne
    let d₁ : G.Dart := ⟨(u, v), hadj⟩
    let d₂ : G.Dart := ⟨(v, u), hadj.symm⟩
    have hset : Finset.univ.filter (fun d : G.Dart => d.edge = s(u, v)) = {d₁, d₂} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hd
        have h' : s(d.fst, d.snd) = s(u, v) := hd
        rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; ext <;> assumption
        · right; ext <;> assumption
      · rintro (rfl | rfl) <;> simp [d₁, d₂, Sym2.eq_swap]
    have hd12 : d₁ ≠ d₂ := fun h => hne (congrArg (fun d => d.fst) h)
    rw [hset, Finset.sum_pair hd12]
    simp only [Sym2.lift_mk, d₁, d₂, edgeWeight_comm]
    ring
  linarith

/-- Graph isomorphisms preserve the Sombor index. -/
theorem iso_somborIndex_eq {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : somborIndex G = somborIndex H := by
  rw [somborIndex_eq_half_sum, somborIndex_eq_half_sum]
  congr 1
  refine Finset.sum_equiv e.toEquiv (fun _ => by simp) fun u _ => ?_
  refine Finset.sum_equiv e.toEquiv (fun v => by
    simp only [SimpleGraph.mem_neighborFinset]
    exact e.map_rel_iff.symm) fun v _ => ?_
  change edgeWeight G u v = edgeWeight H (e u) (e v)
  simp only [edgeWeight, e.degree_eq]

/-- `G` is `k`-vertex-connected (`k < |V|` and deleting fewer than `k` vertices
leaves a connected induced subgraph). -/
def IsVertexConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

lemma isVertexConnected_anti {G : SimpleGraph V} {m k : ℕ} (hmk : m ≤ k)
    (hk : IsVertexConnected G k) : IsVertexConnected G m :=
  ⟨lt_of_le_of_lt hmk hk.1, fun S hSm => hk.2 S (lt_of_lt_of_le hSm hmk)⟩

lemma not_isVertexConnected_card (G : SimpleGraph V) :
    ¬ IsVertexConnected G (Fintype.card V) :=
  fun h => lt_irrefl _ h.1

lemma isVertexConnected_of_iso {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (hk : IsVertexConnected G k) : IsVertexConnected H k := by
  classical
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact hk.1, fun S hS => ?_⟩
  let S' : Finset V := Finset.univ.filter (fun v => e v ∈ S)
  have hS'_sub : S'.image e ⊆ S := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hv).2
  have hS' : S'.card < k := by
    have hle : S'.card ≤ S.card := by
      rw [← Finset.card_image_of_injective S' e.injective]
      exact Finset.card_le_card hS'_sub
    exact lt_of_le_of_lt hle hS
  have hiso : G.induce ((S' : Set V)ᶜ) ≃g H.induce ((S : Set W)ᶜ) :=
    { toFun := fun ⟨v, hv⟩ => ⟨e v, fun hmem => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
      invFun := fun ⟨w, hw⟩ => ⟨e.symm w, fun hmem => hw (by
        have := (Finset.mem_filter.mp hmem).2
        simpa using this)⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
      map_rel_iff' := @fun ⟨_, _⟩ ⟨_, _⟩ => e.map_rel_iff }
  exact hiso.connected_iff.mp (hk.2 S' hS')

lemma iso_isVertexConnected_iff {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsVertexConnected G k ↔ IsVertexConnected H k :=
  ⟨isVertexConnected_of_iso e, isVertexConnected_of_iso e.symm⟩

end Definitions

section RealAlgebra

/-- Strict convexity of `t ↦ √(t^2 + y^2)` for `y > 0`. -/
lemma sqrt_sq_add_strictConvex {y t₁ t₂ l : ℝ} (hy : 0 < y) (ht : t₁ ≠ t₂)
    (hl0 : 0 < l) (hl1 : l < 1) :
    Real.sqrt ((l * t₁ + (1 - l) * t₂) ^ 2 + y ^ 2) <
      l * Real.sqrt (t₁ ^ 2 + y ^ 2) + (1 - l) * Real.sqrt (t₂ ^ 2 + y ^ 2) := by
  have h1 : 0 ≤ t₁ ^ 2 + y ^ 2 := by positivity
  have h2 : 0 ≤ t₂ ^ 2 + y ^ 2 := by positivity
  have hprod : (t₁ * t₂ + y ^ 2) < Real.sqrt (t₁ ^ 2 + y ^ 2) * Real.sqrt (t₂ ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_mul h1]
    by_cases hsign : t₁ * t₂ + y ^ 2 ≤ 0
    · have hpos : 0 < Real.sqrt ((t₁ ^ 2 + y ^ 2) * (t₂ ^ 2 + y ^ 2)) :=
        Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity))
      linarith
    · have hsign' : 0 < t₁ * t₂ + y ^ 2 := lt_of_not_ge hsign
      rw [Real.lt_sqrt hsign'.le]
      have hdiff : (t₁ ^ 2 + y ^ 2) * (t₂ ^ 2 + y ^ 2) - (t₁ * t₂ + y ^ 2) ^ 2 =
          y ^ 2 * (t₁ - t₂) ^ 2 := by ring
      have hpos : 0 < y ^ 2 * (t₁ - t₂) ^ 2 :=
        mul_pos (sq_pos_of_pos hy) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
      linarith
  have hrhs_pos : 0 < l * Real.sqrt (t₁ ^ 2 + y ^ 2) + (1 - l) * Real.sqrt (t₂ ^ 2 + y ^ 2) := by
    have hs1 : 0 < Real.sqrt (t₁ ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt (t₂ ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hml : 0 < 1 - l := sub_pos.mpr hl1
    positivity
  rw [Real.sqrt_lt' hrhs_pos]
  have hs1sq : Real.sqrt (t₁ ^ 2 + y ^ 2) ^ 2 = t₁ ^ 2 + y ^ 2 := Real.sq_sqrt h1
  have hs2sq : Real.sqrt (t₂ ^ 2 + y ^ 2) ^ 2 = t₂ ^ 2 + y ^ 2 := Real.sq_sqrt h2
  have hsq_lhs :
      (l * Real.sqrt (t₁ ^ 2 + y ^ 2) + (1 - l) * Real.sqrt (t₂ ^ 2 + y ^ 2)) ^ 2 =
        l ^ 2 * (t₁ ^ 2 + y ^ 2) + (1 - l) ^ 2 * (t₂ ^ 2 + y ^ 2) +
          2 * l * (1 - l) * (Real.sqrt (t₁ ^ 2 + y ^ 2) * Real.sqrt (t₂ ^ 2 + y ^ 2)) := by
    rw [add_sq, mul_pow, mul_pow, hs1sq, hs2sq]
    ring
  have hsq_alg :
      l ^ 2 * (t₁ ^ 2 + y ^ 2) + (1 - l) ^ 2 * (t₂ ^ 2 + y ^ 2) -
        ((l * t₁ + (1 - l) * t₂) ^ 2 + y ^ 2) =
      -(2 * l * (1 - l) * (t₁ * t₂ + y ^ 2)) := by
    ring
  have hml : 0 < 1 - l := sub_pos.mpr hl1
  have hm : 0 < 2 * l * (1 - l) := by positivity
  have hpos := mul_pos hm (sub_pos.mpr hprod)
  linarith

/-- Lemma 2.2 (increasing in `x`): for `a > 0`, `y > 0`, and `x₁ < x₂`,
`√(x₁^2 + y^2) - √((x₁ - a)^2 + y^2) < √(x₂^2 + y^2) - √((x₂ - a)^2 + y^2)`. -/
theorem lemma_2_2_inc {a y x₁ x₂ : ℝ} (ha : 0 < a) (hy : 0 < y) (hx : x₁ < x₂) :
    Real.sqrt (x₁ ^ 2 + y ^ 2) - Real.sqrt ((x₁ - a) ^ 2 + y ^ 2) <
      Real.sqrt (x₂ ^ 2 + y ^ 2) - Real.sqrt ((x₂ - a) ^ 2 + y ^ 2) := by
  have hD : 0 < x₂ - x₁ + a := by linarith
  let l := (x₂ - x₁) / (x₂ - x₁ + a)
  have hl0 : 0 < l := div_pos (sub_pos.mpr hx) hD
  have hl1 : l < 1 := by
    dsimp [l]
    rw [div_lt_one hD]
    linarith
  have ht : x₁ - a ≠ x₂ := by linarith
  have h1 := sqrt_sq_add_strictConvex hy ht hl0 hl1
  have h2 := sqrt_sq_add_strictConvex hy ht (sub_pos.mpr hl1) (by linarith)
  have hne : x₂ - x₁ + a ≠ 0 := hD.ne'
  have heq1 : l * (x₁ - a) + (1 - l) * x₂ = x₁ := by
    dsimp [l]
    field_simp [hne]
    ring
  have heq2 : (1 - l) * (x₁ - a) + (1 - (1 - l)) * x₂ = x₂ - a := by
    dsimp [l]
    field_simp [hne]
    ring
  rw [heq1] at h1
  rw [heq2] at h2
  linarith

/-- Lemma 2.2 (decreasing in `y`): for `a > 0`, `2 * x > a`, and `0 ≤ y₁ < y₂`,
`√(x^2 + y₂^2) - √((x - a)^2 + y₂^2) < √(x^2 + y₁^2) - √((x - a)^2 + y₁^2)`. -/
theorem lemma_2_2_dec {a x y₁ y₂ : ℝ} (ha : 0 < a) (hxa : a < 2 * x)
    (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) :
    Real.sqrt (x ^ 2 + y₂ ^ 2) - Real.sqrt ((x - a) ^ 2 + y₂ ^ 2) <
      Real.sqrt (x ^ 2 + y₁ ^ 2) - Real.sqrt ((x - a) ^ 2 + y₁ ^ 2) := by
  have hnum : 0 < a * (2 * x - a) := mul_pos ha (sub_pos.mpr hxa)
  have hs1x : Real.sqrt (x ^ 2 + y₁ ^ 2) < Real.sqrt (x ^ 2 + y₂ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hs1xa : Real.sqrt ((x - a) ^ 2 + y₁ ^ 2) < Real.sqrt ((x - a) ^ 2 + y₂ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  let s₁ := Real.sqrt (x ^ 2 + y₁ ^ 2) + Real.sqrt ((x - a) ^ 2 + y₁ ^ 2)
  let s₂ := Real.sqrt (x ^ 2 + y₂ ^ 2) + Real.sqrt ((x - a) ^ 2 + y₂ ^ 2)
  have hs₁_pos : 0 < s₁ := by
    dsimp [s₁]
    have hx_pos : 0 < Real.sqrt (x ^ 2 + y₁ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [ha, hxa, sq_nonneg y₁])
    have hxa_nn : 0 ≤ Real.sqrt ((x - a) ^ 2 + y₁ ^ 2) := Real.sqrt_nonneg _
    linarith
  have hs_lt : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hs₂_pos : 0 < s₂ := lt_trans hs₁_pos hs_lt
  have hid1 : (Real.sqrt (x ^ 2 + y₁ ^ 2) - Real.sqrt ((x - a) ^ 2 + y₁ ^ 2)) * s₁ =
      a * (2 * x - a) := by
    dsimp [s₁]
    have ha1 : Real.sqrt (x ^ 2 + y₁ ^ 2) ^ 2 = x ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hb1 : Real.sqrt ((x - a) ^ 2 + y₁ ^ 2) ^ 2 = (x - a) ^ 2 + y₁ ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [ha1, hb1]
  have hid2 : (Real.sqrt (x ^ 2 + y₂ ^ 2) - Real.sqrt ((x - a) ^ 2 + y₂ ^ 2)) * s₂ =
      a * (2 * x - a) := by
    dsimp [s₂]
    have ha2 : Real.sqrt (x ^ 2 + y₂ ^ 2) ^ 2 = x ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt ((x - a) ^ 2 + y₂ ^ 2) ^ 2 = (x - a) ^ 2 + y₂ ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [ha2, hb2]
  have hdiv1 : Real.sqrt (x ^ 2 + y₁ ^ 2) - Real.sqrt ((x - a) ^ 2 + y₁ ^ 2) =
      a * (2 * x - a) / s₁ := by
    field_simp [hs₁_pos.ne']
    linarith [hid1]
  have hdiv2 : Real.sqrt (x ^ 2 + y₂ ^ 2) - Real.sqrt ((x - a) ^ 2 + y₂ ^ 2) =
      a * (2 * x - a) / s₂ := by
    field_simp [hs₂_pos.ne']
    linarith [hid2]
  rw [hdiv1, hdiv2]
  exact div_lt_div_of_pos_left hnum hs₁_pos hs_lt

/-- Cauchy-Schwarz inequality `(a + b) / √2 ≤ √(a^2 + b^2)`. -/
lemma add_div_sqrt_two_le_sqrt (a b : ℝ) :
    (a + b) / Real.sqrt 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ h2]
  by_cases hab : a + b ≤ 0
  · have hr : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt 2 := by positivity
    linarith
  · have hab' : 0 < a + b := lt_of_not_ge hab
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a - b)]

/-- Excess bound on a leaf edge `(1, d)` with `d ≥ 2`:
`√5 - 3 / √2 ≤ √(1 + d^2) - (1 + d) / √2`. -/
lemma leaf_edge_excess_le {d : ℝ} (hd : 2 ≤ d) :
    Real.sqrt 5 - 3 / Real.sqrt 2 ≤ Real.sqrt (1 + d ^ 2) - (1 + d) / Real.sqrt 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h1d : 0 < Real.sqrt (1 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < Real.sqrt (1 + d ^ 2) + Real.sqrt 5 := by linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq1d : Real.sqrt (1 + d ^ 2) ^ 2 = 1 + d ^ 2 := Real.sq_sqrt (by positivity)
  have h2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5_lt : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1d_lt : Real.sqrt (1 + d ^ 2) < d + 1 / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hden : Real.sqrt (1 + d ^ 2) + Real.sqrt 5 ≤ (d + 2) * Real.sqrt 2 := by
    nlinarith
  have hrat : (d - 2) / Real.sqrt 2 ≤ (d ^ 2 - 4) / (Real.sqrt (1 + d ^ 2) + Real.sqrt 5) := by
    rcases eq_or_lt_of_le hd with rfl | hgt
    · norm_num
    · have hnum_pos : 0 < d - 2 := sub_pos.mpr hgt
      have hfac : (d ^ 2 - 4) = (d - 2) * (d + 2) := by ring
      rw [hfac, div_le_iff₀ h2]
      have hratio : 1 ≤ ((d + 2) * Real.sqrt 2) / (Real.sqrt (1 + d ^ 2) + Real.sqrt 5) := by
        rw [one_le_div hsum_pos]
        exact hden
      calc
        d - 2 ≤ (d - 2) * (((d + 2) * Real.sqrt 2) / (Real.sqrt (1 + d ^ 2) + Real.sqrt 5)) :=
          le_mul_of_one_le_right hnum_pos.le hratio
        _ = (d - 2) * (d + 2) / (Real.sqrt (1 + d ^ 2) + Real.sqrt 5) * Real.sqrt 2 := by ring
  have hdiff : Real.sqrt (1 + d ^ 2) - Real.sqrt 5 =
      (d ^ 2 - 4) / (Real.sqrt (1 + d ^ 2) + Real.sqrt 5) := by
    field_simp [hsum_pos.ne']
    nlinarith [hsq1d, hsq5]
  rw [← hdiff] at hrat
  have hlin : (1 + d) / Real.sqrt 2 - 3 / Real.sqrt 2 = (d - 2) / Real.sqrt 2 := by
    field_simp [h2.ne']
    ring
  linarith

end RealAlgebra

section SubgraphMonotonicity

variable {V : Type*} [Fintype V]

lemma degree_le_of_le {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) (v : V) : G.degree v ≤ H.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw =>
    (H.mem_neighborFinset v w).mpr (h ((G.mem_neighborFinset v w).mp hw))

lemma edgeWeight_le_of_le {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) (u v : V) : edgeWeight G u v ≤ edgeWeight H u v := by
  apply Real.sqrt_le_sqrt
  have hu : (G.degree u : ℝ) ≤ H.degree u := Nat.cast_le.mpr (degree_le_of_le h u)
  have hv : (G.degree v : ℝ) ≤ H.degree v := Nat.cast_le.mpr (degree_le_of_le h v)
  gcongr

/-- Subgraph monotonicity of the Sombor index. -/
theorem somborIndex_le_of_le [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) : somborIndex G ≤ somborIndex H := by
  rw [somborIndex, somborIndex]
  have hsub : G.edgeFinset ⊆ H.edgeFinset := SimpleGraph.edgeFinset_mono h
  calc
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeWeight G, edgeWeight_comm G⟩ e
        ≤ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e := by
          refine Finset.sum_le_sum fun e _ => ?_
          induction e with | h u v => exact edgeWeight_le_of_le h u v
    _ ≤ ∑ e ∈ H.edgeFinset, Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => ?_
          induction e with | h u v => exact edgeWeight_nonneg H u v

/-- Proper subgraph inclusion strictly increases the Sombor index (generalization of Lemma 2.3). -/
theorem somborIndex_lt_of_lt [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G < H) : somborIndex G < somborIndex H := by
  have hle : G ≤ H := h.le
  have hssub : G.edgeFinset ⊂ H.edgeFinset := SimpleGraph.edgeFinset_strict_mono h
  obtain ⟨e₀, he₀H, he₀G⟩ := Finset.exists_of_ssubset hssub
  have hterm0 : 0 < Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e₀ := by
    induction e₀ with | h u v =>
    exact edgeWeight_pos_of_adj H (H.mem_edgeFinset.mp he₀H)
  have hsum_ge :
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeWeight G, edgeWeight_comm G⟩ e ≤
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e := by
    refine Finset.sum_le_sum fun e _ => ?_
    induction e with | h u v => exact edgeWeight_le_of_le hle u v
  have hsplit := Finset.add_sum_erase H.edgeFinset
    (fun e => Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e) he₀H
  have hsub_erase : G.edgeFinset ⊆ H.edgeFinset.erase e₀ := by
    intro e he
    exact Finset.mem_erase.mpr ⟨fun heq => he₀G (heq ▸ he), hssub.subset he⟩
  have hsum_erase :
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e ≤
        ∑ e ∈ H.edgeFinset.erase e₀, Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_erase fun e _ _ => ?_
    induction e with | h u v => exact edgeWeight_nonneg H u v
  rw [somborIndex, somborIndex]
  linarith

/-- Lemma 2.3: adding a non-edge strictly increases the Sombor index. -/
theorem lemma_2_3 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    somborIndex G < somborIndex (G ⊔ SimpleGraph.edge u v) := by
  classical
  have hlt : G < G ⊔ SimpleGraph.edge u v := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hadj : (G ⊔ SimpleGraph.edge u v).Adj u v := Or.inr ⟨rfl, hne⟩
    rw [← heq] at hadj
    exact hnadj hadj
  exact somborIndex_lt_of_lt hlt

end SubgraphMonotonicity

section Whitney

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Whitney's inequality `κ(G) ≤ κ'(G)`: every `k`-vertex-connected graph is `k`-edge-connected. -/
theorem whitney_connectivity (G : SimpleGraph V) (k : ℕ) (hk : IsVertexConnected G k) :
    G.IsEdgeConnected k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact SimpleGraph.IsEdgeConnected.zero
  · by_contra hnot
    simp only [SimpleGraph.IsEdgeConnected, SimpleGraph.IsEdgeReachable, not_forall] at hnot
    obtain ⟨u, v, s, hs, hnreach⟩ := hnot
    let H := G.deleteEdges s
    let F : Finset (Sym2 V) := Finset.univ.filter (fun e => e ∈ s ∧ e ∈ G.edgeSet)
    have hFs : (↑F : Set (Sym2 V)) ⊆ s := fun e he =>
      (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2.1
    have hFk : F.card < k := by
      have henc : (F.card : ℕ∞) < k := by
        calc
          (F.card : ℕ∞) = (↑F : Set (Sym2 V)).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
          _ ≤ s.encard := Set.encard_le_encard hFs
          _ < k := hs
      exact Nat.cast_lt.mp henc
    let A : Finset V := Finset.univ.filter (fun w => H.Reachable u w)
    let B : Finset V := Aᶜ
    have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
    have hvB : v ∈ B := by
      rw [Finset.mem_compl, Finset.mem_filter]
      exact fun h => hnreach h.2
    have hno_H : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b := by
      intro a ha b hb hadj
      have hru : H.Reachable u a := (Finset.mem_filter.mp ha).2
      have hrb : H.Reachable u b := hru.trans hadj.reachable
      exact (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩)
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_compl.mp hb) ha
    have hAB_card : A.card + B.card = Fintype.card V := Finset.card_add_card_compl A
    let F_cross : Finset (Sym2 V) :=
      F.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b))
    have hFcross_le : F_cross.card ≤ F.card := Finset.card_filter_le _ _
    by_cases hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b
    · have hsub : (A ×ˢ B).image (fun p : V × V => s(p.1, p.2)) ⊆ F_cross := by
        intro e he
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        have hGadj : G.Adj a b := hall a ha b hb
        have hns : s(a, b) ∈ s := by
          by_contra hns
          exact hno_H a ha b hb (SimpleGraph.deleteEdges_adj.mpr ⟨hGadj, hns⟩)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns, hGadj⟩, a, ha, b, hb, rfl⟩
      have hinj : Set.InjOn (fun p : V × V => s(p.1, p.2)) (↑(A ×ˢ B) : Set (V × V)) := by
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h1)
        obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h2)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact False.elim (Finset.disjoint_left.mp hAB_disj ha1 hb2)
      have hprod : A.card * B.card ≤ F_cross.card := by
        calc
          A.card * B.card = (A ×ˢ B).card := (Finset.card_product A B).symm
          _ = ((A ×ˢ B).image (fun p : V × V => s(p.1, p.2))).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ F_cross.card := Finset.card_le_card hsub
      have ha1 : (1 : ℤ) ≤ A.card := by exact_mod_cast (Finset.card_pos.mpr ⟨u, huA⟩)
      have hb1 : (1 : ℤ) ≤ B.card := by exact_mod_cast (Finset.card_pos.mpr ⟨v, hvB⟩)
      have hmul_int : (A.card : ℤ) + B.card ≤ (A.card : ℤ) * B.card + 1 := by nlinarith
      have hmul : A.card + B.card ≤ A.card * B.card + 1 := by exact_mod_cast hmul_int
      have hk_lt : k < Fintype.card V := hk.1
      omega
    · push Not at hall
      obtain ⟨a₀, ha₀, b₀, hb₀, hnadj⟩ := hall
      let pick : Sym2 V → V := fun e =>
        if h : ∃ x ∈ A, ∃ y ∈ B, e = s(x, y) then
          if h.choose = a₀ then h.choose_spec.2.choose else h.choose
        else a₀
      have hpick_mem : ∀ e ∈ F_cross, pick e ∈ e ∧ pick e ≠ a₀ ∧ pick e ≠ b₀ := by
        intro e he
        have heF := (Finset.mem_filter.mp he).1
        have hGedge : e ∈ G.edgeSet := (Finset.mem_filter.mp heF).2.2
        have hex : ∃ x ∈ A, ∃ y ∈ B, e = s(x, y) := (Finset.mem_filter.mp he).2
        dsimp [pick]
        rw [dif_pos hex]
        set x := hex.choose
        have hxA : x ∈ A := hex.choose_spec.1
        set y := hex.choose_spec.2.choose
        have hyB : y ∈ B := hex.choose_spec.2.choose_spec.1
        have heq : e = s(x, y) := hex.choose_spec.2.choose_spec.2
        by_cases hxa : x = a₀
        · rw [if_pos hxa]
          have hyb : y ≠ b₀ := by
            intro hyb
            rw [heq, hxa, hyb] at hGedge
            exact hnadj hGedge
          have hymem : y ∈ e := by rw [heq]; exact Sym2.mem_mk_right x y
          refine ⟨hymem, fun h => Finset.disjoint_left.mp hAB_disj ha₀ (h ▸ hyB), hyb⟩
        · rw [if_neg hxa]
          have hxmem : x ∈ e := by rw [heq]; exact Sym2.mem_mk_left x y
          refine ⟨hxmem, hxa, fun h =>
            Finset.disjoint_left.mp hAB_disj (show hex.choose ∈ A from hxA) (by rw [h]; exact hb₀)⟩
      let S : Finset V := F_cross.image pick
      have hSk : S.card < k :=
        lt_of_le_of_lt Finset.card_image_le (lt_of_le_of_lt hFcross_le hFk)
      have haS : a₀ ∉ S := by
        intro hmem
        obtain ⟨e, he, hpe⟩ := Finset.mem_image.mp hmem
        exact (hpick_mem e he).2.1 hpe
      have hbS : b₀ ∉ S := by
        intro hmem
        obtain ⟨e, he, hpe⟩ := Finset.mem_image.mp hmem
        exact (hpick_mem e he).2.2 hpe
      have hconnS := hk.2 S hSk
      obtain ⟨w⟩ := hconnS.preconnected ⟨a₀, haS⟩ ⟨b₀, hbS⟩
      have hstay : ∀ {p q : ↥((S : Set V)ᶜ)},
          (G.induce ((S : Set V)ᶜ)).Walk p q → p.1 ∈ A → q.1 ∈ A := by
        intro p q walk hpA
        induction walk with
        | nil => exact hpA
        | @cons x y z hadj _ ih =>
          apply ih
          by_contra hyA
          have hyB : y.1 ∈ B := Finset.mem_compl.mpr hyA
          have hGadj : G.Adj x.1 y.1 := hadj
          have hns : s(x.1, y.1) ∈ s := by
            by_contra hns
            exact hno_H x.1 hpA y.1 hyB (SimpleGraph.deleteEdges_adj.mpr ⟨hGadj, hns⟩)
          have hecross : s(x.1, y.1) ∈ F_cross :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns, hGadj⟩, x.1, hpA, y.1, hyB, rfl⟩
          have hmem_e : pick s(x.1, y.1) ∈ s(x.1, y.1) := (hpick_mem _ hecross).1
          have hmem_S : pick s(x.1, y.1) ∈ S := Finset.mem_image.mpr ⟨_, hecross, rfl⟩
          rcases Sym2.mem_iff.mp hmem_e with hpx | hpy
          · exact x.2 (hpx ▸ hmem_S)
          · exact y.2 (hpy ▸ hmem_S)
      exact (Finset.disjoint_left.mp hAB_disj (hstay w ha₀) hb₀)

end Whitney

private lemma not_isEdgeConnected_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hnt : 2 ≤ Fintype.card V)
    {u : V} (hdeg : G.degree u ≤ k) :
    ¬ G.IsEdgeConnected (k + 1) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, huv⟩ := exists_ne u
  intro hec
  simp only [SimpleGraph.IsEdgeConnected, SimpleGraph.IsEdgeReachable] at hec
  let s : Finset (Sym2 V) := (G.neighborFinset u).image (fun w => s(u, w))
  have hs_card : s.card ≤ k := by
    calc
      s.card ≤ (G.neighborFinset u).card := Finset.card_image_le
      _ = G.degree u := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ k := hdeg
  have hs_encard : (↑s : Set (Sym2 V)).encard < ↑(k + 1) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_lt.mpr (by omega)
  have hreach : (G.deleteEdges (↑s : Set (Sym2 V))).Reachable u v := hec u v hs_encard
  obtain ⟨w⟩ := hreach
  have hxy := SimpleGraph.deleteEdges_adj.mp (w.adj_snd (SimpleGraph.Walk.not_nil_of_ne huv.symm))
  exact hxy.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨w.snd, (G.mem_neighborFinset u w.snd).mpr hxy.1, rfl⟩))

section RewiringAndThreeJoin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rewire all neighbors in `M₁ = (N_G(u) \ N_G(v)) \ {v}` from `u` to `v`. -/
def rewirePriv (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : SimpleGraph V where
  Adj x y :=
    let M₁ := (G.neighborFinset u \ G.neighborFinset v).erase v
    (G.Adj x y ∧ ¬ ((x = u ∧ y ∈ M₁) ∨ (y = u ∧ x ∈ M₁))) ∨
      ((x = v ∧ y ∈ M₁) ∨ (y = v ∧ x ∈ M₁))
  symm := ⟨fun x y h => by
    rcases h with ⟨hadj, hnot⟩ | hadd
    · left
      refine ⟨hadj.symm, fun h' => hnot ?_⟩
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
    · right
      rcases hadd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨hadj, _⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · exact G.loopless.irrefl x hadj
    · exact Finset.notMem_erase x _ hx
    · exact Finset.notMem_erase x _ hx⟩

instance instDecidableRelRewirePriv (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (rewirePriv G u v).Adj :=
  fun x y => inferInstanceAs (Decidable (
    (G.Adj x y ∧ ¬ ((x = u ∧ y ∈ (G.neighborFinset u \ G.neighborFinset v).erase v) ∨
        (y = u ∧ x ∈ (G.neighborFinset u \ G.neighborFinset v).erase v))) ∨
      ((x = v ∧ y ∈ (G.neighborFinset u \ G.neighborFinset v).erase v) ∨
        (y = v ∧ x ∈ (G.neighborFinset u \ G.neighborFinset v).erase v))))

lemma rewirePriv_adj_iff (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hnadj : ¬ G.Adj u v) (x y : V) :
    (rewirePriv G u v).Adj x y ↔
      (G.Adj x y ∧ ¬ ((x = u ∧ y ∈ G.neighborFinset u \ G.neighborFinset v) ∨
          (y = u ∧ x ∈ G.neighborFinset u \ G.neighborFinset v))) ∨
        ((x = v ∧ y ∈ G.neighborFinset u \ G.neighborFinset v) ∨
          (y = v ∧ x ∈ G.neighborFinset u \ G.neighborFinset v)) := by
  have hM₁ : (G.neighborFinset u \ G.neighborFinset v).erase v =
      G.neighborFinset u \ G.neighborFinset v :=
    Finset.erase_eq_of_notMem fun hm =>
      hnadj ((G.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp hm).1)
  change ((G.Adj x y ∧ ¬ ((x = u ∧ y ∈ (G.neighborFinset u \ G.neighborFinset v).erase v) ∨
        (y = u ∧ x ∈ (G.neighborFinset u \ G.neighborFinset v).erase v))) ∨
      ((x = v ∧ y ∈ (G.neighborFinset u \ G.neighborFinset v).erase v) ∨
        (y = v ∧ x ∈ (G.neighborFinset u \ G.neighborFinset v).erase v))) ↔ _
  rw [hM₁]

lemma rewirePriv_neighborFinset_u (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (rewirePriv G u v).neighborFinset u = G.neighborFinset u ∩ G.neighborFinset v := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, rewirePriv_adj_iff G hnadj, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (⟨huw, hnot⟩ | ⟨⟨huv, _⟩ | ⟨rfl, hw⟩⟩)
    · refine ⟨huw, ?_⟩
      by_contra hnv
      exact hnot (Or.inl ⟨rfl, Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset u w).mpr huw, (G.mem_neighborFinset v w).not.mpr hnv⟩⟩)
    · exact False.elim (hne huv)
    · exact False.elim (G.loopless.irrefl u
        ((G.mem_neighborFinset u u).mp (Finset.mem_sdiff.mp hw).1))
  · rintro ⟨huw, hvw⟩
    left
    refine ⟨huw, ?_⟩
    rintro (⟨_, hw⟩ | ⟨hwu, _⟩)
    · exact (Finset.mem_sdiff.mp hw).2 ((G.mem_neighborFinset v w).mpr hvw)
    · exact G.loopless.irrefl u (hwu ▸ huw)

lemma rewirePriv_neighborFinset_v (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (rewirePriv G u v).neighborFinset v =
      G.neighborFinset v ∪ (G.neighborFinset u \ G.neighborFinset v) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, rewirePriv_adj_iff G hnadj, Finset.mem_union,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (⟨hvw, _⟩ | ⟨⟨_, hw⟩ | ⟨_, hw⟩⟩)
    · exact Or.inl hvw
    · exact Or.inr hw
    · exact False.elim (hnadj ((G.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp hw).1))
  · rintro (hvw | hw)
    · left
      refine ⟨hvw, ?_⟩
      rintro (⟨hvu, _⟩ | ⟨_, hvn⟩)
      · exact hne hvu.symm
      · exact hnadj ((G.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp hvn).1)
    · right; exact Or.inl ⟨rfl, hw⟩

lemma rewirePriv_degree_other (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hnadj : ¬ G.Adj u v) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (rewirePriv G u v).degree w = G.degree w := by
  let M₁ := G.neighborFinset u \ G.neighborFinset v
  by_cases hw1 : w ∈ M₁
  · have hNw : (rewirePriv G u v).neighborFinset w = insert v ((G.neighborFinset w).erase u) := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, rewirePriv_adj_iff G hnadj, Finset.mem_insert,
        Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨hwz, hnot⟩ | ⟨⟨hwv', _⟩ | ⟨hzv, _⟩⟩)
        · right
          refine ⟨fun hzu => hnot (Or.inr ⟨hzu, hw1⟩), hwz⟩
        · exact False.elim (hwv hwv')
        · left; exact hzv
      · rintro (rfl | ⟨hzu, hwz⟩)
        · right; exact Or.inr ⟨rfl, hw1⟩
        · left
          refine ⟨hwz, ?_⟩
          rintro (⟨hwu', _⟩ | ⟨hzu', _⟩)
          · exact hwu hwu'
          · exact hzu hzu'
    have huNw : u ∈ G.neighborFinset w :=
      (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw1).1).symm
    have hvNw : v ∉ G.neighborFinset w := fun h =>
      (Finset.mem_sdiff.mp hw1).2 ((G.mem_neighborFinset v w).mpr ((G.mem_neighborFinset w v).mp h).symm)
    rw [← (rewirePriv G u v).card_neighborFinset_eq_degree, hNw,
      Finset.card_insert_of_notMem (fun h => hvNw (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem huNw, G.card_neighborFinset_eq_degree]
    have hpos : 0 < G.degree w := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, huNw⟩
    omega
  · have hNw : (rewirePriv G u v).neighborFinset w = G.neighborFinset w := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, rewirePriv_adj_iff G hnadj, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨hwz, _⟩ | ⟨⟨hwv', _⟩ | ⟨_, hwm⟩⟩)
        · exact hwz
        · exact False.elim (hwv hwv')
        · exact False.elim (hw1 hwm)
      · intro hwz
        left
        refine ⟨hwz, ?_⟩
        rintro (⟨hwu', _⟩ | ⟨_, hwm⟩)
        · exact hwu hwu'
        · exact hw1 hwm
    rw [← (rewirePriv G u v).card_neighborFinset_eq_degree, hNw, G.card_neighborFinset_eq_degree]

private lemma finset_inter_union_sdiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t) ∪ (s \ t) = s := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- Lemma 2.4 (precise hypothesis `{u₁, …, u_t} = N_G(u) \ N_G(v)`):
moving all private neighbors of `u` to `v` when `u ≠ v`, `¬ G.Adj u v`,
`G.degree u ≤ G.degree v`, and `N_G(u) \ N_G(v)` is nonempty strictly increases `SO`. -/
theorem lemma_2_4 (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hdeg : G.degree u ≤ G.degree v)
    (hM₁_ne : (G.neighborFinset u \ G.neighborFinset v).Nonempty) :
    somborIndex G < somborIndex (rewirePriv G u v) := by
  let G₁ := rewirePriv G u v
  let M := G.neighborFinset u ∩ G.neighborFinset v
  let M₁ := G.neighborFinset u \ G.neighborFinset v
  let M₂ := G.neighborFinset v \ G.neighborFinset u
  have huM : u ∉ M := fun h => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp h).1)
  have huM₁ : u ∉ M₁ := fun h => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_sdiff.mp h).1)
  have huM₂ : u ∉ M₂ := fun h => hnadj ((G.mem_neighborFinset v u).mp (Finset.mem_sdiff.mp h).1).symm
  have hvM : v ∉ M := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp h).2)
  have hvM₁ : v ∉ M₁ := fun h => hnadj ((G.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp h).1)
  have hvM₂ : v ∉ M₂ := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_sdiff.mp h).1)
  have hNu_G₁ : G₁.neighborFinset u = M := rewirePriv_neighborFinset_u G hne hnadj
  have hNv_G₁ : G₁.neighborFinset v = G.neighborFinset v ∪ M₁ := rewirePriv_neighborFinset_v G hne hnadj
  have hdisj_vM₁ : Disjoint (G.neighborFinset v) M₁ :=
    Finset.disjoint_left.mpr fun w hwv hw1 => (Finset.mem_sdiff.mp hw1).2 hwv
  have hdu_G₁ : G₁.degree u = M.card := by
    rw [← G₁.card_neighborFinset_eq_degree, hNu_G₁]
  have hdv_G₁ : G₁.degree v = G.degree v + M₁.card := by
    rw [← G₁.card_neighborFinset_eq_degree, hNv_G₁, Finset.card_union_of_disjoint hdisj_vM₁,
      G.card_neighborFinset_eq_degree]
  have hdu_split : G.degree u = M.card + M₁.card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsplit : G.neighborFinset u = M ∪ M₁ :=
      (finset_inter_union_sdiff (G.neighborFinset u) (G.neighborFinset v)).symm
    rw [hsplit, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun w h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdeg_other : ∀ {w : V}, w ≠ u → w ≠ v → G₁.degree w = G.degree w :=
    fun hwu hwv => rewirePriv_degree_other G hnadj hwu hwv
  -- Use `somborIndex_eq_half_sum`? Even faster: sum over `edgeFinset` via filter!
  -- Wait: splitting by `u ∈ e`, `v ∈ e`, `u ∉ e ∧ v ∉ e` is instant because `¬ G.Adj u v` and `¬ G₁.Adj u v`!
  have hnadj₁ : ¬ G₁.Adj u v := by
    intro h
    have hvN : v ∈ G₁.neighborFinset u := (G₁.mem_neighborFinset u v).mpr h
    rw [hNu_G₁] at hvN
    exact hvM hvN
  let wG : Sym2 V → ℝ := Sym2.lift ⟨edgeWeight G, edgeWeight_comm G⟩
  let wG₁ : Sym2 V → ℝ := Sym2.lift ⟨edgeWeight G₁, edgeWeight_comm G₁⟩
  -- Split `G.edgeFinset` into `{u ∈ e}`, `{v ∈ e}`, `{u ∉ e ∧ v ∉ e}`
  let Eu := G.edgeFinset.filter (fun e => u ∈ e)
  let Ev := G.edgeFinset.filter (fun e => v ∈ e)
  let Eo := G.edgeFinset.filter (fun e => u ∉ e ∧ v ∉ e)
  let E₁u := G₁.edgeFinset.filter (fun e => u ∈ e)
  let E₁v := G₁.edgeFinset.filter (fun e => v ∈ e)
  let E₁o := G₁.edgeFinset.filter (fun e => u ∉ e ∧ v ∉ e)
  have hEo_eq : E₁o = Eo := by
    ext e
    induction e with | h x y =>
    simp only [E₁o, Eo, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff, not_or]
    constructor
    · rintro ⟨h1, ⟨hux, huy⟩, hvx, hvy⟩
      change (rewirePriv G u v).Adj x y at h1
      rw [rewirePriv_adj_iff G hnadj x y] at h1
      rcases h1 with ⟨hadj, _⟩ | ⟨⟨hxv, _⟩ | ⟨hyv, _⟩⟩
      · exact ⟨hadj, ⟨hux, huy⟩, hvx, hvy⟩
      · exact absurd hxv.symm hvx
      · exact absurd hyv.symm hvy
    · rintro ⟨hadj, ⟨hux, huy⟩, hvx, hvy⟩
      refine ⟨?_, ⟨hux, huy⟩, hvx, hvy⟩
      change (rewirePriv G u v).Adj x y
      rw [rewirePriv_adj_iff G hnadj x y]
      left
      refine ⟨hadj, ?_⟩
      rintro (⟨hxu, _⟩ | ⟨hyu, _⟩)
      · exact hux hxu.symm
      · exact huy hyu.symm
  have hsum_split : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], ¬ H.Adj u v →
      somborIndex H =
        (∑ e ∈ H.edgeFinset.filter (fun e => u ∉ e ∧ v ∉ e), Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e) +
        (∑ e ∈ H.edgeFinset.filter (fun e => u ∈ e), Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e) +
        (∑ e ∈ H.edgeFinset.filter (fun e => v ∈ e), Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e) := by
    intro H _ hnuv
    rw [somborIndex]
    have hdisj_uv : Disjoint (H.edgeFinset.filter (fun e => u ∈ e)) (H.edgeFinset.filter (fun e => v ∈ e)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e with | h x y =>
      have hH := H.mem_edgeFinset.mp (Finset.mem_filter.mp he1).1
      have hu := (Finset.mem_filter.mp he1).2
      have hv := (Finset.mem_filter.mp he2).2
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hne rfl
      · exact hnuv hH
      · exact hnuv hH.symm
      · exact hne rfl
    have hdisj_o : Disjoint (H.edgeFinset.filter (fun e => u ∉ e ∧ v ∉ e))
        (H.edgeFinset.filter (fun e => u ∈ e) ∪ H.edgeFinset.filter (fun e => v ∈ e)) := by
      rw [Finset.disjoint_left]
      intro e ho huv
      have hno := (Finset.mem_filter.mp ho).2
      rcases Finset.mem_union.mp huv with h | h
      · exact hno.1 (Finset.mem_filter.mp h).2
      · exact hno.2 (Finset.mem_filter.mp h).2
    have hcov : H.edgeFinset = H.edgeFinset.filter (fun e => u ∉ e ∧ v ∉ e) ∪
        (H.edgeFinset.filter (fun e => u ∈ e) ∪ H.edgeFinset.filter (fun e => v ∈ e)) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    conv_lhs => rw [hcov]
    rw [Finset.sum_union hdisj_o, Finset.sum_union hdisj_uv]
    ring
  have hsum_inc : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (a : V),
      ∑ e ∈ H.edgeFinset.filter (fun e => a ∈ e), Sym2.lift ⟨edgeWeight H, edgeWeight_comm H⟩ e =
        ∑ w ∈ H.neighborFinset a, edgeWeight H a w := by
    intro H _ a
    have himg : H.edgeFinset.filter (fun e => a ∈ e) = (H.neighborFinset a).image (fun w => s(a, w)) := by
      ext e
      induction e with | h x y =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.mem_iff, Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxy, rfl | rfl⟩
        · exact ⟨y, hxy, rfl⟩
        · exact ⟨x, hxy.symm, Sym2.eq_swap⟩
      · rintro ⟨w, haw, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨haw, Or.inl rfl⟩
        · exact ⟨haw.symm, Or.inr rfl⟩
    have hinj : Set.InjOn (fun w => s(a, w)) (↑(H.neighborFinset a) : Set V) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁ ≠ a := (H.ne_of_adj ((H.mem_neighborFinset a w₁).mp (Finset.mem_coe.mp hw₁))).symm
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, h'⟩
      · rfl
      · exact False.elim (h1 h')
    rw [himg, Finset.sum_image hinj]
    simp only [Sym2.lift_mk]
  have hEo_sum : ∑ e ∈ E₁o, wG₁ e = ∑ e ∈ Eo, wG e := by
    rw [hEo_eq]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e with | h x y =>
    have hnot := (Finset.mem_filter.mp he).2
    have hnxu : x ≠ u := fun h => hnot.1 (h ▸ Sym2.mem_mk_left x y)
    have hnyu : y ≠ u := fun h => hnot.1 (h ▸ Sym2.mem_mk_right x y)
    have hnxv : x ≠ v := fun h => hnot.2 (h ▸ Sym2.mem_mk_left x y)
    have hnyv : y ≠ v := fun h => hnot.2 (h ▸ Sym2.mem_mk_right x y)
    simp only [wG₁, wG, Sym2.lift_mk, edgeWeight, hdeg_other hnxu hnxv, hdeg_other hnyu hnyv]
  have hsplit_u : G.neighborFinset u = M ∪ M₁ :=
    (finset_inter_union_sdiff (G.neighborFinset u) (G.neighborFinset v)).symm
  have hdisj_MM1 : Disjoint M M₁ := Finset.disjoint_left.mpr fun w h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hsplit_v : G.neighborFinset v = M ∪ M₂ := by
    have := (finset_inter_union_sdiff (G.neighborFinset v) (G.neighborFinset u)).symm
    rwa [Finset.inter_comm] at this
  have hdisj_MM2 : Disjoint M M₂ := Finset.disjoint_left.mpr fun w h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hdisj_vM1' : Disjoint M M₁ ∧ Disjoint M₂ M₁ :=
    ⟨hdisj_MM1, Finset.disjoint_left.mpr fun w h2 h1 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1⟩
  have hNu_sum_G : ∑ w ∈ G.neighborFinset u, edgeWeight G u w =
      ∑ w ∈ M, edgeWeight G u w + ∑ w ∈ M₁, edgeWeight G u w := by
    rw [hsplit_u, Finset.sum_union hdisj_MM1]
  have hNu_sum_G₁ : ∑ w ∈ G₁.neighborFinset u, edgeWeight G₁ u w =
      ∑ w ∈ M, Real.sqrt (((G.degree u : ℝ) - M₁.card) ^ 2 + (G.degree w : ℝ) ^ 2) := by
    rw [hNu_G₁]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwu : w ≠ u := fun h => huM (h ▸ hw)
    have hwv : w ≠ v := fun h => hvM (h ▸ hw)
    simp only [edgeWeight, hdeg_other hwu hwv, hdu_G₁]
    rw [show (M.card : ℝ) = (G.degree u : ℝ) - M₁.card by rw [hdu_split]; push_cast; ring]
  have hNv_sum_G : ∑ w ∈ G.neighborFinset v, edgeWeight G v w =
      ∑ w ∈ M, edgeWeight G v w + ∑ w ∈ M₂, edgeWeight G v w := by
    rw [hsplit_v, Finset.sum_union hdisj_MM2]
  have hNv_sum_G₁ : ∑ w ∈ G₁.neighborFinset v, edgeWeight G₁ v w =
      ∑ w ∈ M, Real.sqrt (((G.degree v : ℝ) + M₁.card) ^ 2 + (G.degree w : ℝ) ^ 2) +
      ∑ w ∈ M₂, Real.sqrt (((G.degree v : ℝ) + M₁.card) ^ 2 + (G.degree w : ℝ) ^ 2) +
      ∑ w ∈ M₁, Real.sqrt (((G.degree v : ℝ) + M₁.card) ^ 2 + (G.degree w : ℝ) ^ 2) := by
    rw [hNv_G₁, Finset.sum_union hdisj_vM₁, hsplit_v, Finset.sum_union hdisj_MM2]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun w hw => ?_
        have hwu : w ≠ u := fun h => huM (h ▸ hw)
        have hwv : w ≠ v := fun h => hvM (h ▸ hw)
        simp only [edgeWeight, hdeg_other hwu hwv, hdv_G₁]; push_cast; rfl
      · refine Finset.sum_congr rfl fun w hw => ?_
        have hwu : w ≠ u := fun h => huM₂ (h ▸ hw)
        have hwv : w ≠ v := fun h => hvM₂ (h ▸ hw)
        simp only [edgeWeight, hdeg_other hwu hwv, hdv_G₁]; push_cast; rfl
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hwu : w ≠ u := fun h => huM₁ (h ▸ hw)
      have hwv : w ≠ v := fun h => hvM₁ (h ▸ hw)
      simp only [edgeWeight, hdeg_other hwu hwv, hdv_G₁]; push_cast; rfl
  -- Compare pieces
  have hM₂_ge : ∑ w ∈ M₂, edgeWeight G v w ≤
      ∑ w ∈ M₂, Real.sqrt (((G.degree v : ℝ) + M₁.card) ^ 2 + (G.degree w : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [edgeWeight]
    apply Real.sqrt_le_sqrt
    have h0 : (0 : ℝ) ≤ M₁.card := Nat.cast_nonneg _
    have hv0 : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
    nlinarith only [h0, hv0]
  have hM₁_lt : ∑ w ∈ M₁, edgeWeight G u w <
      ∑ w ∈ M₁, Real.sqrt (((G.degree v : ℝ) + M₁.card) ^ 2 + (G.degree w : ℝ) ^ 2) := by
    obtain ⟨w₀, hw₀⟩ := hM₁_ne
    refine Finset.sum_lt_sum (fun w _ => ?_) ⟨w₀, hw₀, ?_⟩
    · simp only [edgeWeight]
      apply Real.sqrt_le_sqrt
      have hdv_ge : (G.degree u : ℝ) ≤ (G.degree v : ℝ) + M₁.card := by
        have : (G.degree u : ℝ) ≤ G.degree v := Nat.cast_le.mpr hdeg
        linarith only [this, show (0 : ℝ) ≤ M₁.card from Nat.cast_nonneg _]
      have hdu_nn : (0 : ℝ) ≤ G.degree u := Nat.cast_nonneg _
      nlinarith only [hdv_ge, hdu_nn]
    · simp only [edgeWeight]
      apply Real.sqrt_lt_sqrt (by positivity)
      have ht_pos : (0 : ℝ) < M₁.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w₀, hw₀⟩)
      have hdv_gt : (G.degree u : ℝ) < (G.degree v : ℝ) + M₁.card := by
        have : (G.degree u : ℝ) ≤ G.degree v := Nat.cast_le.mpr hdeg
        linarith only [this, ht_pos]
      have hdu_nn : (0 : ℝ) ≤ G.degree u := Nat.cast_nonneg _
      nlinarith only [hdv_gt, hdu_nn]
  have hM_ge : ∑ w ∈ M, edgeWeight G u w + ∑ w ∈ M, edgeWeight G v w ≤
      ∑ w ∈ M, Real.sqrt (((G.degree u : ℝ) - M₁.card) ^ 2 + (G.degree w : ℝ) ^ 2) +
      ∑ w ∈ M, Real.sqrt (((G.degree v : ℝ) + M₁.card) ^ 2 + (G.degree w : ℝ) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    have ha : (0 : ℝ) < M₁.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hM₁_ne)
    have hy : (0 : ℝ) < G.degree w := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset w u).mpr
        ((G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1).symm⟩)
    have hx : (G.degree u : ℝ) < (G.degree v : ℝ) + M₁.card := by
      have : (G.degree u : ℝ) ≤ G.degree v := Nat.cast_le.mpr hdeg
      linarith only [this, ha]
    have hlem := lemma_2_2_inc ha hy hx
    rw [show (G.degree v : ℝ) + M₁.card - M₁.card = G.degree v by ring] at hlem
    dsimp [edgeWeight]
    linarith only [hlem]
  change somborIndex G < somborIndex G₁
  rw [hsum_split G hnadj, hsum_split G₁ hnadj₁]
  rw [hsum_inc G u, hsum_inc G v, hsum_inc G₁ u, hsum_inc G₁ v]
  have hEo_rw : ∑ e ∈ G₁.edgeFinset.filter (fun e => u ∉ e ∧ v ∉ e), Sym2.lift ⟨edgeWeight G₁, edgeWeight_comm G₁⟩ e =
      ∑ e ∈ G.edgeFinset.filter (fun e => u ∉ e ∧ v ∉ e), Sym2.lift ⟨edgeWeight G, edgeWeight_comm G⟩ e := hEo_sum
  rw [hEo_rw, hNu_sum_G, hNv_sum_G, hNu_sum_G₁, hNv_sum_G₁]
  linarith only [hM₂_ge, hM₁_lt, hM_ge]

/-- Three-part join graph `K_A ∨ H_W ∨ K_B` on `V`. -/
def threeJoin (A W B : Finset V) (H : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧
    ((x ∈ W ∧ y ∈ W ∧ H.Adj x y) ∨
     (x ∈ A ∧ y ∈ A) ∨
     (x ∈ B ∧ y ∈ B) ∨
     (x ∈ W ∧ (y ∈ A ∨ y ∈ B)) ∨
     (y ∈ W ∧ (x ∈ A ∨ x ∈ B)))
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hx, hy, hadj⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx, hadj.symm⟩
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, hx⟩)))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelThreeJoin (A W B : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (threeJoin A W B H).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧
    ((x ∈ W ∧ y ∈ W ∧ H.Adj x y) ∨
     (x ∈ A ∧ y ∈ A) ∨
     (x ∈ B ∧ y ∈ B) ∨
     (x ∈ W ∧ (y ∈ A ∨ y ∈ B)) ∨
     (y ∈ W ∧ (x ∈ A ∨ x ∈ B)))))

omit [Fintype V] [DecidableEq V] in
lemma threeJoin_adj_iff (A W B : Finset V) (H : SimpleGraph V) (x y : V) :
    (threeJoin A W B H).Adj x y ↔ x ≠ y ∧
      ((x ∈ W ∧ y ∈ W ∧ H.Adj x y) ∨
       (x ∈ A ∧ y ∈ A) ∨
       (x ∈ B ∧ y ∈ B) ∨
       (x ∈ W ∧ (y ∈ A ∨ y ∈ B)) ∨
       (y ∈ W ∧ (x ∈ A ∨ x ∈ B))) := Iff.rfl

omit [Fintype V] [DecidableEq V] in
lemma threeJoin_swap (A W B : Finset V) (H : SimpleGraph V) :
    threeJoin A W B H = threeJoin B W A H := by
  ext x y
  simp only [threeJoin_adj_iff]
  tauto

/-- Theorem 2.5 step: if `A, W, B` partition `V` with `2 ≤ A.card`, `2 ≤ B.card`, and `A.card ≤ B.card`,
moving `A \ {u}` into `B` strictly increases the Sombor index. -/
theorem theorem_2_5_step (A W B : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hAW : Disjoint A W) (hAB : Disjoint A B) (hWB : Disjoint W B)
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card) (hAB_le : A.card ≤ B.card)
    {u : V} (hu : u ∈ A) :
    somborIndex (threeJoin A W B H) <
      somborIndex (threeJoin {u} W ((A \ {u}) ∪ B) H) := by
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hB_ne
  let G := threeJoin A W B H
  let G' := threeJoin {u} W ((A \ {u}) ∪ B) H
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hAB hu (h ▸ hv)
  have hnadj : ¬ G.Adj u v := by
    intro h
    rcases h.2 with ⟨huW, _, _⟩ | ⟨_, hvA⟩ | ⟨huB, _⟩ | ⟨huW, _⟩ | ⟨hvW, _⟩
    · exact Finset.disjoint_left.mp hAW hu huW
    · exact Finset.disjoint_left.mp hAB hvA hv
    · exact Finset.disjoint_left.mp hAB hu huB
    · exact Finset.disjoint_left.mp hAW hu huW
    · exact Finset.disjoint_left.mp hWB hvW hv
  have hNu : G.neighborFinset u = A.erase u ∪ W := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase]
    constructor
    · intro hx
      rcases hx.2 with ⟨huW, _, _⟩ | ⟨_, hxA⟩ | ⟨huB, _⟩ | ⟨huW, _⟩ | ⟨hxW, _⟩
      · exact False.elim (Finset.disjoint_left.mp hAW hu huW)
      · left; exact ⟨hx.1.symm, hxA⟩
      · exact False.elim (Finset.disjoint_left.mp hAB hu huB)
      · exact False.elim (Finset.disjoint_left.mp hAW hu huW)
      · right; exact hxW
    · rintro (⟨hxu, hxA⟩ | hxW)
      · exact ⟨hxu.symm, Or.inr (Or.inl ⟨hu, hxA⟩)⟩
      · exact ⟨fun h => Finset.disjoint_left.mp hAW hu (h ▸ hxW),
          Or.inr (Or.inr (Or.inr (Or.inr ⟨hxW, Or.inl hu⟩)))⟩
  have hNv : G.neighborFinset v = B.erase v ∪ W := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase]
    constructor
    · intro hx
      rcases hx.2 with ⟨hvW, _, _⟩ | ⟨hvA, _⟩ | ⟨_, hxB⟩ | ⟨hvW, _⟩ | ⟨hxW, _⟩
      · exact False.elim (Finset.disjoint_left.mp hWB hvW hv)
      · exact False.elim (Finset.disjoint_left.mp hAB hvA hv)
      · left; exact ⟨hx.1.symm, hxB⟩
      · exact False.elim (Finset.disjoint_left.mp hWB hvW hv)
      · right; exact hxW
    · rintro (⟨hxv, hxB⟩ | hxW)
      · exact ⟨hxv.symm, Or.inr (Or.inr (Or.inl ⟨hv, hxB⟩))⟩
      · exact ⟨fun h => Finset.disjoint_left.mp hWB hxW (h ▸ hv),
          Or.inr (Or.inr (Or.inr (Or.inr ⟨hxW, Or.inr hv⟩)))⟩
  have hdisj_AuW : Disjoint (A.erase u) W :=
    Finset.disjoint_of_subset_left (Finset.erase_subset u A) hAW
  have hdisj_BvW : Disjoint (B.erase v) W :=
    Finset.disjoint_of_subset_left (Finset.erase_subset v B) hWB.symm
  have hdu : G.degree u = (A.card - 1) + W.card := by
    rw [← G.card_neighborFinset_eq_degree, hNu, Finset.card_union_of_disjoint hdisj_AuW,
      Finset.card_erase_of_mem hu]
  have hdv : G.degree v = (B.card - 1) + W.card := by
    rw [← G.card_neighborFinset_eq_degree, hNv, Finset.card_union_of_disjoint hdisj_BvW,
      Finset.card_erase_of_mem hv]
  have hdeg : G.degree u ≤ G.degree v := by omega
  have hM₁_eq : G.neighborFinset u \ G.neighborFinset v = A.erase u := by
    rw [hNu, hNv]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hxu, hxA⟩ | hxW, hnot⟩
      · exact ⟨hxu, hxA⟩
      · exact False.elim (hnot (Or.inr hxW))
    · rintro ⟨hxu, hxA⟩
      refine ⟨Or.inl ⟨hxu, hxA⟩, ?_⟩
      rintro (⟨_, hxB⟩ | hxW)
      · exact Finset.disjoint_left.mp hAB hxA hxB
      · exact Finset.disjoint_left.mp hAW hxA hxW
  have hM₁_ne : (G.neighborFinset u \ G.neighborFinset v).Nonempty := by
    rw [hM₁_eq, Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (A.erase u).card = 0 := by rw [hemp, Finset.card_empty]
    rw [Finset.card_erase_of_mem hu] at h0
    omega
  have hstep1 : somborIndex G < somborIndex (rewirePriv G u v) :=
    lemma_2_4 G huv hnadj hdeg hM₁_ne
  let G₁ := rewirePriv G u v
  have hG₁_adj : ∀ x y, G₁.Adj x y ↔
      (G.Adj x y ∧ ¬ ((x = u ∧ y ∈ A.erase u) ∨ (y = u ∧ x ∈ A.erase u))) ∨
        ((x = v ∧ y ∈ A.erase u) ∨ (y = v ∧ x ∈ A.erase u)) := by
    intro x y
    simpa only [hM₁_eq] using rewirePriv_adj_iff G hnadj x y
  have hle : G₁ ≤ G' := by
    intro x y hxy
    rw [hG₁_adj] at hxy
    rcases hxy with ⟨hGxy, hnot⟩ | ⟨⟨rfl, hyA⟩ | ⟨rfl, hxA⟩⟩
    · refine ⟨hGxy.ne, ?_⟩
      rcases hGxy.2 with ⟨hxW, hyW, hH⟩ | ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩ | ⟨hxW, hyAB⟩ | ⟨hyW, hxAB⟩
      · exact Or.inl ⟨hxW, hyW, hH⟩
      · by_cases hxu : x = u
        · exact False.elim (hnot (Or.inl ⟨hxu, Finset.mem_erase.mpr ⟨(hxu ▸ hGxy.ne).symm, hyA⟩⟩))
        · by_cases hyu : y = u
          · exact False.elim (hnot (Or.inr ⟨hyu, Finset.mem_erase.mpr ⟨hyu ▸ hGxy.ne, hxA⟩⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, Finset.mem_singleton.not.mpr hxu⟩),
              Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyA, Finset.mem_singleton.not.mpr hyu⟩)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_union_right _ hxB, Finset.mem_union_right _ hyB⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hxW, ?_⟩)))
        rcases hyAB with hyA | hyB
        · by_cases hyu : y = u
          · left; exact Finset.mem_singleton.mpr hyu
          · right; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyA, Finset.mem_singleton.not.mpr hyu⟩)
        · right; exact Finset.mem_union_right _ hyB
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hyW, ?_⟩)))
        rcases hxAB with hxA | hxB
        · by_cases hxu : x = u
          · left; exact Finset.mem_singleton.mpr hxu
          · right; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, Finset.mem_singleton.not.mpr hxu⟩)
        · right; exact Finset.mem_union_right _ hxB
    · refine ⟨fun h => Finset.disjoint_left.mp hAB (Finset.mem_erase.mp hyA).2 (h ▸ hv), ?_⟩
      exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_union_right _ hv,
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hyA).2,
          Finset.mem_singleton.not.mpr (Finset.mem_erase.mp hyA).1⟩)⟩))
    · refine ⟨fun h => Finset.disjoint_left.mp hAB (Finset.mem_erase.mp hxA).2 (h.symm ▸ hv), ?_⟩
      exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_erase.mp hxA).2, Finset.mem_singleton.not.mpr (Finset.mem_erase.mp hxA).1⟩),
        Finset.mem_union_right _ hv⟩))
  obtain ⟨a₁, ha₁⟩ : (A.erase u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (A.erase u).card = 0 := by rw [hemp, Finset.card_empty]
    rw [Finset.card_erase_of_mem hu] at h0
    omega
  obtain ⟨b₁, hb₁⟩ : (B.erase v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (B.erase v).card = 0 := by rw [hemp, Finset.card_empty]
    rw [Finset.card_erase_of_mem hv] at h0
    omega
  have hlt : G₁ < G' := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have ha₁A : a₁ ∈ A := (Finset.mem_erase.mp ha₁).2
    have ha₁u : a₁ ≠ u := (Finset.mem_erase.mp ha₁).1
    have hb₁B : b₁ ∈ B := (Finset.mem_erase.mp hb₁).2
    have hb₁v : b₁ ≠ v := (Finset.mem_erase.mp hb₁).1
    have hne_ab : a₁ ≠ b₁ := fun h => Finset.disjoint_left.mp hAB ha₁A (h ▸ hb₁B)
    have hG'adj : G'.Adj a₁ b₁ := ⟨hne_ab, Or.inr (Or.inr (Or.inl
      ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha₁A, Finset.mem_singleton.not.mpr ha₁u⟩),
       Finset.mem_union_right _ hb₁B⟩))⟩
    rw [← heq, hG₁_adj] at hG'adj
    rcases hG'adj with ⟨hG_ab, _⟩ | ⟨⟨h1, _⟩ | ⟨h1, _⟩⟩
    · rcases hG_ab.2 with ⟨haW, _, _⟩ | ⟨_, hbA⟩ | ⟨haB, _⟩ | ⟨haW, _⟩ | ⟨hbW, _⟩
      · exact Finset.disjoint_left.mp hAW ha₁A haW
      · exact Finset.disjoint_left.mp hAB hbA hb₁B
      · exact Finset.disjoint_left.mp hAB ha₁A haB
      · exact Finset.disjoint_left.mp hAW ha₁A haW
      · exact Finset.disjoint_left.mp hWB hbW hb₁B
    · exact Finset.disjoint_left.mp hAB ha₁A (h1 ▸ hv)
    · exact hb₁v h1
  exact lt_trans hstep1 (somborIndex_lt_of_lt hlt)

/-- Theorem 2.5 (paper statement): `SO(K_i ∨ H_k ∨ K_{n-k-i}) < SO(K_1 ∨ H_k ∨ K_{n-k-1})`
for `2 ≤ i ≤ (n - k) / 2`. -/
theorem theorem_2_5 (A W B : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hAW : Disjoint A W) (hAB : Disjoint A B) (hWB : Disjoint W B)
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card) (hAB_le : A.card ≤ B.card) :
    ∃ (u : V), u ∈ A ∧
      somborIndex (threeJoin A W B H) <
        somborIndex (threeJoin {u} W ((A \ {u}) ∪ B) H) := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  exact ⟨u, hu, theorem_2_5_step A W B H hAW hAB hWB hA2 hB2 hAB_le hu⟩

end RewiringAndThreeJoin

section MaximumGraph

/-- The extremal graph `K_n^k = (K_1 ∪ K_{n-k-1}) ∨ K_k` on `Fin n`.
When `k = n - 1`, this is the complete graph `K_n`. -/
def knk (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ¬ ((i.val = 0 ∧ k + 1 ≤ j.val) ∨ (j.val = 0 ∧ k + 1 ≤ i.val))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelKnk (n k : ℕ) : DecidableRel (knk n k).Adj :=
  fun i j => inferInstanceAs (Decidable
    (i ≠ j ∧ ¬ ((i.val = 0 ∧ k + 1 ≤ j.val) ∨ (j.val = 0 ∧ k + 1 ≤ i.val))))

lemma knk_adj_iff (n k : ℕ) (i j : Fin n) :
    (knk n k).Adj i j ↔
      i ≠ j ∧ ¬ ((i.val = 0 ∧ k + 1 ≤ j.val) ∨ (j.val = 0 ∧ k + 1 ≤ i.val)) := Iff.rfl

/-- Closed-form Sombor index formula of `K_n^k` from Theorem 2.6 of arXiv:2208.11124v1. -/
noncomputable def somborMaxBound (n k : ℕ) : ℝ :=
  (k : ℝ) * Real.sqrt ((k : ℝ) ^ 2 + ((n : ℝ) - 1) ^ 2)
    + (k : ℝ) * ((n - k - 1 : ℕ) : ℝ) * Real.sqrt (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) ^ 2)
    + (Real.sqrt 2 / 2) * (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) - 1)
    + (Real.sqrt 2 / 2) * ((n - k - 1 : ℕ) : ℝ) * (((n : ℝ) - (k : ℝ) - 2)) * ((n : ℝ) - 2)

lemma knk_degree_zero {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    (knk n k).degree ⟨0, hn⟩ = k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (knk n k).neighborFinset ⟨0, hn⟩ =
      Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ k) := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      knk_adj_iff]
    constructor
    · rintro ⟨hne, hnot⟩
      have hj0 : 1 ≤ j.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h.symm)
      have hjk : j.val ≤ k := by
        by_contra hgt
        exact hnot (Or.inl (by omega))
      exact ⟨hj0, hjk⟩
    · rintro ⟨hj1, hjk⟩
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      rintro (hkj | ⟨hj0, _⟩)
      · omega
      · omega
  rw [hset]
  have hbij :
      Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ k) =
        (Finset.univ : Finset (Fin k)).image (fun i => ⟨i.val + 1, by omega⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hj1, hjk⟩
      exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨by dsimp; omega, by dsimp; omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simpa using this)), Finset.card_fin]

lemma knk_degree_mid {n k : ℕ} (_hk : k ≤ n - 1) {i : Fin n}
    (hi1 : 1 ≤ i.val) (hik : i.val ≤ k) :
    (knk n k).degree i = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (knk n k).neighborFinset i = Finset.univ.erase i := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      knk_adj_iff]
    constructor
    · intro h; exact h.1.symm
    · intro hji
      refine ⟨hji.symm, ?_⟩
      rintro (⟨hi0, _⟩ | ⟨_, hki⟩) <;> omega
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

lemma knk_degree_tail {n k : ℕ} {i : Fin n} (hik : k + 1 ≤ i.val) :
    (knk n k).degree i = n - 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ i := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hset : (knk n k).neighborFinset i = (Finset.univ.erase i).erase ⟨0, by omega⟩ := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      knk_adj_iff]
    constructor
    · rintro ⟨hij, hnot⟩
      refine ⟨fun hj0 => hnot (Or.inr ⟨congrArg Fin.val hj0, hik⟩), hij.symm⟩
    · rintro ⟨hj0, hji⟩
      refine ⟨hji.symm, ?_⟩
      rintro (⟨hi0, _⟩ | ⟨hj0', _⟩)
      · omega
      · exact hj0 (Fin.ext (by dsimp; exact hj0'))
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

/-- Exact evaluation of `somborIndex (knk n k)` matching `somborMaxBound n k`. -/
theorem somborIndex_knk {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    somborIndex (knk n k) = somborMaxBound n k := by
  rw [somborIndex_eq_half_sum]
  let S₀ : Finset (Fin n) := {⟨0, hn⟩}
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ k)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.val)
  have hS₁_card : S₁.card = k := by
    have hbij : S₁ = (Finset.univ : Finset (Fin k)).image (fun i => ⟨i.val + 1, by omega⟩) := by
      ext j
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hj1, hjk⟩; exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨i, rfl⟩; exact ⟨by dsimp; omega, by dsimp; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simpa using this)), Finset.card_fin]
  have hS₂_card : S₂.card = n - k - 1 := by
    have hbij : S₂ = (Finset.univ : Finset (Fin (n - k - 1))).image
        (fun i => ⟨k + 1 + i.val, by omega⟩) := by
      ext j
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.val - (k + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨i, rfl⟩; dsimp; omega
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simpa using this)), Finset.card_fin]
  have hpart : (Finset.univ : Finset (Fin n)) = S₀ ∪ (S₁ ∪ S₂) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      true_and, S₀, S₁, S₂, Fin.ext_iff]
    refine iff_of_true trivial ?_
    omega
  have hd01 : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_left.mpr fun i hi h => by
    rw [Finset.mem_singleton] at hi; subst hi
    rcases Finset.mem_union.mp h with h | h <;> simp [S₁, S₂] at h
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hpart, Finset.sum_union hd01, Finset.sum_union hd12, Finset.sum_singleton]
  have hrow0 : ∑ v ∈ (knk n k).neighborFinset ⟨0, hn⟩, edgeWeight (knk n k) ⟨0, hn⟩ v =
      (k : ℝ) * Real.sqrt ((k : ℝ) ^ 2 + ((n : ℝ) - 1) ^ 2) := by
    have hN0 : (knk n k).neighborFinset ⟨0, hn⟩ = S₁ := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
        knk_adj_iff]
      constructor
      · rintro ⟨hne, hnot⟩
        have hj0 : 1 ≤ j.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h.symm)
        have hjk : j.val ≤ k := by
          by_contra hgt
          exact hnot (Or.inl (by omega))
        exact ⟨hj0, hjk⟩
      · rintro ⟨hj1, hjk⟩
        refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
        rintro (h | ⟨h, _⟩)
        · omega
        · omega
    rw [hN0]
    have hcongr : ∀ v ∈ S₁, edgeWeight (knk n k) ⟨0, hn⟩ v =
        Real.sqrt ((k : ℝ) ^ 2 + ((n : ℝ) - 1) ^ 2) := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      simp only [edgeWeight, knk_degree_zero hn hk, knk_degree_mid hk hv'.1 hv'.2]
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hS₁_card, nsmul_eq_mul]
  have hrow1 : ∑ u ∈ S₁, ∑ v ∈ (knk n k).neighborFinset u, edgeWeight (knk n k) u v =
      (k : ℝ) * (Real.sqrt ((k : ℝ) ^ 2 + ((n : ℝ) - 1) ^ 2) +
        (k - 1 : ℝ) * (Real.sqrt 2 * ((n : ℝ) - 1)) +
        ((n - k - 1 : ℕ) : ℝ) * Real.sqrt (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) ^ 2)) := by
    have hterm1 : ∀ u ∈ S₁,
        ∑ v ∈ (knk n k).neighborFinset u, edgeWeight (knk n k) u v =
          Real.sqrt ((k : ℝ) ^ 2 + ((n : ℝ) - 1) ^ 2) +
          ((k : ℝ) - 1) * (Real.sqrt 2 * ((n : ℝ) - 1)) +
          ((n - k - 1 : ℕ) : ℝ) * Real.sqrt (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) ^ 2) := by
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      have hNu : (knk n k).neighborFinset u = S₀ ∪ (S₁.erase u ∪ S₂) := by
        ext v
        dsimp only [S₀, S₁, S₂]
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, knk_adj_iff]
        constructor
        · rintro ⟨huv, _⟩
          by_cases hv0 : v.val = 0
          · left; exact Fin.ext hv0
          · by_cases hvk : v.val ≤ k
            · right; left; exact ⟨huv.symm, by omega, hvk⟩
            · right; right; omega
        · rintro (rfl | ⟨hvu, _⟩ | hv2)
          · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, fun h => by
              rcases h with ⟨hu0, _⟩ | ⟨_, hku⟩ <;> dsimp at * <;> omega⟩
          · exact ⟨hvu.symm, fun h => by rcases h with ⟨hu0, _⟩ | ⟨hv0, _⟩ <;> omega⟩
          · exact ⟨fun h => by have := congrArg Fin.val h; omega, fun h => by
              rcases h with ⟨hu0, _⟩ | ⟨hv0, _⟩ <;> omega⟩
      have hd_u0 : Disjoint S₀ (S₁.erase u ∪ S₂) :=
        Finset.disjoint_of_subset_right
          (Finset.union_subset_union_left (Finset.erase_subset u S₁)) hd01
      have hd_u12 : Disjoint (S₁.erase u) S₂ :=
        Finset.disjoint_of_subset_left (Finset.erase_subset u S₁) hd12
      rw [hNu, Finset.sum_union hd_u0, Finset.sum_union hd_u12, Finset.sum_singleton]
      have w0 : edgeWeight (knk n k) u ⟨0, hn⟩ =
          Real.sqrt ((k : ℝ) ^ 2 + ((n : ℝ) - 1) ^ 2) := by
        simp only [edgeWeight, knk_degree_zero hn hk, knk_degree_mid hk hu'.1 hu'.2]
        rw [Nat.cast_sub hn, Nat.cast_one, add_comm]
      have w1 : ∀ v ∈ S₁.erase u, edgeWeight (knk n k) u v = Real.sqrt 2 * ((n : ℝ) - 1) := by
        intro v hv
        have hv' := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
        simp only [edgeWeight, knk_degree_mid hk hu'.1 hu'.2, knk_degree_mid hk hv'.1 hv'.2]
        rw [Nat.cast_sub hn, Nat.cast_one, ← two_mul, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)]
      have w2 : ∀ v ∈ S₂, edgeWeight (knk n k) u v =
          Real.sqrt (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) ^ 2) := by
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        have hn2 : 2 ≤ n := by omega
        simp only [edgeWeight, knk_degree_mid hk hu'.1 hu'.2, knk_degree_tail hv']
        rw [Nat.cast_sub hn, Nat.cast_sub hn2, Nat.cast_one, Nat.cast_ofNat]
      rw [w0, Finset.sum_congr rfl w1, Finset.sum_congr rfl w2, Finset.sum_const, Finset.sum_const,
        Finset.card_erase_of_mem hu, hS₁_card, hS₂_card, nsmul_eq_mul, nsmul_eq_mul]
      have hk1 : 1 ≤ k := by omega
      rw [Nat.cast_sub hk1, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hterm1, Finset.sum_const, hS₁_card, nsmul_eq_mul]
  have hrow2 : ∑ u ∈ S₂, ∑ v ∈ (knk n k).neighborFinset u, edgeWeight (knk n k) u v =
      ((n - k - 1 : ℕ) : ℝ) * ((k : ℝ) * Real.sqrt (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) ^ 2) +
        (((n : ℝ) - (k : ℝ) - 2)) * (Real.sqrt 2 * ((n : ℝ) - 2))) := by
    by_cases hS₂_empty : S₂ = ∅
    · rw [hS₂_empty, Finset.sum_empty]
      have hcard0 : n - k - 1 = 0 := by rw [← hS₂_card, hS₂_empty, Finset.card_empty]
      simp [hcard0]
    · have hterm2 : ∀ u ∈ S₂,
          ∑ v ∈ (knk n k).neighborFinset u, edgeWeight (knk n k) u v =
            (k : ℝ) * Real.sqrt (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) ^ 2) +
            (((n : ℝ) - (k : ℝ) - 2)) * (Real.sqrt 2 * ((n : ℝ) - 2)) := by
        intro u hu
        have hu' := (Finset.mem_filter.mp hu).2
        have hn2 : 2 ≤ n := by omega
        have hNu : (knk n k).neighborFinset u = S₁ ∪ S₂.erase u := by
          ext v
          dsimp only [S₁, S₂]
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
            Finset.mem_filter, Finset.mem_univ, true_and, knk_adj_iff]
          constructor
          · rintro ⟨huv, hnot⟩
            have hv0 : v.val ≠ 0 := fun h => hnot (Or.inr ⟨h, hu'⟩)
            by_cases hvk : v.val ≤ k
            · left; omega
            · right; exact ⟨huv.symm, by omega⟩
          · rintro (⟨hv1, hvk⟩ | ⟨hvu, hv2⟩)
            · refine ⟨fun h => by have := congrArg Fin.val h; omega, ?_⟩
              rintro (⟨hu0, _⟩ | ⟨hv0, _⟩) <;> omega
            · refine ⟨hvu.symm, ?_⟩
              rintro (⟨hu0, _⟩ | ⟨hv0, _⟩) <;> omega
        have hd_12u : Disjoint S₁ (S₂.erase u) :=
          Finset.disjoint_of_subset_right (Finset.erase_subset u S₂) hd12
        rw [hNu, Finset.sum_union hd_12u]
        have w1 : ∀ v ∈ S₁, edgeWeight (knk n k) u v =
            Real.sqrt (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) ^ 2) := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          simp only [edgeWeight, knk_degree_tail hu', knk_degree_mid hk hv'.1 hv'.2]
          rw [Nat.cast_sub hn, Nat.cast_sub hn2, Nat.cast_one, Nat.cast_ofNat, add_comm]
        have w2 : ∀ v ∈ S₂.erase u, edgeWeight (knk n k) u v = Real.sqrt 2 * ((n : ℝ) - 2) := by
          intro v hv
          have hv' := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
          simp only [edgeWeight, knk_degree_tail hu', knk_degree_tail hv']
          rw [Nat.cast_sub hn2, Nat.cast_ofNat, ← two_mul, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith)]
        rw [Finset.sum_congr rfl w1, Finset.sum_congr rfl w2, Finset.sum_const, Finset.sum_const,
          hS₁_card, Finset.card_erase_of_mem hu, hS₂_card, nsmul_eq_mul, nsmul_eq_mul]
        have hn_k_1 : 1 ≤ n - k - 1 := by omega
        have hcast : ((n - k - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - k - 2 := by
          rw [Nat.cast_sub hn_k_1, Nat.cast_sub (show 1 ≤ n - k by omega),
            Nat.cast_sub (show k ≤ n by omega), Nat.cast_one]
          ring
        rw [hcast]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_const, hS₂_card, nsmul_eq_mul]
  rw [hrow0, hrow1, hrow2]
  dsimp [somborMaxBound]
  ring

/-- `knk n k` is connected for `1 ≤ k ≤ n - 1`. -/
theorem knk_connected {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n - 1) :
    (knk n k).Connected := by
  have hn : 1 ≤ n := by omega
  let c : Fin n := ⟨1, by omega⟩
  have hc_univ : ∀ v : Fin n, v ≠ c → (knk n k).Adj c v := by
    intro v hvc
    refine ⟨hvc.symm, ?_⟩
    rintro (⟨hc0, _⟩ | ⟨_, hkc⟩)
    · have : (1 : ℕ) = 0 := hc0; omega
    · have : k + 1 ≤ 1 := hkc; omega
  have hpre : (knk n k).Preconnected := fun u v => by
    rcases eq_or_ne u c with rfl | huc
    · rcases eq_or_ne v c with rfl | hvc
      · exact SimpleGraph.Reachable.rfl
      · exact (hc_univ v hvc).reachable
    · rcases eq_or_ne v c with rfl | hvc
      · exact (hc_univ u huc).symm.reachable
      · exact (hc_univ u huc).symm.reachable.trans (hc_univ v hvc).reachable
  have : Nonempty (Fin n) := ⟨c⟩
  exact ⟨hpre⟩

/-- `knk n k` has vertex connectivity at most `k` (`¬ IsVertexConnected (knk n k) (k + 1)`). -/
theorem knk_not_isVertexConnected {n k : ℕ} (hk : k ≤ n - 1) :
    ¬ IsVertexConnected (knk n k) (k + 1) := by
  by_cases hkn : k = n - 1
  · subst hkn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [IsVertexConnected]
    · rw [Nat.sub_add_cancel hn]
      simpa using not_isVertexConnected_card (knk n (n - 1))
  · have hn2 : k + 2 ≤ n := by omega
    intro hvc
    let W : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ k)
    have hW_card : W.card = k := by
      have hbij : W = (Finset.univ : Finset (Fin k)).image (fun i => ⟨i.val + 1, by omega⟩) := by
        ext j
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hj1, hjk⟩; exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨i, rfl⟩; exact ⟨by dsimp; omega, by dsimp; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val h; simpa using this)), Finset.card_fin]
    have hconn := hvc.2 W (by omega)
    have h0nW : (⟨0, by omega⟩ : Fin n) ∈ ((W : Set (Fin n))ᶜ) := by simp [W]
    have hknW : (⟨k + 1, by omega⟩ : Fin n) ∈ ((W : Set (Fin n))ᶜ) := by simp [W]
    obtain ⟨p⟩ := hconn.preconnected ⟨⟨0, by omega⟩, h0nW⟩ ⟨⟨k + 1, by omega⟩, hknW⟩
    have hstay : ∀ {a b : ↥((W : Set (Fin n))ᶜ)},
        ((knk n k).induce ((W : Set (Fin n))ᶜ)).Walk a b → a.1.val = 0 → b.1.val = 0 := by
      intro a b walk ha0
      induction walk with
      | nil => exact ha0
      | @cons x y z hadj _ ih =>
        apply ih
        have hGadj : (knk n k).Adj x.1 y.1 := hadj
        have hy_notW : ¬ (1 ≤ y.1.val ∧ y.1.val ≤ k) := fun hyW =>
          y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyW⟩)
        have hnot_tail : ¬ (k + 1 ≤ y.1.val) := fun h => hGadj.2 (Or.inl ⟨ha0, h⟩)
        omega
    have := hstay p rfl
    change k + 1 = 0 at this
    omega

/-- `knk n k` has edge connectivity at most `k` (for `2 ≤ n`). -/
theorem knk_not_isEdgeConnected {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    ¬ (knk n k).IsEdgeConnected (k + 1) := by
  have hnt : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  exact not_isEdgeConnected_of_degree_le (knk n k) hnt
    (u := (⟨0, by omega⟩ : Fin n)) (knk_degree_zero (by omega) hk).le

/-- Helper: partition of `V` into `A, W, B` from a vertex cut `W` of size `k`. -/
lemma exists_exact_vertexCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk2 : k + 2 ≤ Fintype.card V)
    (hcut : ¬ IsVertexConnected G (k + 1)) :
    ∃ W : Finset V, W.card = k ∧ ¬ (G.induce ((W : Set V)ᶜ)).Connected := by
  classical
  have h1 : k + 1 < Fintype.card V := by omega
  simp only [IsVertexConnected, h1, true_and, not_forall] at hcut
  obtain ⟨S, hSk, hSnc⟩ := hcut
  have hSc_card : 2 ≤ (Sᶜ : Finset V).card := by
    rw [Finset.card_compl]; omega
  have hSc_ne : ((S : Set V)ᶜ).Nonempty := by
    rw [← Finset.coe_compl]
    exact Finset.card_pos.mp (by omega)
  have hSnpc : ¬ (G.induce ((S : Set V)ᶜ)).Preconnected := by
    intro hpre
    have : Nonempty ↥((S : Set V)ᶜ) := hSc_ne.to_subtype
    exact hSnc ⟨hpre⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hSnpc
  obtain ⟨a, b, hnab⟩ := hSnpc
  have hab_ne : a.1 ≠ b.1 := fun h => hnab (by rw [Subtype.ext h])
  have haS : a.1 ∉ S := a.2
  have hbS : b.1 ∉ S := b.2
  let avail : Finset V := Finset.univ \ (S ∪ {a.1, b.1})
  have hS_disj : Disjoint S {a.1, b.1} :=
    Finset.disjoint_right.mpr fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  have hSa_card : (S ∪ {a.1, b.1}).card = S.card + 2 := by
    rw [Finset.card_union_of_disjoint hS_disj, Finset.card_pair hab_ne]
  have havail_card : avail.card = Fintype.card V - (S.card + 2) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hSa_card]
  have hneed : k - S.card ≤ avail.card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hneed
  have hST_disj : Disjoint S T :=
    Finset.disjoint_left.mpr fun x hxS hxT =>
      (Finset.mem_sdiff.mp (hT_sub hxT)).2 (Finset.mem_union_left _ hxS)
  refine ⟨S ∪ T, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hST_disj, hT_card]; omega
  · intro hWconn
    have haW : a.1 ∉ S ∪ T := by
      rw [Finset.mem_union, not_or]
      exact ⟨haS, fun h => (Finset.mem_sdiff.mp (hT_sub h)).2
        (Finset.mem_union_right _ (Finset.mem_insert_self _ _))⟩
    have hbW : b.1 ∉ S ∪ T := by
      rw [Finset.mem_union, not_or]
      exact ⟨hbS, fun h => (Finset.mem_sdiff.mp (hT_sub h)).2
        (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    obtain ⟨w⟩ := hWconn.preconnected ⟨a.1, haW⟩ ⟨b.1, hbW⟩
    let inc : (G.induce ((S ∪ T : Finset V) : Set V)ᶜ) →g (G.induce ((S : Set V)ᶜ)) :=
      { toFun := fun x => ⟨x.1, fun hxS => x.2 (Finset.mem_union_left _ hxS)⟩
        map_rel' := fun h => h }
    exact hnab ((w.map inc).reachable)

/-- Isomorphism between `threeJoin {u} W B' ⊤` and `knk n k` when `W.card = k`. -/
lemma threeJoin_singleton_iso_knk {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : k + 2 ≤ Fintype.card V)
    {u : V} {W B' : Finset V} (hW_card : W.card = k)
    (huW : u ∉ W) (huB' : u ∉ B') (hWB' : Disjoint W B')
    (hcov' : ({u} : Finset V) ∪ W ∪ B' = Finset.univ) :
    Nonempty (threeJoin {u} W B' ⊤ ≃g knk (Fintype.card V) k) := by
  classical
  set n := Fintype.card V
  have hn : 1 ≤ n := by omega
  have hB'_card : B'.card = n - k - 1 := by
    have h1 : Disjoint ({u} : Finset V) W := Finset.disjoint_singleton_left.mpr huW
    have h2 : Disjoint ({u} ∪ W) B' :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr huB', hWB'⟩
    have hc := congrArg Finset.card hcov'
    rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
      Finset.card_singleton, hW_card, Finset.card_univ] at hc
    omega
  let eW : W ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hW_card])
  let eB' : B' ≃ Fin (n - k - 1) := Fintype.equivFinOfCardEq (by simp [hB'_card])
  have hxB' : ∀ x : V, x ≠ u → x ∉ W → x ∈ B' := fun x hxu hxW => by
    have hu_mem : x ∈ ({u} : Finset V) ∪ W ∪ B' := hcov' ▸ Finset.mem_univ x
    simp only [Finset.mem_union, Finset.mem_singleton] at hu_mem
    tauto
  let f : V → Fin n := fun x =>
    if hxu : x = u then ⟨0, hn⟩
    else if hxW : x ∈ W then ⟨(eW ⟨x, hxW⟩).val + 1, by
      have := (eW ⟨x, hxW⟩).isLt; omega⟩
    else ⟨k + 1 + (eB' ⟨x, hxB' x hxu hxW⟩).val, by
      have := (eB' ⟨x, hxB' x hxu hxW⟩).isLt; omega⟩
  let g : Fin n → V := fun i =>
    if hi0 : i.val = 0 then u
    else if hik : i.val ≤ k then (eW.symm ⟨i.val - 1, by omega⟩).1
    else (eB'.symm ⟨i.val - (k + 1), by omega⟩).1
  have hfg : ∀ i : Fin n, f (g i) = i := by
    intro i
    dsimp [g, f]
    by_cases hi0 : i.val = 0
    · rw [dif_pos hi0, dif_pos rfl]
      exact Fin.ext hi0.symm
    · rw [dif_neg hi0]
      by_cases hik : i.val ≤ k
      · rw [dif_pos hik]
        set w := eW.symm ⟨i.val - 1, by omega⟩
        have hwu : w.1 ≠ u := fun h => huW (h ▸ w.2)
        rw [dif_neg hwu, dif_pos w.2]
        have he : eW ⟨w.1, w.2⟩ = ⟨i.val - 1, by omega⟩ := eW.apply_symm_apply _
        ext; dsimp; rw [he]; dsimp; omega
      · rw [dif_neg hik]
        set b := eB'.symm ⟨i.val - (k + 1), by omega⟩
        have hbu : b.1 ≠ u := fun h => huB' (h ▸ b.2)
        have hbW : b.1 ∉ W := fun h => Finset.disjoint_left.mp hWB' h b.2
        rw [dif_neg hbu, dif_neg hbW]
        have he : eB' ⟨b.1, b.2⟩ = ⟨i.val - (k + 1), by omega⟩ := eB'.apply_symm_apply _
        ext; dsimp; rw [he]; dsimp; omega
  have hgf : ∀ x : V, g (f x) = x := by
    intro x
    dsimp [f, g]
    by_cases hxu : x = u
    · rw [dif_pos hxu]; simp [hxu]
    · rw [dif_neg hxu]
      by_cases hxW : x ∈ W
      · rw [dif_pos hxW]
        have hne0 : (eW ⟨x, hxW⟩).val + 1 ≠ 0 := Nat.succ_ne_zero _
        have hlek : (eW ⟨x, hxW⟩).val + 1 ≤ k := (eW ⟨x, hxW⟩).isLt
        rw [dif_neg hne0, dif_pos hlek]
        have heq : (⟨(eW ⟨x, hxW⟩).val + 1 - 1, by omega⟩ : Fin k) = eW ⟨x, hxW⟩ :=
          Fin.ext (Nat.add_sub_cancel _ 1)
        rw [heq, eW.symm_apply_apply]
      · rw [dif_neg hxW]
        set b : B' := ⟨x, hxB' x hxu hxW⟩
        have hne0 : k + 1 + (eB' b).val ≠ 0 := by omega
        have hnle : ¬ (k + 1 + (eB' b).val ≤ k) := by omega
        rw [dif_neg hne0, dif_neg hnle]
        have heq : (⟨k + 1 + (eB' b).val - (k + 1), by omega⟩ : Fin (n - k - 1)) = eB' b :=
          Fin.ext (by simp)
        rw [heq, eB'.symm_apply_apply]
  have hf_zero : ∀ x, (f x).val = 0 ↔ x = u := by
    intro x
    dsimp [f]
    split_ifs with h1 h2 <;> simp [h1]
  have hf_B' : ∀ x, k + 1 ≤ (f x).val ↔ x ∈ B' := by
    intro x
    dsimp [f]
    split_ifs with h1 h2
    · constructor
      · intro h; dsimp at h; omega
      · intro hB'; exact False.elim (huB' (h1 ▸ hB'))
    · constructor
      · intro h; dsimp at h; have := (eW ⟨x, h2⟩).isLt; omega
      · intro hB'; exact False.elim (Finset.disjoint_left.mp hWB' h2 hB')
    · constructor
      · intro _; exact hxB' x h1 h2
      · intro _; dsimp; omega
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := hgf
    right_inv := hfg
    map_rel_iff' := @fun x y => by
      simp only [knk_adj_iff, threeJoin_adj_iff, SimpleGraph.top_adj, Equiv.coe_fn_mk]
      have hinj : f x ≠ f y ↔ x ≠ y :=
        ⟨fun h hxy => h (hxy ▸ rfl), fun h hxy => h (by have := congrArg g hxy; rwa [hgf, hgf] at this)⟩
      rw [hinj]
      apply and_congr_right
      intro hxy
      rw [hf_zero, hf_zero, hf_B', hf_B']
      constructor
      · intro hnot
        by_cases hxW : x ∈ W
        · by_cases hyW : y ∈ W
          · exact Or.inl ⟨hxW, hyW, hxy⟩
          · have hy' : y = u ∨ y ∈ B' := by
              have hu_mem : y ∈ ({u} : Finset V) ∪ W ∪ B' := hcov' ▸ Finset.mem_univ y
              simp only [Finset.mem_union, Finset.mem_singleton] at hu_mem
              tauto
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxW, by rcases hy' with rfl | hb <;> simp_all⟩)))
        · by_cases hyW : y ∈ W
          · have hx' : x = u ∨ x ∈ B' := by
              have hu_mem : x ∈ ({u} : Finset V) ∪ W ∪ B' := hcov' ▸ Finset.mem_univ x
              simp only [Finset.mem_union, Finset.mem_singleton] at hu_mem
              tauto
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hyW, by rcases hx' with rfl | hb <;> simp_all⟩)))
          · have hx' : x = u ∨ x ∈ B' := by
              have hu_mem : x ∈ ({u} : Finset V) ∪ W ∪ B' := hcov' ▸ Finset.mem_univ x
              simp only [Finset.mem_union, Finset.mem_singleton] at hu_mem
              tauto
            have hy' : y = u ∨ y ∈ B' := by
              have hu_mem : y ∈ ({u} : Finset V) ∪ W ∪ B' := hcov' ▸ Finset.mem_univ y
              simp only [Finset.mem_union, Finset.mem_singleton] at hu_mem
              tauto
            rcases hx' with rfl | hxB <;> rcases hy' with rfl | hyB
            · exact False.elim (hxy rfl)
            · exact False.elim (hnot (Or.inl ⟨rfl, hyB⟩))
            · exact False.elim (hnot (Or.inr ⟨rfl, hxB⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨hxB, hyB⟩))
      · rintro (⟨_, _, _⟩ | ⟨hx, hy⟩ | ⟨hxB, hyB⟩ | ⟨hxW, hy⟩ | ⟨hyW, hx⟩)
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction
        · simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy; exact False.elim (hxy rfl)
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact huB' ‹_›
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact huW hxW; exact Finset.disjoint_left.mp hWB' hxW ‹_›]
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact Finset.disjoint_left.mp hWB' hyW ‹_›; exact huW hyW]
  }⟩

/-- Theorem 2.6 (general, covering `0 ≤ k ≤ n - 1` and disconnected graphs as well):
every graph on `n` vertices with `¬ IsVertexConnected G (k + 1)` has `SO(G) ≤ somborMaxBound n k`,
with equality iff `G ≃g knk n k`. -/
theorem theorem_2_6_general {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V - 1) (hcut : ¬ IsVertexConnected G (k + 1)) :
    somborIndex G ≤ somborMaxBound (Fintype.card V) k ∧
      (somborIndex G = somborMaxBound (Fintype.card V) k ↔
        Nonempty (G ≃g knk (Fintype.card V) k)) := by
  classical
  set n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · have hk0 : k = 0 := by omega
    subst hk0
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hSO0 : somborIndex G = 0 := by
      rw [somborIndex]
      have hedge0 : G.edgeFinset = ∅ := by ext e; induction e with | h u _ => exact IsEmpty.elim ‹IsEmpty V› u
      rw [hedge0, Finset.sum_empty]
    have hB0 : somborMaxBound n 0 = 0 := by
      have : n = 0 := hn0
      simp [somborMaxBound, this]
    have he : G ≃g knk n 0 :=
      { toEquiv := Fintype.equivFinOfCardEq (by simp [hn0])
        map_rel_iff' := @fun a _ => IsEmpty.elim ‹IsEmpty V› a }
    rw [hSO0, hB0]
    exact ⟨le_rfl, ⟨fun _ => ⟨he⟩, fun _ => rfl⟩⟩
  · by_cases hkn : k = n - 1
    · subst hkn
      have hle_top : G ≤ (⊤ : SimpleGraph V) := le_top
      have e0 : V ≃ Fin n := Fintype.equivFin V
      have htop_iso : (⊤ : SimpleGraph V) ≃g knk n (n - 1) :=
        { toEquiv := e0
          map_rel_iff' := @fun a b => by
            change (knk n (n - 1)).Adj (e0 a) (e0 b) ↔ a ≠ b
            simp only [knk_adj_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]
            constructor
            · rintro ⟨h, _⟩; exact h
            · intro h
              refine ⟨h, ?_⟩
              rintro (⟨_, hb⟩ | ⟨_, ha⟩)
              · have := (e0 b).isLt; omega
              · have := (e0 a).isLt; omega }
      have htop_val : somborIndex (⊤ : SimpleGraph V) = somborMaxBound n (n - 1) := by
        rw [iso_somborIndex_eq _ _ htop_iso, somborIndex_knk hn le_rfl]
      refine ⟨(somborIndex_le_of_le hle_top).trans htop_val.le, ?_⟩
      constructor
      · intro heq
        by_cases hGt : G = ⊤
        · subst hGt; exact ⟨htop_iso⟩
        · have hlt := somborIndex_lt_of_lt (lt_of_le_of_ne hle_top hGt)
          linarith
      · rintro ⟨eg⟩
        rw [iso_somborIndex_eq _ _ eg, somborIndex_knk hn le_rfl]
    · have hk2 : k + 2 ≤ n := by omega
      obtain ⟨W, hW_card, hW_nc⟩ := exists_exact_vertexCut G hk2 hcut
      have hWc_card : 2 ≤ (Wᶜ : Finset V).card := by rw [Finset.card_compl]; omega
      have hWc_ne : ((W : Set V)ᶜ).Nonempty := by
        rw [← Finset.coe_compl]
        exact Finset.card_pos.mp (by omega)
      have hWnpc : ¬ (G.induce ((W : Set V)ᶜ)).Preconnected := by
        intro hpre
        have : Nonempty ↥((W : Set V)ᶜ) := hWc_ne.to_subtype
        exact hW_nc ⟨hpre⟩
      obtain ⟨a₀, ha₀⟩ := hWc_ne
      let A : Finset V := Finset.univ.filter (fun x =>
        ∃ hx : x ∈ ((W : Set V)ᶜ), (G.induce ((W : Set V)ᶜ)).Reachable ⟨a₀, ha₀⟩ ⟨x, hx⟩)
      let B : Finset V := Wᶜ \ A
      have ha₀A : a₀ ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀, SimpleGraph.Reachable.rfl⟩
      have hA_ne : A.Nonempty := ⟨a₀, ha₀A⟩
      have hB_ne : B.Nonempty := by
        by_contra hBe
        rw [Finset.not_nonempty_iff_eq_empty] at hBe
        have hWc_sub : Wᶜ ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hBe
        apply hWnpc
        intro x y
        have hxA : x.1 ∈ A := hWc_sub (Finset.mem_compl.mpr x.2)
        have hyA : y.1 ∈ A := hWc_sub (Finset.mem_compl.mpr y.2)
        obtain ⟨_, rxa⟩ := (Finset.mem_filter.mp hxA).2
        obtain ⟨_, rya⟩ := (Finset.mem_filter.mp hyA).2
        exact rxa.symm.trans rya
      have hAW : Disjoint A W := Finset.disjoint_left.mpr fun x hxA hxW =>
        (Finset.mem_filter.mp hxA).2.1 hxW
      have hAB : Disjoint A B := Finset.disjoint_sdiff
      have hWB : Disjoint W B := Finset.disjoint_left.mpr fun x hxW hxB =>
        Finset.mem_compl.mp (Finset.mem_sdiff.mp hxB).1 hxW
      have hcov : A ∪ W ∪ B = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hxW : x ∈ W
        · exact Or.inl (Or.inr hxW)
        · by_cases hxA : x ∈ A
          · exact Or.inl (Or.inl hxA)
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hxW, hxA⟩)
      have hG_le : G ≤ threeJoin A W B ⊤ := by
        intro x y hxy
        refine ⟨hxy.ne, ?_⟩
        by_cases hxW : x ∈ W
        · by_cases hyW : y ∈ W
          · exact Or.inl ⟨hxW, hyW, hxy.ne⟩
          · have hyAB : y ∈ A ∨ y ∈ B := by
              have hmem : y ∈ A ∪ W ∪ B := hcov ▸ Finset.mem_univ y
              simp only [Finset.mem_union] at hmem
              tauto
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxW, hyAB⟩)))
        · by_cases hyW : y ∈ W
          · have hxAB : x ∈ A ∨ x ∈ B := by
              have hmem : x ∈ A ∪ W ∪ B := hcov ▸ Finset.mem_univ x
              simp only [Finset.mem_union] at hmem
              tauto
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hyW, hxAB⟩)))
          · by_cases hxA : x ∈ A
            · by_cases hyA : y ∈ A
              · exact Or.inr (Or.inl ⟨hxA, hyA⟩)
              · exfalso
                obtain ⟨hx', rxa⟩ := (Finset.mem_filter.mp hxA).2
                have hy' : y ∈ ((W : Set V)ᶜ) := hyW
                have hadj' : (G.induce ((W : Set V)ᶜ)).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ := hxy
                exact hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy', rxa.trans hadj'.reachable⟩)
            · by_cases hyA : y ∈ A
              · exfalso
                obtain ⟨hy', rya⟩ := (Finset.mem_filter.mp hyA).2
                have hx' : x ∈ ((W : Set V)ᶜ) := hxW
                have hadj' : (G.induce ((W : Set V)ᶜ)).Adj ⟨y, hy'⟩ ⟨x, hx'⟩ := hxy.symm
                exact hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx', rya.trans hadj'.reachable⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hxW, hxA⟩,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hyW, hyA⟩⟩))
      have hswap : threeJoin A W B ⊤ = threeJoin B W A ⊤ := threeJoin_swap A W B ⊤
      by_cases hA1 : A.card = 1
      · obtain ⟨u, huA⟩ := Finset.card_eq_one.mp hA1
        have hG'_eq : threeJoin A W B ⊤ = threeJoin {u} W B ⊤ := by rw [huA]
        have huW : u ∉ W := Finset.disjoint_singleton_left.mp (huA ▸ hAW)
        have huB : u ∉ B := Finset.disjoint_singleton_left.mp (huA ▸ hAB)
        obtain ⟨e⟩ := threeJoin_singleton_iso_knk hk2 hW_card huW huB hWB (huA ▸ hcov)
        have hG'_val : somborIndex (threeJoin A W B ⊤) = somborMaxBound n k := by
          rw [somborIndex_eq_of_eq hG'_eq, iso_somborIndex_eq _ _ e, somborIndex_knk hn hk]
        refine ⟨(somborIndex_le_of_le hG_le).trans hG'_val.le, ?_⟩
        constructor
        · intro heq
          by_cases hGG' : G = threeJoin A W B ⊤
          · rw [hGG', hG'_eq]; exact ⟨e⟩
          · have hlt := somborIndex_lt_of_lt (lt_of_le_of_ne hG_le hGG')
            linarith
        · rintro ⟨eg⟩
          rw [iso_somborIndex_eq _ _ eg, somborIndex_knk hn hk]
      · by_cases hB1 : B.card = 1
        · obtain ⟨u, huB⟩ := Finset.card_eq_one.mp hB1
          have hcov_sw : ({u} : Finset V) ∪ W ∪ A = Finset.univ := by
            rw [← huB, ← hcov]
            ext x; simp only [Finset.mem_union]; tauto
          have hG'_eq : threeJoin A W B ⊤ = threeJoin {u} W A ⊤ := by rw [hswap, huB]
          have huW : u ∉ W := Finset.disjoint_singleton_left.mp (huB ▸ hWB.symm)
          have huA : u ∉ A := Finset.disjoint_singleton_left.mp (huB ▸ hAB.symm)
          obtain ⟨e⟩ := threeJoin_singleton_iso_knk hk2 hW_card huW huA hAW.symm hcov_sw
          have hG'_val : somborIndex (threeJoin A W B ⊤) = somborMaxBound n k := by
            rw [somborIndex_eq_of_eq hG'_eq, iso_somborIndex_eq _ _ e, somborIndex_knk hn hk]
          refine ⟨(somborIndex_le_of_le hG_le).trans hG'_val.le, ?_⟩
          constructor
          · intro heq
            by_cases hGG' : G = threeJoin A W B ⊤
            · rw [hGG', hG'_eq]; exact ⟨e⟩
            · have hlt := somborIndex_lt_of_lt (lt_of_le_of_ne hG_le hGG')
              linarith
          · rintro ⟨eg⟩
            rw [iso_somborIndex_eq _ _ eg, somborIndex_knk hn hk]
        · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hA_ne; omega
          have hB2 : 2 ≤ B.card := by have := Finset.card_pos.mpr hB_ne; omega
          have hstrict : somborIndex (threeJoin A W B ⊤) < somborMaxBound n k := by
            by_cases hAB_le : A.card ≤ B.card
            · obtain ⟨u, huA, hlt⟩ := theorem_2_5 A W B ⊤ hAW hAB hWB hA2 hB2 hAB_le
              have huW : u ∉ W := fun h => Finset.disjoint_left.mp hAW huA h
              have hWB' : Disjoint W ((A \ {u}) ∪ B) :=
                Finset.disjoint_union_right.mpr
                  ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hAW.symm, hWB⟩
              have huB' : u ∉ (A \ {u}) ∪ B := by
                rw [Finset.mem_union, not_or]
                exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u),
                  fun h => Finset.disjoint_left.mp hAB huA h⟩
              have hcov' : ({u} : Finset V) ∪ W ∪ ((A \ {u}) ∪ B) = Finset.univ := by
                rw [← hcov]
                ext x
                simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
                by_cases hxu : x = u
                · subst hxu; simp [huA]
                · simp only [hxu, false_or, not_false_eq_true, and_true]; tauto
              obtain ⟨e⟩ := threeJoin_singleton_iso_knk hk2 hW_card huW huB' hWB' hcov'
              rw [iso_somborIndex_eq _ _ e, somborIndex_knk hn hk] at hlt
              exact hlt
            · have hBA_le : B.card ≤ A.card := by omega
              obtain ⟨u, huB, hlt⟩ := theorem_2_5 B W A ⊤ hWB.symm hAB.symm hAW.symm hB2 hA2 hBA_le
              have huW : u ∉ W := fun h => Finset.disjoint_left.mp hWB h huB
              have hWA' : Disjoint W ((B \ {u}) ∪ A) :=
                Finset.disjoint_union_right.mpr
                  ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hWB, hAW.symm⟩
              have huA' : u ∉ (B \ {u}) ∪ A := by
                rw [Finset.mem_union, not_or]
                exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u),
                  fun h => Finset.disjoint_left.mp hAB h huB⟩
              have hcov' : ({u} : Finset V) ∪ W ∪ ((B \ {u}) ∪ A) = Finset.univ := by
                rw [← hcov]
                ext x
                simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
                by_cases hxu : x = u
                · subst hxu; simp [huB]
                · simp only [hxu, false_or, not_false_eq_true, and_true]; tauto
              obtain ⟨e⟩ := threeJoin_singleton_iso_knk hk2 hW_card huW huA' hWA' hcov'
              rw [somborIndex_eq_of_eq hswap.symm, iso_somborIndex_eq _ _ e, somborIndex_knk hn hk] at hlt
              exact hlt
          have hG_lt : somborIndex G < somborMaxBound n k :=
            lt_of_le_of_lt (somborIndex_le_of_le hG_le) hstrict
          refine ⟨hG_lt.le, ?_⟩
          constructor
          · intro heq; exfalso; linarith
          · rintro ⟨eg⟩
            have := iso_somborIndex_eq _ _ eg
            rw [somborIndex_knk hn hk] at this
            linarith

/-- Theorem 2.6: maximum Sombor index among connected graphs with vertex connectivity `≤ k`. -/
theorem theorem_2_6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (_hconn : G.Connected) (_hk1 : 1 ≤ k) (hk : k ≤ Fintype.card V - 1)
    (hcut : ¬ IsVertexConnected G (k + 1)) :
    somborIndex G ≤ somborMaxBound (Fintype.card V) k ∧
      (somborIndex G = somborMaxBound (Fintype.card V) k ↔
        Nonempty (G ≃g knk (Fintype.card V) k)) :=
  theorem_2_6_general G hk hcut

/-- Corollary 2.7: maximum Sombor index among graphs with edge connectivity `≤ k`. -/
theorem corollary_2_7 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (_hk1 : 1 ≤ k) (hk : k ≤ Fintype.card V - 1)
    (hecut : ¬ G.IsEdgeConnected (k + 1)) :
    somborIndex G ≤ somborMaxBound (Fintype.card V) k ∧
      (somborIndex G = somborMaxBound (Fintype.card V) k ↔
        Nonempty (G ≃g knk (Fintype.card V) k)) :=
  theorem_2_6_general G hk fun hvc => hecut (whitney_connectivity G (k + 1) hvc)

end MaximumGraph

section MinimumGraph

/-- Closed-form lower bound `2√2(n - 3) + 2√5` for `n ≥ 3` (Theorem 2.8). -/
noncomputable def somborMinBound (n : ℕ) : ℝ :=
  2 * Real.sqrt 2 * ((n : ℝ) - 3) + 2 * Real.sqrt 5

lemma pathGraph_degree_zero {n : ℕ} (hn : 2 ≤ n) [DecidableRel (SimpleGraph.pathGraph n).Adj] :
    (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    dsimp; omega
  rw [hset, Finset.card_singleton]

lemma pathGraph_degree_last {n : ℕ} (hn : 2 ≤ n) [DecidableRel (SimpleGraph.pathGraph n).Adj] :
    (SimpleGraph.pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    dsimp; omega
  rw [hset, Finset.card_singleton]

lemma pathGraph_degree_mid {n : ℕ} {i : Fin n} (hi0 : 0 < i.val) (hin : i.val + 1 < n)
    [DecidableRel (SimpleGraph.pathGraph n).Adj] :
    (SimpleGraph.pathGraph n).degree i = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hset : (SimpleGraph.pathGraph n).neighborFinset i =
      {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.ext_iff]
    dsimp; omega
  rw [hset, Finset.card_pair hne]

/-- Exact Sombor index of `pathGraph n` for `n ≥ 3`: `2√2(n - 3) + 2√5`. -/
theorem somborIndex_pathGraph {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (SimpleGraph.pathGraph n).Adj] :
    somborIndex (SimpleGraph.pathGraph n) = somborMinBound n := by
  rw [somborIndex]
  let mkEdge : Fin (n - 1) → Sym2 (Fin n) := fun i =>
    s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  have hinj : Function.Injective mkEdge := by
    intro a b h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h1)
    · have ha := congrArg Fin.val h1
      have hb := congrArg Fin.val h2
      dsimp at ha hb
      omega
  have hedge : (SimpleGraph.pathGraph n).edgeFinset = Finset.univ.image mkEdge := by
    ext e
    induction e with | h u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (huv | hvu)
      · refine ⟨⟨u.val, by omega⟩, ?_⟩
        dsimp [mkEdge]; congr 1; exact Fin.ext (by simp [huv])
      · refine ⟨⟨v.val, by omega⟩, ?_⟩
        rw [Sym2.eq_swap]
        dsimp [mkEdge]; congr 1; exact Fin.ext (by simp [hvu])
    · rintro ⟨i, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
      · right; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
  rw [hedge, Finset.sum_image (fun a _ b _ h => hinj h)]
  have hn2 : 2 ≤ n := by omega
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let i₁ : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hd_eq : ∀ {a b : Fin n}, a = b →
      (SimpleGraph.pathGraph n).degree a = (SimpleGraph.pathGraph n).degree b := by
    rintro a _ rfl; rfl
  have hw_fun : ∀ i : Fin (n - 1),
      Sym2.lift ⟨edgeWeight (SimpleGraph.pathGraph n), edgeWeight_comm _⟩ (mkEdge i) =
        if i = i₀ then Real.sqrt 5 else if i = i₁ then Real.sqrt 5 else 2 * Real.sqrt 2 := by
    intro i
    dsimp [mkEdge]
    by_cases h0 : i = i₀
    · rw [if_pos h0]
      have hival : i.val = 0 := congrArg Fin.val h0
      have hu : (⟨i.val, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hival
      have hv : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hd1 : (SimpleGraph.pathGraph n).degree ⟨i.val, by omega⟩ = 1 :=
        (hd_eq hu).trans (pathGraph_degree_zero hn2)
      have hd2 : (SimpleGraph.pathGraph n).degree ⟨i.val + 1, by omega⟩ = 2 :=
        (hd_eq hv).trans
          (pathGraph_degree_mid (i := (⟨1, by omega⟩ : Fin n)) (by dsimp; omega) (by dsimp; omega))
      simp only [edgeWeight, hd1, hd2]
      norm_num
    · rw [if_neg h0]
      have hival0 : 0 < i.val := by
        by_contra h
        exact h0 (Fin.ext (by dsimp [i₀]; omega))
      by_cases h1 : i = i₁
      · rw [if_pos h1]
        have hival1 : i.val = n - 2 := congrArg Fin.val h1
        have hv : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hd1 : (SimpleGraph.pathGraph n).degree ⟨i.val, by omega⟩ = 2 :=
          pathGraph_degree_mid (i := (⟨i.val, by omega⟩ : Fin n)) hival0 (by dsimp; omega)
        have hd2 : (SimpleGraph.pathGraph n).degree ⟨i.val + 1, by omega⟩ = 1 :=
          (hd_eq hv).trans (pathGraph_degree_last hn2)
        simp only [edgeWeight, hd1, hd2]
        norm_num
      · rw [if_neg h1]
        have hival1 : i.val + 1 < n - 1 := by
          have := i.isLt
          by_contra h
          exact h1 (Fin.ext (by dsimp [i₁]; omega))
        simp only [edgeWeight,
          pathGraph_degree_mid (i := (⟨i.val, by omega⟩ : Fin n)) hival0 (by dsimp; omega),
          pathGraph_degree_mid (i := (⟨i.val + 1, by omega⟩ : Fin n)) (by dsimp; omega) (by dsimp; omega)]
        rw [show ((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 = 4 * 2 by norm_num,
          Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  simp_rw [hw_fun]
  have hsum : (∑ i : Fin (n - 1),
      if i = i₀ then Real.sqrt 5 else if i = i₁ then Real.sqrt 5 else 2 * Real.sqrt 2) =
      Real.sqrt 5 + Real.sqrt 5 + ((n - 3 : ℕ) : ℝ) * (2 * Real.sqrt 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [if_pos rfl]
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_mem]
    rw [if_neg hi₀₁.symm, if_pos rfl]
    have hrest : ∀ i ∈ (Finset.univ.erase i₀).erase i₁,
        (if i = i₀ then Real.sqrt 5 else if i = i₁ then Real.sqrt 5 else 2 * Real.sqrt 2) =
          2 * Real.sqrt 2 := by
      intro i hi
      have h1 := (Finset.mem_erase.mp hi).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [if_neg h2, if_neg h1]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hi₁_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, nsmul_eq_mul]
    have hsub : n - 1 - 1 - 1 = n - 3 := by omega
    rw [hsub]
    ring
  rw [hsum]
  have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
  rw [hcast]
  dsimp [somborMinBound]
  ring

/-- `pathGraph n` is a tree for `1 ≤ n`. -/
theorem pathGraph_isTree {n : ℕ} (hn : 1 ≤ n) : (SimpleGraph.pathGraph n).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact SimpleGraph.pathGraph_connected m
  · let mkEdge : Fin (n - 1) → Sym2 (Fin n) := fun i =>
      s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
    have hinj : Function.Injective mkEdge := by
      intro a b h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · have ha := congrArg Fin.val h1; have hb := congrArg Fin.val h2; dsimp at ha hb; omega
    have hedge : (SimpleGraph.pathGraph n).edgeFinset = Finset.univ.image mkEdge := by
      ext e
      induction e with | h u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (huv | hvu)
        · refine ⟨⟨u.val, by omega⟩, ?_⟩
          dsimp [mkEdge]
          rw [show (⟨u.val + 1, by omega⟩ : Fin n) = v from Fin.ext huv]
        · refine ⟨⟨v.val, by omega⟩, ?_⟩
          rw [Sym2.eq_swap]; dsimp [mkEdge]
          rw [show (⟨v.val + 1, by omega⟩ : Fin n) = u from Fin.ext hvu]
      · rintro ⟨i, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
        · right; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
    have hcard : Nat.card (SimpleGraph.pathGraph n).edgeSet = n - 1 := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge,
        Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

/-- `pathGraph n` has edge connectivity at most `1` (hence `≤ k`) and vertex connectivity `≤ k` for `n ≥ 3, k ≥ 1`. -/
theorem pathGraph_not_isEdgeConnected {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ¬ (SimpleGraph.pathGraph n).IsEdgeConnected (k + 1) := by
  classical
  have hnt : 2 ≤ Fintype.card (Fin n) := by simpa using (show 2 ≤ n by omega)
  have hdeg : (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ ≤ k := by
    rw [pathGraph_degree_zero (by omega)]
    exact hk
  exact not_isEdgeConnected_of_degree_le (SimpleGraph.pathGraph n) hnt hdeg

theorem pathGraph_not_isVertexConnected {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ¬ IsVertexConnected (SimpleGraph.pathGraph n) (k + 1) :=
  fun hvc => pathGraph_not_isEdgeConnected hn hk (whitney_connectivity _ _ hvc)

/-- Any tree on `n ≥ 2` vertices whose every vertex has degree `1` or `2` is isomorphic to `pathGraph n`. -/
theorem isTree_iso_pathGraph_of_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, T.degree v = 1 ∨ T.degree v = 2) :
    Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₁, v₂, hvne, hv1, hv2⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath v₁ v₂
  have hnp : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hvne
  have hTcard_all : ∀ z : V, (T.neighborSet z).ncard = T.degree z := fun z => by
    have hcoe : (T.neighborFinset z : Set V) = T.neighborSet z := by
      ext y; rw [Finset.mem_coe, T.mem_neighborFinset]; rfl
    calc (T.neighborSet z).ncard
        = ((T.neighborFinset z : Set V)).ncard := congrArg Set.ncard hcoe.symm
      _ = (T.neighborFinset z).card := Set.ncard_coe_finset _
      _ = T.degree z := by rw [T.card_neighborFinset_eq_degree]
  have hsub_nbr : ∀ x ∈ p.support, T.neighborSet x ⊆ p.toSubgraph.neighborSet x := by
    intro x hx
    have hfin_T : (T.neighborSet x).Finite := Set.toFinite _
    have hsub : p.toSubgraph.neighborSet x ⊆ T.neighborSet x := fun y hy => hy.adj_sub
    have heq_ncard : (T.neighborSet x).ncard ≤ (p.toSubgraph.neighborSet x).ncard := by
      rw [hTcard_all x]
      by_cases hx1 : x = v₁
      · subst hx1
        rw [hp.neighborSet_toSubgraph_startpoint hnp, Set.ncard_singleton, hv1]
      · by_cases hx2 : x = v₂
        · subst hx2
          rw [hp.neighborSet_toSubgraph_endpoint hnp, Set.ncard_singleton, hv2]
        · obtain ⟨i, hxi, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
          have hi0 : i ≠ 0 := fun h => hx1 (by rw [← hxi, h, p.getVert_zero])
          have hilt : i < p.length := lt_of_le_of_ne hi_le fun h =>
            hx2 (by rw [← hxi, h, p.getVert_length])
          rw [← hxi, hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt]
          have h2le : 2 ≤ (p.toSubgraph.neighborSet (p.getVert i)).ncard := by
            rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt]
          have hle_T : 2 ≤ T.degree (p.getVert i) := by
            rw [← hTcard_all (p.getVert i)]
            have hsub_i : p.toSubgraph.neighborSet (p.getVert i) ⊆ T.neighborSet (p.getVert i) :=
              fun y hy => hy.adj_sub
            exact h2le.trans (Set.ncard_le_ncard hsub_i (Set.toFinite _))
          rcases hdeg (p.getVert i) with h1 | h2
          · omega
          · rw [h2]
    exact (Set.eq_of_subset_of_ncard_le hsub heq_ncard hfin_T).symm.subset
  have hall_mem : ∀ z : V, z ∈ p.support := by
    intro z
    obtain ⟨q⟩ := hT.connected.preconnected v₁ z
    have hwalk : ∀ {a b : V}, T.Walk a b → a ∈ p.support → b ∈ p.support := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons x y z' hadj _ ih =>
        apply ih
        have hy_sub : y ∈ p.toSubgraph.neighborSet x := hsub_nbr x ha hadj
        exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy_sub.symm)
    exact hwalk q p.start_mem_support
  have hadj_iff : ∀ x y : V, T.Adj x y ↔ p.toSubgraph.Adj x y := fun x y =>
    ⟨fun h => hsub_nbr x (hall_mem x) h, fun h => h.adj_sub⟩
  have hlen : p.length + 1 = Fintype.card V := by
    have hnodup : p.support.Nodup := hp.support_nodup
    have hsupp_eq : p.support.toFinset = Finset.univ := by ext z; simp [hall_mem z]
    rw [← SimpleGraph.Walk.length_support, ← List.toFinset_card_of_nodup hnodup, hsupp_eq,
      Finset.card_univ]
  have e_sub : p.toSubgraph.coe ≃g T :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, p.mem_verts_toSubgraph.mpr (hall_mem x)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := @fun x y => by
        change T.Adj x.1 y.1 ↔ p.toSubgraph.coe.Adj x y
        exact hadj_iff x.1 y.1 }
  have e_cast : SimpleGraph.pathGraph (p.length + 1) ≃g SimpleGraph.pathGraph (Fintype.card V) := by
    rw [hlen]
  exact ⟨(e_sub.symm.trans hp.pathGraphIsoToSubgraph.symm).trans e_cast⟩

/-- Helper: in any tree on `n ≥ 3` vertices, there exist two distinct leaves `v₁, v₂` whose
unique neighbors `u₁, u₂` have degree `≥ 2`, and their incident edges `s(v₁, u₁)` and `s(v₂, u₂)`
are distinct. -/
lemma tree_two_leaves_deg_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    ∃ (v₁ u₁ v₂ u₂ : V), T.degree v₁ = 1 ∧ T.degree v₂ = 1 ∧
      T.Adj v₁ u₁ ∧ T.Adj v₂ u₂ ∧ 2 ≤ T.degree u₁ ∧ 2 ≤ T.degree u₂ ∧
      s(v₁, u₁) ≠ s(v₂, u₂) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v =>
    hT.connected.preconnected.degree_pos_of_nontrivial v
  obtain ⟨v₁, v₂, hvne, hv1, hv2⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨u₁, hadj1, hu1_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv1
  obtain ⟨u₂, hadj2, hu2_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv2
  have hnbr_ge2 : ∀ v u : V, T.degree v = 1 → T.Adj v u →
      (∀ w, T.Adj v w → w = u) → 2 ≤ T.degree u := by
    intro v u _ hadj hu_uniq
    by_contra hu_lt
    have hu_eq : T.degree u = 1 := by have := hdeg_pos u; omega
    obtain ⟨w, hw, hw_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu_eq
    have hw_eq : w = v := (hw_uniq v hadj.symm).symm
    have hcomp : ∀ {x y : V}, T.Walk x y → (x = v ∨ x = u) → (y = v ∨ y = u) := by
      intro x y walk hx
      induction walk with
      | nil => exact hx
      | @cons a b c hadj' _ ih =>
        apply ih
        rcases hx with rfl | rfl
        · exact Or.inr (hu_uniq b hadj')
        · exact Or.inl (hw_eq ▸ hw_uniq b hadj')
    have hex : ∃ z : V, z ≠ v ∧ z ≠ u := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset V) ⊆ {v, u} := fun z _ => by
        by_cases h1 : z = v
        · exact h1 ▸ Finset.mem_insert_self v {u}
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hno z h1))
      have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_univ] at hle2
      omega
    obtain ⟨z, hz1, hz2⟩ := hex
    obtain ⟨q⟩ := hT.connected.preconnected v z
    rcases hcomp q (Or.inl rfl) with rfl | rfl <;> contradiction
  have hu1_ge2 := hnbr_ge2 v₁ u₁ hv1 hadj1 hu1_uniq
  have hu2_ge2 := hnbr_ge2 v₂ u₂ hv2 hadj2 hu2_uniq
  have he₁₂ : s(v₁, u₁) ≠ s(v₂, u₂) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨hv, _⟩ | ⟨_, huv2⟩
    · exact hvne hv
    · rw [huv2, hv2] at hu1_ge2; omega
  exact ⟨v₁, u₁, v₂, u₂, hv1, hv2, hadj1, hadj2, hu1_ge2, hu2_ge2, he₁₂⟩

/-- Lemma 2.1 (minimum tree): for every tree `T` on `n ≥ 3` vertices,
`2√2(n - 3) + 2√5 ≤ SO(T)`, with equality iff `T ≃g pathGraph n`. -/
theorem tree_somborIndex_ge {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    somborMinBound (Fintype.card V) ≤ somborIndex T ∧
      (somborIndex T = somborMinBound (Fintype.card V) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V))) := by
  set n := Fintype.card V
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsum_deg : ∑ v : V, T.degree v = 2 * (n - 1) := by
    rw [T.sum_degrees_eq_twice_card_edges]
    have hc := hT.card_edgeFinset
    omega
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v =>
    hT.connected.preconnected.degree_pos_of_nontrivial v
  have hquad_int : ∑ v : V, ((T.degree v : ℤ) - 1) * ((T.degree v : ℤ) - 2) =
      (∑ v : V, (T.degree v : ℤ) ^ 2) - 3 * (∑ v : V, (T.degree v : ℤ)) + 2 * (n : ℤ) := by
    have hterm : ∀ v : V, ((T.degree v : ℤ) - 1) * ((T.degree v : ℤ) - 2) =
        (T.degree v : ℤ) ^ 2 - 3 * (T.degree v : ℤ) + 2 := fun v => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    ring
  have hquad_nonneg : ∀ v : V, (0 : ℤ) ≤ ((T.degree v : ℤ) - 1) * ((T.degree v : ℤ) - 2) := by
    intro v
    rcases Nat.eq_or_lt_of_le (hdeg_pos v) with h1 | h2
    · simp [← h1]
    · have : (2 : ℤ) ≤ T.degree v := by exact_mod_cast h2
      nlinarith
  have hsum_deg_int : ∑ v : V, (T.degree v : ℤ) = 2 * ((n : ℤ) - 1) := by
    have hnat : (∑ v : V, (T.degree v : ℤ)) = ((∑ v : V, T.degree v : ℕ) : ℤ) := by push_cast; rfl
    rw [hnat, hsum_deg, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  have hsum_sq_ge : (4 * (n : ℝ) - 6) ≤ ∑ v : V, (T.degree v : ℝ) ^ 2 := by
    have h0 : 0 ≤ ∑ v : V, ((T.degree v : ℤ) - 1) * ((T.degree v : ℤ) - 2) :=
      Finset.sum_nonneg fun v _ => hquad_nonneg v
    rw [hquad_int, hsum_deg_int] at h0
    have h0' : 4 * (n : ℤ) - 6 ≤ ∑ v : V, (T.degree v : ℤ) ^ 2 := by linarith
    exact_mod_cast h0'
  obtain ⟨v₁, u₁, v₂, u₂, hv1, hv2, hadj1, hadj2, hu1_ge2, hu2_ge2, he₁₂⟩ :=
    tree_two_leaves_deg_ge_two T hT hn
  let e₁ : Sym2 V := s(v₁, u₁)
  let e₂ : Sym2 V := s(v₂, u₂)
  have he₁_mem : e₁ ∈ T.edgeFinset := T.mem_edgeFinset.mpr hadj1
  have he₂_mem : e₂ ∈ T.edgeFinset := T.mem_edgeFinset.mpr hadj2
  let linW : Sym2 V → ℝ := Sym2.lift ⟨fun x y => ((T.degree x : ℝ) + (T.degree y : ℝ)) / Real.sqrt 2,
    fun x y => by simp [add_comm]⟩
  let excW : Sym2 V → ℝ := fun e =>
    Sym2.lift ⟨edgeWeight T, edgeWeight_comm T⟩ e - linW e
  have hlin_sum : ∑ e ∈ T.edgeFinset, linW e =
      (∑ v : V, (T.degree v : ℝ) ^ 2) / Real.sqrt 2 := by
    have hfib : ∑ e ∈ T.edgeFinset, linW e =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ T.neighborFinset u,
          ((T.degree u : ℝ) + (T.degree v : ℝ)) / Real.sqrt 2 := by
      have hdart_left :
          ∑ d : T.Dart, ((T.degree d.fst : ℝ) + (T.degree d.snd : ℝ)) / Real.sqrt 2 =
            ∑ u : V, ∑ v ∈ T.neighborFinset u,
              ((T.degree u : ℝ) + (T.degree v : ℝ)) / Real.sqrt 2 := by
        have hbij : ∑ d : T.Dart, ((T.degree d.fst : ℝ) + (T.degree d.snd : ℝ)) / Real.sqrt 2 =
            ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => T.Adj p.1 p.2),
              ((T.degree p.1 : ℝ) + (T.degree p.2 : ℝ)) / Real.sqrt 2 := by
          refine Finset.sum_bij (fun d _ => (d.fst, d.snd))
            (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
            (fun d₁ _ d₂ _ h => by
              cases d₁; cases d₂
              simp only [Prod.mk.injEq] at h
              congr 1; ext <;> [exact h.1; exact h.2])
            (fun p hp => by
              have hadj : T.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
              exact ⟨⟨p, hadj⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp [SimpleGraph.mem_neighborFinset]
      have hdart_right :
          ∑ d : T.Dart, ((T.degree d.fst : ℝ) + (T.degree d.snd : ℝ)) / Real.sqrt 2 =
            2 * ∑ e ∈ T.edgeFinset, linW e := by
        rw [Finset.mul_sum]
        have hfib' := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset T.Dart)) (t := T.edgeFinset)
          (g := SimpleGraph.Dart.edge)
          (fun d _ => T.mem_edgeFinset.mpr d.edge_mem)
          (f := fun d : T.Dart => ((T.degree d.fst : ℝ) + (T.degree d.snd : ℝ)) / Real.sqrt 2)
        rw [← hfib']
        refine Finset.sum_congr rfl fun e he => ?_
        induction e with | h u v =>
        have hadj : T.Adj u v := T.mem_edgeFinset.mp he
        let d₁ : T.Dart := ⟨(u, v), hadj⟩
        let d₂ : T.Dart := ⟨(v, u), hadj.symm⟩
        have hset : Finset.univ.filter (fun d : T.Dart => d.edge = s(u, v)) = {d₁, d₂} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hd
            rcases Sym2.eq_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; ext <;> assumption
            · right; ext <;> assumption
          · rintro (rfl | rfl) <;> simp [d₁, d₂, Sym2.eq_swap]
        have hd12 : d₁ ≠ d₂ := fun h => hadj.ne (congrArg (fun d => d.fst) h)
        rw [hset, Finset.sum_pair hd12]
        simp only [linW, Sym2.lift_mk, d₁, d₂]
        ring
      linarith
    rw [hfib]
    have hsplit : ∀ u : V, ∑ v ∈ T.neighborFinset u,
        ((T.degree u : ℝ) + (T.degree v : ℝ)) / Real.sqrt 2 =
        ((T.degree u : ℝ) ^ 2 + ∑ v ∈ T.neighborFinset u, (T.degree v : ℝ)) / Real.sqrt 2 := by
      intro u
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
        T.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
    have hsym : ∑ u : V, ∑ v ∈ T.neighborFinset u, (T.degree v : ℝ) =
        ∑ v : V, (T.degree v : ℝ) ^ 2 := by
      have hind1 : ∀ x : V, ∑ y ∈ T.neighborFinset x, (T.degree y : ℝ) =
          ∑ y : V, if T.Adj x y then (T.degree y : ℝ) else 0 := fun x => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext y; simp [T.mem_neighborFinset]) fun _ _ => rfl
      have hind2 : ∀ y : V, ∑ x ∈ T.neighborFinset y, (T.degree y : ℝ) =
          ∑ x : V, if T.Adj x y then (T.degree y : ℝ) else 0 := fun y => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext x; simp [T.mem_neighborFinset, T.adj_comm]) fun _ _ => rfl
      have hswap_sum : ∑ u : V, ∑ v ∈ T.neighborFinset u, (T.degree v : ℝ) =
          ∑ v : V, ∑ u ∈ T.neighborFinset v, (T.degree v : ℝ) := by
        simp_rw [hind1, hind2]
        exact Finset.sum_comm
      rw [hswap_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_const, T.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
    simp_rw [hsplit, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, hsym]
    ring
  have hexc_nonneg : ∀ e : Sym2 V, 0 ≤ excW e := by
    intro e
    induction e with | h x y =>
    simp only [excW, linW, Sym2.lift_mk, edgeWeight]
    linarith [add_div_sqrt_two_le_sqrt (T.degree x : ℝ) (T.degree y : ℝ)]
  have hexc_e1 : Real.sqrt 5 - 3 / Real.sqrt 2 ≤ excW e₁ := by
    simp only [excW, linW, e₁, Sym2.lift_mk, edgeWeight, hv1, Nat.cast_one, one_pow]
    exact leaf_edge_excess_le (by exact_mod_cast hu1_ge2)
  have hexc_e2 : Real.sqrt 5 - 3 / Real.sqrt 2 ≤ excW e₂ := by
    simp only [excW, linW, e₂, Sym2.lift_mk, edgeWeight, hv2, Nat.cast_one, one_pow]
    exact leaf_edge_excess_le (by exact_mod_cast hu2_ge2)
  have hexc_sum : 2 * (Real.sqrt 5 - 3 / Real.sqrt 2) ≤ ∑ e ∈ T.edgeFinset, excW e := by
    have he₂_erase : e₂ ∈ T.edgeFinset.erase e₁ := Finset.mem_erase.mpr ⟨he₁₂.symm, he₂_mem⟩
    rw [← Finset.add_sum_erase T.edgeFinset excW he₁_mem,
      ← Finset.add_sum_erase (T.edgeFinset.erase e₁) excW he₂_erase]
    have hrest : 0 ≤ ∑ e ∈ (T.edgeFinset.erase e₁).erase e₂, excW e :=
      Finset.sum_nonneg fun e _ => hexc_nonneg e
    linarith
  have hSO_eq : somborIndex T = ∑ e ∈ T.edgeFinset, linW e + ∑ e ∈ T.edgeFinset, excW e := by
    rw [somborIndex, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp [excW]; ring
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmin_rewrite : (4 * (n : ℝ) - 6) / Real.sqrt 2 + 2 * (Real.sqrt 5 - 3 / Real.sqrt 2) =
      somborMinBound n := by
    dsimp [somborMinBound]
    field_simp [h2_pos.ne']
    nlinarith [h2_sq]
  have hlin_ge : (4 * (n : ℝ) - 6) / Real.sqrt 2 ≤ (∑ v : V, (T.degree v : ℝ) ^ 2) / Real.sqrt 2 :=
    div_le_div_of_nonneg_right hsum_sq_ge h2_pos.le
  have hge : somborMinBound n ≤ somborIndex T := by
    rw [hSO_eq, hlin_sum, ← hmin_rewrite]
    linarith
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have hlin_eq : (∑ v : V, (T.degree v : ℝ) ^ 2) / Real.sqrt 2 = (4 * (n : ℝ) - 6) / Real.sqrt 2 := by
      rw [hSO_eq, hlin_sum, ← hmin_rewrite] at heq
      linarith
    have hsq_eq_real : ∑ v : V, (T.degree v : ℝ) ^ 2 = 4 * (n : ℝ) - 6 := by
      field_simp [h2_pos.ne'] at hlin_eq
      linarith
    have hsq_eq_int : ∑ v : V, (T.degree v : ℤ) ^ 2 = 4 * (n : ℤ) - 6 := by
      exact_mod_cast hsq_eq_real
    have hquad_zero : ∑ v : V, ((T.degree v : ℤ) - 1) * ((T.degree v : ℤ) - 2) = 0 := by
      rw [hquad_int, hsum_deg_int, hsq_eq_int]
      ring
    have hdeg_12 : ∀ v : V, T.degree v = 1 ∨ T.degree v = 2 := by
      intro v
      have hv0 : ((T.degree v : ℤ) - 1) * ((T.degree v : ℤ) - 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hquad_nonneg w)).mp hquad_zero v (Finset.mem_univ v)
      rcases mul_eq_zero.mp hv0 with h1 | h2
      · left; exact_mod_cast sub_eq_zero.mp h1
      · right; exact_mod_cast sub_eq_zero.mp h2
    exact isTree_iso_pathGraph_of_deg_le_two T hT (by omega) hdeg_12
  · rintro ⟨e⟩
    classical
    rw [iso_somborIndex_eq T (SimpleGraph.pathGraph n) e, somborIndex_pathGraph hn]

/-- Theorem 2.8: minimum Sombor index among connected graphs (`n ≥ 3`) with `κ(G) ≤ k`. -/
theorem theorem_2_8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (_hk : 1 ≤ k)
    (_hcut : ¬ IsVertexConnected G (k + 1)) :
    somborMinBound (Fintype.card V) ≤ somborIndex G ∧
      (somborIndex G = somborMinBound (Fintype.card V) ↔
        Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  obtain ⟨hT_ge, hT_iff⟩ := tree_somborIndex_ge T hT hn
  refine ⟨hT_ge.trans (somborIndex_le_of_le hTG), ?_⟩
  constructor
  · intro heq
    have hGT : G = T := by
      by_contra hne
      have hlt := somborIndex_lt_of_lt (lt_of_le_of_ne hTG (Ne.symm hne))
      linarith
    rw [hGT]
    exact hT_iff.mp (by rw [← somborIndex_eq_of_eq hGT, heq])
  · rintro ⟨e⟩
    rw [iso_somborIndex_eq G (SimpleGraph.pathGraph (Fintype.card V)) e, somborIndex_pathGraph hn]

/-- Corollary 2.9: minimum Sombor index among connected graphs (`n ≥ 3`) with `κ'(G) ≤ k`. -/
theorem corollary_2_9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hk : 1 ≤ k)
    (hecut : ¬ G.IsEdgeConnected (k + 1)) :
    somborMinBound (Fintype.card V) ≤ somborIndex G ∧
      (somborIndex G = somborMinBound (Fintype.card V) ↔
        Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) :=
  theorem_2_8 G hconn hn hk fun hvc => hecut (whitney_connectivity G (k + 1) hvc)

/-- Universal form of Theorem 2.8 for all `n ≥ 1` (`SO(P_n) ≤ SO(G)`, noting `P_2 = K_2` has `SO(P_2) = √2`). -/
theorem theorem_2_8_all_n {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    [DecidableRel (SimpleGraph.pathGraph (Fintype.card V)).Adj]
    (hconn : G.Connected) (hn : 1 ≤ Fintype.card V) (hk : 1 ≤ k)
    (hcut : ¬ IsVertexConnected G (k + 1)) :
    somborIndex (SimpleGraph.pathGraph (Fintype.card V)) ≤ somborIndex G ∧
      (somborIndex G = somborIndex (SimpleGraph.pathGraph (Fintype.card V)) ↔
        Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) := by
  by_cases hn3 : 3 ≤ Fintype.card V
  · rw [somborIndex_pathGraph hn3]
    exact theorem_2_8 G hconn hn3 hk hcut
  · have hn12 : Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
    rcases hn12 with h1 | h2
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have e : G ≃g SimpleGraph.pathGraph (Fintype.card V) :=
        { toEquiv := Fintype.equivFin V
          map_rel_iff' := @fun a b => by
            have hab : a = b := Subsingleton.elim a b
            subst hab
            simp }
      have heq := iso_somborIndex_eq _ _ e
      exact ⟨heq.symm.le, ⟨fun _ => ⟨e⟩, fun _ => heq⟩⟩
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hG_top : G = ⊤ := by
        ext a b
        constructor
        · intro h; exact h.ne
        · intro hab
          rw [SimpleGraph.top_adj] at hab
          obtain ⟨w⟩ := hconn.preconnected a b
          have hw : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne hab
          have hadj := w.adj_snd hw
          have hsnd : w.snd = b := by
            by_contra hsne
            have h1 : w.snd = a := by
              by_contra hsa
              have hsub : ({a, b, w.snd} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
              have hcard3 : ({a, b, w.snd} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hsne)]
                simp [hab, Ne.symm hsa]
              omega
            exact (G.ne_of_adj hadj) h1.symm
          exact hsnd ▸ hadj
      have hP2_top : SimpleGraph.pathGraph (Fintype.card V) = ⊤ := by
        rw [h2]; exact SimpleGraph.pathGraph_two_eq_top
      have e : G ≃g SimpleGraph.pathGraph (Fintype.card V) :=
        { toEquiv := Fintype.equivFin V
          map_rel_iff' := @fun a b => by
            rw [hG_top, hP2_top]
            simp only [SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
      have heq := iso_somborIndex_eq _ _ e
      exact ⟨heq.symm.le, ⟨fun _ => ⟨e⟩, fun _ => heq⟩⟩

end MinimumGraph

section HayatRehmanCounterexample

/-- Section 3 of arXiv:2208.11124v1:
`f(x, y) = √(x^2 + y^2) - √(x^2 + 4) - √(y^2 + 4)` is strictly decreasing in `x`
for `x ≥ 2` and `y > 2` (and constant `= -√8` when `y = 2`), refuting the monotonicity
claim in Hayat–Rehman [8]. -/
theorem hayat_rehman_f_strictAnti_left {x₁ x₂ y : ℝ}
    (_hx₁ : 2 ≤ x₁) (hx : x₁ < x₂) (hy : 2 < y) :
    Real.sqrt (x₂ ^ 2 + y ^ 2) - Real.sqrt (x₂ ^ 2 + 4) - Real.sqrt (y ^ 2 + 4) <
      Real.sqrt (x₁ ^ 2 + y ^ 2) - Real.sqrt (x₁ ^ 2 + 4) - Real.sqrt (y ^ 2 + 4) := by
  have hx₁_nn : 0 ≤ x₁ := by linarith
  have hnum : 0 < y ^ 2 - 4 := by nlinarith
  have h1 : 0 < Real.sqrt (x₁ ^ 2 + y ^ 2) + Real.sqrt (x₁ ^ 2 + 4) := by
    have : 0 < Real.sqrt (x₁ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have : 0 ≤ Real.sqrt (x₁ ^ 2 + y ^ 2) := Real.sqrt_nonneg _
    linarith
  have h2 : 0 < Real.sqrt (x₂ ^ 2 + y ^ 2) + Real.sqrt (x₂ ^ 2 + 4) := by
    have : 0 < Real.sqrt (x₂ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have : 0 ≤ Real.sqrt (x₂ ^ 2 + y ^ 2) := Real.sqrt_nonneg _
    linarith
  have hs1 : Real.sqrt (x₁ ^ 2 + y ^ 2) < Real.sqrt (x₂ ^ 2 + y ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hs2 : Real.sqrt (x₁ ^ 2 + 4) < Real.sqrt (x₂ ^ 2 + 4) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hden : Real.sqrt (x₁ ^ 2 + y ^ 2) + Real.sqrt (x₁ ^ 2 + 4) <
      Real.sqrt (x₂ ^ 2 + y ^ 2) + Real.sqrt (x₂ ^ 2 + 4) := by linarith
  have hid1 : Real.sqrt (x₁ ^ 2 + y ^ 2) - Real.sqrt (x₁ ^ 2 + 4) =
      (y ^ 2 - 4) / (Real.sqrt (x₁ ^ 2 + y ^ 2) + Real.sqrt (x₁ ^ 2 + 4)) := by
    field_simp [h1.ne']
    have ha := Real.sq_sqrt (show 0 ≤ x₁ ^ 2 + y ^ 2 by positivity)
    have hb := Real.sq_sqrt (show 0 ≤ x₁ ^ 2 + 4 by positivity)
    nlinarith
  have hid2 : Real.sqrt (x₂ ^ 2 + y ^ 2) - Real.sqrt (x₂ ^ 2 + 4) =
      (y ^ 2 - 4) / (Real.sqrt (x₂ ^ 2 + y ^ 2) + Real.sqrt (x₂ ^ 2 + 4)) := by
    field_simp [h2.ne']
    have ha := Real.sq_sqrt (show 0 ≤ x₂ ^ 2 + y ^ 2 by positivity)
    have hb := Real.sq_sqrt (show 0 ≤ x₂ ^ 2 + 4 by positivity)
    nlinarith
  have hdiv := div_lt_div_of_pos_left hnum h1 hden
  linarith

theorem hayat_rehman_f_anti_left {x₁ x₂ y : ℝ}
    (hx₁ : 2 ≤ x₁) (hx : x₁ < x₂) (hy : 2 ≤ y) :
    Real.sqrt (x₂ ^ 2 + y ^ 2) - Real.sqrt (x₂ ^ 2 + 4) - Real.sqrt (y ^ 2 + 4) ≤
      Real.sqrt (x₁ ^ 2 + y ^ 2) - Real.sqrt (x₁ ^ 2 + 4) - Real.sqrt (y ^ 2 + 4) := by
  rcases eq_or_lt_of_le hy with rfl | hy_gt
  · norm_num
  · exact (hayat_rehman_f_strictAnti_left hx₁ hx hy_gt).le

/-- Directed edge helper for `counterGamma` (`Γ`), symmetrized in `counterGamma`. -/
def counterGammaRel (i j : ℕ) : Bool :=
  (i == 0 && j == 1) || (i == 0 && j == 2) || (i == 1 && j == 2) ||
  (i == 2 && j == 3) || (i == 3 && j == 4) || (i == 3 && j == 5) ||
  (i == 0 && decide (6 ≤ j) && decide (j ≤ 11)) ||
  (i == 1 && decide (12 ≤ j) && decide (j ≤ 17))

/-- Directed edge helper for `counterGammaAlpha` (`Γ_α`), symmetrized in `counterGammaAlpha`. -/
def counterGammaAlphaRel (i j : ℕ) : Bool :=
  (i == 0 && j == 4) || (i == 1 && j == 4) ||
  (i == 0 && j == 2) || (i == 1 && j == 2) ||
  (i == 2 && j == 3) || (i == 3 && j == 5) ||
  (i == 0 && decide (6 ≤ j) && decide (j ≤ 11)) ||
  (i == 1 && decide (12 ≤ j) && decide (j ≤ 17))

private lemma fin18_vals :
    (0 : Fin 18).val = 0 ∧ (1 : Fin 18).val = 1 ∧ (2 : Fin 18).val = 2 ∧
    (3 : Fin 18).val = 3 ∧ (4 : Fin 18).val = 4 ∧ (5 : Fin 18).val = 5 := by decide

/-- Explicit 18-vertex counterexample graph `Γ` from Figure 2 of arXiv:2208.11124v1 (`d(x₁) = d(x₂) = 8`).
Vertices `0..5`: `x₁`, `x₂`, `c`, `y`, `y₁`, `y₂`; `6..11`: 6 leaves on `x₁`; `12..17`: 6 leaves on `x₂`. -/
def counterGamma : SimpleGraph (Fin 18) where
  Adj i j := (counterGammaRel i.val j.val || counterGammaRel j.val i.val) = true
  symm := ⟨fun _ _ h => by rwa [Bool.or_comm] at h⟩
  loopless := ⟨fun i h => by
    simp only [counterGammaRel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    omega⟩

/-- The α-switched graph `Γ_α` corresponding to `counterGamma`. -/
def counterGammaAlpha : SimpleGraph (Fin 18) where
  Adj i j := (counterGammaAlphaRel i.val j.val || counterGammaAlphaRel j.val i.val) = true
  symm := ⟨fun _ _ h => by rwa [Bool.or_comm] at h⟩
  loopless := ⟨fun i h => by
    simp only [counterGammaAlphaRel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    omega⟩

instance : DecidableRel counterGamma.Adj :=
  fun i j => inferInstanceAs (Decidable ((counterGammaRel i.val j.val || counterGammaRel j.val i.val) = true))

instance : DecidableRel counterGammaAlpha.Adj :=
  fun i j => inferInstanceAs (Decidable ((counterGammaAlphaRel i.val j.val || counterGammaAlphaRel j.val i.val) = true))

private lemma mem_counterGamma_neighborFinset (u v : Fin 18) :
    v ∈ counterGamma.neighborFinset u ↔
      (counterGammaRel u.val v.val || counterGammaRel v.val u.val) = true := by
  rw [SimpleGraph.mem_neighborFinset]
  rfl

private lemma mem_counterGammaAlpha_neighborFinset (u v : Fin 18) :
    v ∈ counterGammaAlpha.neighborFinset u ↔
      (counterGammaAlphaRel u.val v.val || counterGammaAlphaRel v.val u.val) = true := by
  rw [SimpleGraph.mem_neighborFinset]
  rfl

private lemma mem_counterGamma_0_aux (v : Fin 18) :
    (counterGammaRel 0 v.val || counterGammaRel v.val 0) = true ↔
      v.val = 1 ∨ v.val = 2 ∨ (6 ≤ v.val ∧ v.val ≤ 11) := by
  revert v; decide

private lemma mem_counterGamma_1_aux (v : Fin 18) :
    (counterGammaRel 1 v.val || counterGammaRel v.val 1) = true ↔
      v.val = 0 ∨ v.val = 2 ∨ (12 ≤ v.val ∧ v.val ≤ 17) := by
  revert v; decide

private lemma mem_counterGamma_2_aux (v : Fin 18) :
    (counterGammaRel 2 v.val || counterGammaRel v.val 2) = true ↔
      v.val = 0 ∨ v.val = 1 ∨ v.val = 3 := by
  revert v; decide

private lemma mem_counterGamma_3_aux (v : Fin 18) :
    (counterGammaRel 3 v.val || counterGammaRel v.val 3) = true ↔
      v.val = 2 ∨ v.val = 4 ∨ v.val = 5 := by
  revert v; decide

private lemma mem_counterGamma_4_aux (v : Fin 18) :
    (counterGammaRel 4 v.val || counterGammaRel v.val 4) = true ↔ v.val = 3 := by
  revert v; decide

private lemma mem_counterGamma_5_aux (v : Fin 18) :
    (counterGammaRel 5 v.val || counterGammaRel v.val 5) = true ↔ v.val = 3 := by
  revert v; decide

private lemma mem_counterGamma_leaf1_aux (u v : Fin 18) :
    6 ≤ u.val ∧ u.val ≤ 11 →
      ((counterGammaRel u.val v.val || counterGammaRel v.val u.val) = true ↔ v.val = 0) := by
  revert u v; decide

private lemma mem_counterGamma_leaf2_aux (u v : Fin 18) :
    12 ≤ u.val ∧ u.val ≤ 17 →
      ((counterGammaRel u.val v.val || counterGammaRel v.val u.val) = true ↔ v.val = 1) := by
  revert u v; decide

private lemma mem_counterGammaAlpha_0_aux (v : Fin 18) :
    (counterGammaAlphaRel 0 v.val || counterGammaAlphaRel v.val 0) = true ↔
      v.val = 2 ∨ v.val = 4 ∨ (6 ≤ v.val ∧ v.val ≤ 11) := by
  revert v; decide

private lemma mem_counterGammaAlpha_1_aux (v : Fin 18) :
    (counterGammaAlphaRel 1 v.val || counterGammaAlphaRel v.val 1) = true ↔
      v.val = 2 ∨ v.val = 4 ∨ (12 ≤ v.val ∧ v.val ≤ 17) := by
  revert v; decide

private lemma mem_counterGammaAlpha_2_aux (v : Fin 18) :
    (counterGammaAlphaRel 2 v.val || counterGammaAlphaRel v.val 2) = true ↔
      v.val = 0 ∨ v.val = 1 ∨ v.val = 3 := by
  revert v; decide

private lemma mem_counterGammaAlpha_3_aux (v : Fin 18) :
    (counterGammaAlphaRel 3 v.val || counterGammaAlphaRel v.val 3) = true ↔
      v.val = 2 ∨ v.val = 5 := by
  revert v; decide

private lemma mem_counterGammaAlpha_4_aux (v : Fin 18) :
    (counterGammaAlphaRel 4 v.val || counterGammaAlphaRel v.val 4) = true ↔
      v.val = 0 ∨ v.val = 1 := by
  revert v; decide

private lemma mem_counterGammaAlpha_5_aux (v : Fin 18) :
    (counterGammaAlphaRel 5 v.val || counterGammaAlphaRel v.val 5) = true ↔ v.val = 3 := by
  revert v; decide

private lemma mem_counterGammaAlpha_leaf1_aux (u v : Fin 18) :
    6 ≤ u.val ∧ u.val ≤ 11 →
      ((counterGammaAlphaRel u.val v.val || counterGammaAlphaRel v.val u.val) = true ↔ v.val = 0) := by
  revert u v; decide

private lemma mem_counterGammaAlpha_leaf2_aux (u v : Fin 18) :
    12 ≤ u.val ∧ u.val ≤ 17 →
      ((counterGammaAlphaRel u.val v.val || counterGammaAlphaRel v.val u.val) = true ↔ v.val = 1) := by
  revert u v; decide

lemma counterGamma_degree_eq (i : Fin 18) :
    counterGamma.degree i =
      if i.val = 0 then 8 else if i.val = 1 then 8 else if i.val = 2 then 3
      else if i.val = 3 then 3 else 1 := by
  rcases fin18_vals with ⟨f0, f1, f2, f3, f4, f5⟩
  have hi_lt : i.val < 18 := i.isLt
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h0 : i.val = 0
  · rw [if_pos h0]
    have hset : counterGamma.neighborFinset i =
        {1, 2} ∪ Finset.univ.filter (fun v : Fin 18 => 6 ≤ v.val ∧ v.val ≤ 11) := by
      ext v
      rw [mem_counterGamma_neighborFinset, h0, mem_counterGamma_0_aux]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, f1, f2]
      tauto
    have hcard6 : (Finset.univ.filter (fun v : Fin 18 => 6 ≤ v.val ∧ v.val ≤ 11)).card = 6 := by
      have hb : Finset.univ.filter (fun v : Fin 18 => 6 ≤ v.val ∧ v.val ≤ 11) =
          (Finset.univ : Finset (Fin 6)).image (fun k => ⟨k.val + 6, by omega⟩) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv; exact ⟨⟨v.val - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨k, rfl⟩; dsimp; omega
      rw [hb, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val h; simpa using this)), Finset.card_fin]
    have hdisj : Disjoint ({1, 2} : Finset (Fin 18))
        (Finset.univ.filter (fun v : Fin 18 => 6 ≤ v.val ∧ v.val ≤ 11)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.ext_iff, f1, f2] at hv1 hv2
      omega
    rw [hset, Finset.card_union_of_disjoint hdisj, hcard6, Finset.card_pair (by decide)]
  · rw [if_neg h0]
    by_cases h1 : i.val = 1
    · rw [if_pos h1]
      have hset : counterGamma.neighborFinset i =
          {0, 2} ∪ Finset.univ.filter (fun v : Fin 18 => 12 ≤ v.val ∧ v.val ≤ 17) := by
        ext v
        rw [mem_counterGamma_neighborFinset, h1, mem_counterGamma_1_aux]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.ext_iff, f0, f2]
        tauto
      have hcard6 : (Finset.univ.filter (fun v : Fin 18 => 12 ≤ v.val ∧ v.val ≤ 17)).card = 6 := by
        have hb : Finset.univ.filter (fun v : Fin 18 => 12 ≤ v.val ∧ v.val ≤ 17) =
            (Finset.univ : Finset (Fin 6)).image (fun k => ⟨k.val + 12, by omega⟩) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hv; exact ⟨⟨v.val - 12, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨k, rfl⟩; dsimp; omega
        rw [hb, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; simpa using this)), Finset.card_fin]
      have hdisj : Disjoint ({0, 2} : Finset (Fin 18))
          (Finset.univ.filter (fun v : Fin 18 => 12 ≤ v.val ∧ v.val ≤ 17)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.ext_iff, f0, f2] at hv1 hv2
        omega
      rw [hset, Finset.card_union_of_disjoint hdisj, hcard6, Finset.card_pair (by decide)]
    · rw [if_neg h1]
      by_cases h2 : i.val = 2
      · rw [if_pos h2]
        have hset : counterGamma.neighborFinset i = {0, 1, 3} := by
          ext v
          rw [mem_counterGamma_neighborFinset, h2, mem_counterGamma_2_aux]
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f0, f1, f3]
        rw [hset]; decide
      · rw [if_neg h2]
        by_cases h3 : i.val = 3
        · rw [if_pos h3]
          have hset : counterGamma.neighborFinset i = {2, 4, 5} := by
            ext v
            rw [mem_counterGamma_neighborFinset, h3, mem_counterGamma_3_aux]
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f2, f4, f5]
          rw [hset]; decide
        · rw [if_neg h3]
          by_cases h4 : i.val = 4
          · have hset : counterGamma.neighborFinset i = {3} := by
              ext v
              rw [mem_counterGamma_neighborFinset, h4, mem_counterGamma_4_aux]
              simp only [Finset.mem_singleton, Fin.ext_iff, f3]
            rw [hset, Finset.card_singleton]
          · by_cases h5 : i.val = 5
            · have hset : counterGamma.neighborFinset i = {3} := by
                ext v
                rw [mem_counterGamma_neighborFinset, h5, mem_counterGamma_5_aux]
                simp only [Finset.mem_singleton, Fin.ext_iff, f3]
              rw [hset, Finset.card_singleton]
            · by_cases h6 : 6 ≤ i.val ∧ i.val ≤ 11
              · have hset : counterGamma.neighborFinset i = {0} := by
                  ext v
                  rw [mem_counterGamma_neighborFinset, mem_counterGamma_leaf1_aux i v h6]
                  simp only [Finset.mem_singleton, Fin.ext_iff, f0]
                rw [hset, Finset.card_singleton]
              · have h12 : 12 ≤ i.val ∧ i.val ≤ 17 := by omega
                have hset : counterGamma.neighborFinset i = {1} := by
                  ext v
                  rw [mem_counterGamma_neighborFinset, mem_counterGamma_leaf2_aux i v h12]
                  simp only [Finset.mem_singleton, Fin.ext_iff, f1]
                rw [hset, Finset.card_singleton]

lemma counterGammaAlpha_degree_eq (i : Fin 18) :
    counterGammaAlpha.degree i =
      if i.val = 0 then 8 else if i.val = 1 then 8 else if i.val = 2 then 3
      else if i.val = 3 then 2 else if i.val = 4 then 2 else 1 := by
  rcases fin18_vals with ⟨f0, f1, f2, f3, f4, f5⟩
  have hi_lt : i.val < 18 := i.isLt
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h0 : i.val = 0
  · rw [if_pos h0]
    have hset : counterGammaAlpha.neighborFinset i =
        {2, 4} ∪ Finset.univ.filter (fun v : Fin 18 => 6 ≤ v.val ∧ v.val ≤ 11) := by
      ext v
      rw [mem_counterGammaAlpha_neighborFinset, h0, mem_counterGammaAlpha_0_aux]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, f2, f4]
      tauto
    have hcard6 : (Finset.univ.filter (fun v : Fin 18 => 6 ≤ v.val ∧ v.val ≤ 11)).card = 6 := by
      have hb : Finset.univ.filter (fun v : Fin 18 => 6 ≤ v.val ∧ v.val ≤ 11) =
          (Finset.univ : Finset (Fin 6)).image (fun k => ⟨k.val + 6, by omega⟩) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv; exact ⟨⟨v.val - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨k, rfl⟩; dsimp; omega
      rw [hb, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val h; simpa using this)), Finset.card_fin]
    have hdisj : Disjoint ({2, 4} : Finset (Fin 18))
        (Finset.univ.filter (fun v : Fin 18 => 6 ≤ v.val ∧ v.val ≤ 11)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.ext_iff, f2, f4] at hv1 hv2
      omega
    rw [hset, Finset.card_union_of_disjoint hdisj, hcard6, Finset.card_pair (by decide)]
  · rw [if_neg h0]
    by_cases h1 : i.val = 1
    · rw [if_pos h1]
      have hset : counterGammaAlpha.neighborFinset i =
          {2, 4} ∪ Finset.univ.filter (fun v : Fin 18 => 12 ≤ v.val ∧ v.val ≤ 17) := by
        ext v
        rw [mem_counterGammaAlpha_neighborFinset, h1, mem_counterGammaAlpha_1_aux]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.ext_iff, f2, f4]
        tauto
      have hcard6 : (Finset.univ.filter (fun v : Fin 18 => 12 ≤ v.val ∧ v.val ≤ 17)).card = 6 := by
        have hb : Finset.univ.filter (fun v : Fin 18 => 12 ≤ v.val ∧ v.val ≤ 17) =
            (Finset.univ : Finset (Fin 6)).image (fun k => ⟨k.val + 12, by omega⟩) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hv; exact ⟨⟨v.val - 12, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨k, rfl⟩; dsimp; omega
        rw [hb, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; simpa using this)), Finset.card_fin]
      have hdisj : Disjoint ({2, 4} : Finset (Fin 18))
          (Finset.univ.filter (fun v : Fin 18 => 12 ≤ v.val ∧ v.val ≤ 17)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.ext_iff, f2, f4] at hv1 hv2
        omega
      rw [hset, Finset.card_union_of_disjoint hdisj, hcard6, Finset.card_pair (by decide)]
    · rw [if_neg h1]
      by_cases h2 : i.val = 2
      · rw [if_pos h2]
        have hset : counterGammaAlpha.neighborFinset i = {0, 1, 3} := by
          ext v
          rw [mem_counterGammaAlpha_neighborFinset, h2, mem_counterGammaAlpha_2_aux]
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f0, f1, f3]
        rw [hset]; decide
      · rw [if_neg h2]
        by_cases h3 : i.val = 3
        · rw [if_pos h3]
          have hset : counterGammaAlpha.neighborFinset i = {2, 5} := by
            ext v
            rw [mem_counterGammaAlpha_neighborFinset, h3, mem_counterGammaAlpha_3_aux]
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f2, f5]
          rw [hset]; decide
        · rw [if_neg h3]
          by_cases h4 : i.val = 4
          · rw [if_pos h4]
            have hset : counterGammaAlpha.neighborFinset i = {0, 1} := by
              ext v
              rw [mem_counterGammaAlpha_neighborFinset, h4, mem_counterGammaAlpha_4_aux]
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f0, f1]
            rw [hset]; decide
          · rw [if_neg h4]
            by_cases h5 : i.val = 5
            · have hset : counterGammaAlpha.neighborFinset i = {3} := by
                ext v
                rw [mem_counterGammaAlpha_neighborFinset, h5, mem_counterGammaAlpha_5_aux]
                simp only [Finset.mem_singleton, Fin.ext_iff, f3]
              rw [hset, Finset.card_singleton]
            · by_cases h6 : 6 ≤ i.val ∧ i.val ≤ 11
              · have hset : counterGammaAlpha.neighborFinset i = {0} := by
                  ext v
                  rw [mem_counterGammaAlpha_neighborFinset, mem_counterGammaAlpha_leaf1_aux i v h6]
                  simp only [Finset.mem_singleton, Fin.ext_iff, f0]
                rw [hset, Finset.card_singleton]
              · have h12 : 12 ≤ i.val ∧ i.val ≤ 17 := by omega
                have hset : counterGammaAlpha.neighborFinset i = {1} := by
                  ext v
                  rw [mem_counterGammaAlpha_neighborFinset, mem_counterGammaAlpha_leaf2_aux i v h12]
                  simp only [Finset.mem_singleton, Fin.ext_iff, f1]
                rw [hset, Finset.card_singleton]

private def cgLeaves1 : Finset (Fin 18) :=
  Finset.univ.filter (fun v : Fin 18 => 6 ≤ v.val ∧ v.val ≤ 11)

private def cgLeaves2 : Finset (Fin 18) :=
  Finset.univ.filter (fun v : Fin 18 => 12 ≤ v.val ∧ v.val ≤ 17)

private lemma cgLeaves1_card : cgLeaves1.card = 6 := by
  have hb : cgLeaves1 = (Finset.univ : Finset (Fin 6)).image (fun k => ⟨k.val + 6, by omega⟩) := by
    ext v; simp only [cgLeaves1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv; exact ⟨⟨v.val - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨k, rfl⟩; dsimp; omega
  rw [hb, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simpa using this)), Finset.card_fin]

private lemma cgLeaves2_card : cgLeaves2.card = 6 := by
  have hb : cgLeaves2 = (Finset.univ : Finset (Fin 6)).image (fun k => ⟨k.val + 12, by omega⟩) := by
    ext v; simp only [cgLeaves2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv; exact ⟨⟨v.val - 12, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨k, rfl⟩; dsimp; omega
  rw [hb, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simpa using this)), Finset.card_fin]

private lemma fin18_part : (Finset.univ : Finset (Fin 18)) =
    {0, 1, 2, 3, 4, 5} ∪ (cgLeaves1 ∪ cgLeaves2) := by
  rcases fin18_vals with ⟨f0, f1, f2, f3, f4, f5⟩
  ext i
  have hi := i.isLt
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    cgLeaves1, cgLeaves2, Finset.mem_filter, true_and, Fin.ext_iff, f0, f1, f2, f3, f4, f5]
  refine iff_of_true trivial ?_
  omega

private lemma fin18_disj_core :
    Disjoint ({0, 1, 2, 3, 4, 5} : Finset (Fin 18)) (cgLeaves1 ∪ cgLeaves2) := by
  rcases fin18_vals with ⟨f0, f1, f2, f3, f4, f5⟩
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, cgLeaves1, cgLeaves2,
    Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, f0, f1, f2, f3, f4, f5] at hv1 hv2
  omega

private lemma fin18_disj_leaves : Disjoint cgLeaves1 cgLeaves2 := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [cgLeaves1, cgLeaves2, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
  omega

private lemma somborIndex_counterGamma :
    somborIndex counterGamma =
      12 * Real.sqrt 65 + Real.sqrt 128 + 2 * Real.sqrt 73 + Real.sqrt 18 + 2 * Real.sqrt 10 := by
  rcases fin18_vals with ⟨f0, f1, f2, f3, f4, f5⟩
  rw [somborIndex_eq_half_sum, fin18_part, Finset.sum_union fin18_disj_core,
    Finset.sum_union fin18_disj_leaves]
  have hw0 : ∑ v ∈ counterGamma.neighborFinset 0, edgeWeight counterGamma 0 v =
      Real.sqrt 128 + Real.sqrt 73 + 6 * Real.sqrt 65 := by
    have hN : counterGamma.neighborFinset 0 = {1, 2} ∪ cgLeaves1 := by
      ext v
      rw [mem_counterGamma_neighborFinset, f0, mem_counterGamma_0_aux]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, cgLeaves1,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, f1, f2, or_assoc]
    have hdisj : Disjoint ({1, 2} : Finset (Fin 18)) cgLeaves1 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, cgLeaves1, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, f1, f2] at h1 h2; omega
    rw [hN, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
    have hl : ∀ v ∈ cgLeaves1, edgeWeight counterGamma 0 v = Real.sqrt 65 := by
      intro v hv
      dsimp only [cgLeaves1] at hv
      have hv' := (Finset.mem_filter.mp hv).2
      simp only [edgeWeight, counterGamma_degree_eq]
      rw [if_pos f0, if_neg (by omega : v.val ≠ 0), if_neg (by omega : v.val ≠ 1),
        if_neg (by omega : v.val ≠ 2), if_neg (by omega : v.val ≠ 3)]
      norm_num
    rw [Finset.sum_congr rfl hl, Finset.sum_const, cgLeaves1_card, nsmul_eq_mul]
    simp only [edgeWeight, counterGamma_degree_eq, f0, f1, f2]
    norm_num
  have hw1 : ∑ v ∈ counterGamma.neighborFinset 1, edgeWeight counterGamma 1 v =
      Real.sqrt 128 + Real.sqrt 73 + 6 * Real.sqrt 65 := by
    have hN : counterGamma.neighborFinset 1 = {0, 2} ∪ cgLeaves2 := by
      ext v
      rw [mem_counterGamma_neighborFinset, f1, mem_counterGamma_1_aux]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, cgLeaves2,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, f0, f2, or_assoc]
    have hdisj : Disjoint ({0, 2} : Finset (Fin 18)) cgLeaves2 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, cgLeaves2, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, f0, f2] at h1 h2; omega
    rw [hN, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
    have hl : ∀ v ∈ cgLeaves2, edgeWeight counterGamma 1 v = Real.sqrt 65 := by
      intro v hv
      dsimp only [cgLeaves2] at hv
      have hv' := (Finset.mem_filter.mp hv).2
      simp only [edgeWeight, counterGamma_degree_eq]
      rw [if_neg (by decide : (1 : Fin 18).val ≠ 0), if_pos f1,
        if_neg (by omega : v.val ≠ 0), if_neg (by omega : v.val ≠ 1),
        if_neg (by omega : v.val ≠ 2), if_neg (by omega : v.val ≠ 3)]
      norm_num
    rw [Finset.sum_congr rfl hl, Finset.sum_const, cgLeaves2_card, nsmul_eq_mul]
    simp only [edgeWeight, counterGamma_degree_eq, f0, f1, f2]
    norm_num
  have hw2 : ∑ v ∈ counterGamma.neighborFinset 2, edgeWeight counterGamma 2 v =
      2 * Real.sqrt 73 + Real.sqrt 18 := by
    have hN : counterGamma.neighborFinset 2 = {0, 1, 3} := by
      ext v
      rw [mem_counterGamma_neighborFinset, f2, mem_counterGamma_2_aux]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f0, f1, f3]
    rw [hN, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [edgeWeight, counterGamma_degree_eq, f0, f1, f2, f3]
    norm_num; ring
  have hw3 : ∑ v ∈ counterGamma.neighborFinset 3, edgeWeight counterGamma 3 v =
      Real.sqrt 18 + 2 * Real.sqrt 10 := by
    have hN : counterGamma.neighborFinset 3 = {2, 4, 5} := by
      ext v
      rw [mem_counterGamma_neighborFinset, f3, mem_counterGamma_3_aux]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f2, f4, f5]
    rw [hN, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [edgeWeight, counterGamma_degree_eq, f2, f3, f4, f5]
    norm_num; ring
  have hw4 : ∑ v ∈ counterGamma.neighborFinset 4, edgeWeight counterGamma 4 v = Real.sqrt 10 := by
    have hN : counterGamma.neighborFinset 4 = {3} := by
      ext v
      rw [mem_counterGamma_neighborFinset, f4, mem_counterGamma_4_aux]
      simp only [Finset.mem_singleton, Fin.ext_iff, f3]
    rw [hN, Finset.sum_singleton]
    simp only [edgeWeight, counterGamma_degree_eq, f3, f4]; norm_num
  have hw5 : ∑ v ∈ counterGamma.neighborFinset 5, edgeWeight counterGamma 5 v = Real.sqrt 10 := by
    have hN : counterGamma.neighborFinset 5 = {3} := by
      ext v
      rw [mem_counterGamma_neighborFinset, f5, mem_counterGamma_5_aux]
      simp only [Finset.mem_singleton, Fin.ext_iff, f3]
    rw [hN, Finset.sum_singleton]
    simp only [edgeWeight, counterGamma_degree_eq, f3, f5]; norm_num
  have hcore : ∑ u ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 18)),
      ∑ v ∈ counterGamma.neighborFinset u, edgeWeight counterGamma u v =
      (Real.sqrt 128 + Real.sqrt 73 + 6 * Real.sqrt 65) +
      (Real.sqrt 128 + Real.sqrt 73 + 6 * Real.sqrt 65) +
      (2 * Real.sqrt 73 + Real.sqrt 18) +
      (Real.sqrt 18 + 2 * Real.sqrt 10) +
      Real.sqrt 10 + Real.sqrt 10 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [hw0, hw1, hw2, hw3, hw4, hw5]
    ring
  have hl1 : ∑ u ∈ cgLeaves1, ∑ v ∈ counterGamma.neighborFinset u, edgeWeight counterGamma u v =
      6 * Real.sqrt 65 := by
    have hrow : ∀ u ∈ cgLeaves1,
        ∑ v ∈ counterGamma.neighborFinset u, edgeWeight counterGamma u v = Real.sqrt 65 := by
      intro u hu
      dsimp only [cgLeaves1] at hu
      have hu' := (Finset.mem_filter.mp hu).2
      have hN : counterGamma.neighborFinset u = {0} := by
        ext v
        rw [mem_counterGamma_neighborFinset, mem_counterGamma_leaf1_aux u v hu']
        simp only [Finset.mem_singleton, Fin.ext_iff, f0]
      rw [hN, Finset.sum_singleton]
      simp only [edgeWeight, counterGamma_degree_eq]
      rw [if_neg (by omega : u.val ≠ 0), if_neg (by omega : u.val ≠ 1),
        if_neg (by omega : u.val ≠ 2), if_neg (by omega : u.val ≠ 3), if_pos f0]
      norm_num
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, cgLeaves1_card, nsmul_eq_mul]
    norm_num
  have hl2 : ∑ u ∈ cgLeaves2, ∑ v ∈ counterGamma.neighborFinset u, edgeWeight counterGamma u v =
      6 * Real.sqrt 65 := by
    have hrow : ∀ u ∈ cgLeaves2,
        ∑ v ∈ counterGamma.neighborFinset u, edgeWeight counterGamma u v = Real.sqrt 65 := by
      intro u hu
      dsimp only [cgLeaves2] at hu
      have hu' := (Finset.mem_filter.mp hu).2
      have hN : counterGamma.neighborFinset u = {1} := by
        ext v
        rw [mem_counterGamma_neighborFinset, mem_counterGamma_leaf2_aux u v hu']
        simp only [Finset.mem_singleton, Fin.ext_iff, f1]
      rw [hN, Finset.sum_singleton]
      simp only [edgeWeight, counterGamma_degree_eq]
      rw [if_neg (by omega : u.val ≠ 0), if_neg (by omega : u.val ≠ 1),
        if_neg (by omega : u.val ≠ 2), if_neg (by omega : u.val ≠ 3),
        if_neg (by decide : (1 : Fin 18).val ≠ 0), if_pos f1]
      norm_num
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, cgLeaves2_card, nsmul_eq_mul]
    norm_num
  rw [hcore, hl1, hl2]
  ring

private lemma somborIndex_counterGammaAlpha :
    somborIndex counterGammaAlpha =
      12 * Real.sqrt 65 + 2 * Real.sqrt 68 + 2 * Real.sqrt 73 + Real.sqrt 13 + Real.sqrt 5 := by
  rcases fin18_vals with ⟨f0, f1, f2, f3, f4, f5⟩
  rw [somborIndex_eq_half_sum, fin18_part, Finset.sum_union fin18_disj_core,
    Finset.sum_union fin18_disj_leaves]
  have hw0 : ∑ v ∈ counterGammaAlpha.neighborFinset 0, edgeWeight counterGammaAlpha 0 v =
      Real.sqrt 68 + Real.sqrt 73 + 6 * Real.sqrt 65 := by
    have hN : counterGammaAlpha.neighborFinset 0 = {2, 4} ∪ cgLeaves1 := by
      ext v
      rw [mem_counterGammaAlpha_neighborFinset, f0, mem_counterGammaAlpha_0_aux]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, cgLeaves1,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, f2, f4, or_assoc]
    have hdisj : Disjoint ({2, 4} : Finset (Fin 18)) cgLeaves1 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, cgLeaves1, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, f2, f4] at h1 h2; omega
    rw [hN, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
    have hl : ∀ v ∈ cgLeaves1, edgeWeight counterGammaAlpha 0 v = Real.sqrt 65 := by
      intro v hv
      dsimp only [cgLeaves1] at hv
      have hv' := (Finset.mem_filter.mp hv).2
      simp only [edgeWeight, counterGammaAlpha_degree_eq]
      rw [if_pos f0, if_neg (by omega : v.val ≠ 0), if_neg (by omega : v.val ≠ 1),
        if_neg (by omega : v.val ≠ 2), if_neg (by omega : v.val ≠ 3),
        if_neg (by omega : v.val ≠ 4)]
      norm_num
    rw [Finset.sum_congr rfl hl, Finset.sum_const, cgLeaves1_card, nsmul_eq_mul]
    simp only [edgeWeight, counterGammaAlpha_degree_eq, f0, f2, f4]
    norm_num; ring
  have hw1 : ∑ v ∈ counterGammaAlpha.neighborFinset 1, edgeWeight counterGammaAlpha 1 v =
      Real.sqrt 68 + Real.sqrt 73 + 6 * Real.sqrt 65 := by
    have hN : counterGammaAlpha.neighborFinset 1 = {2, 4} ∪ cgLeaves2 := by
      ext v
      rw [mem_counterGammaAlpha_neighborFinset, f1, mem_counterGammaAlpha_1_aux]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, cgLeaves2,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, f2, f4, or_assoc]
    have hdisj : Disjoint ({2, 4} : Finset (Fin 18)) cgLeaves2 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, cgLeaves2, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, f2, f4] at h1 h2; omega
    rw [hN, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
    have hl : ∀ v ∈ cgLeaves2, edgeWeight counterGammaAlpha 1 v = Real.sqrt 65 := by
      intro v hv
      dsimp only [cgLeaves2] at hv
      have hv' := (Finset.mem_filter.mp hv).2
      simp only [edgeWeight, counterGammaAlpha_degree_eq]
      rw [if_neg (by decide : (1 : Fin 18).val ≠ 0), if_pos f1,
        if_neg (by omega : v.val ≠ 0), if_neg (by omega : v.val ≠ 1),
        if_neg (by omega : v.val ≠ 2), if_neg (by omega : v.val ≠ 3),
        if_neg (by omega : v.val ≠ 4)]
      norm_num
    rw [Finset.sum_congr rfl hl, Finset.sum_const, cgLeaves2_card, nsmul_eq_mul]
    simp only [edgeWeight, counterGammaAlpha_degree_eq, f1, f2, f4]
    norm_num; ring
  have hw2 : ∑ v ∈ counterGammaAlpha.neighborFinset 2, edgeWeight counterGammaAlpha 2 v =
      2 * Real.sqrt 73 + Real.sqrt 13 := by
    have hN : counterGammaAlpha.neighborFinset 2 = {0, 1, 3} := by
      ext v
      rw [mem_counterGammaAlpha_neighborFinset, f2, mem_counterGammaAlpha_2_aux]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f0, f1, f3]
    rw [hN, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [edgeWeight, counterGammaAlpha_degree_eq, f0, f1, f2, f3]
    norm_num; ring
  have hw3 : ∑ v ∈ counterGammaAlpha.neighborFinset 3, edgeWeight counterGammaAlpha 3 v =
      Real.sqrt 13 + Real.sqrt 5 := by
    have hN : counterGammaAlpha.neighborFinset 3 = {2, 5} := by
      ext v
      rw [mem_counterGammaAlpha_neighborFinset, f3, mem_counterGammaAlpha_3_aux]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f2, f5]
    rw [hN, Finset.sum_pair (by decide)]
    simp only [edgeWeight, counterGammaAlpha_degree_eq, f2, f3, f5]
    norm_num
  have hw4 : ∑ v ∈ counterGammaAlpha.neighborFinset 4, edgeWeight counterGammaAlpha 4 v =
      2 * Real.sqrt 68 := by
    have hN : counterGammaAlpha.neighborFinset 4 = {0, 1} := by
      ext v
      rw [mem_counterGammaAlpha_neighborFinset, f4, mem_counterGammaAlpha_4_aux]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, f0, f1]
    rw [hN, Finset.sum_pair (by decide)]
    simp only [edgeWeight, counterGammaAlpha_degree_eq, f0, f1, f4]
    norm_num; ring
  have hw5 : ∑ v ∈ counterGammaAlpha.neighborFinset 5, edgeWeight counterGammaAlpha 5 v =
      Real.sqrt 5 := by
    have hN : counterGammaAlpha.neighborFinset 5 = {3} := by
      ext v
      rw [mem_counterGammaAlpha_neighborFinset, f5, mem_counterGammaAlpha_5_aux]
      simp only [Finset.mem_singleton, Fin.ext_iff, f3]
    rw [hN, Finset.sum_singleton]
    simp only [edgeWeight, counterGammaAlpha_degree_eq, f3, f5]; norm_num
  have hcore : ∑ u ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 18)),
      ∑ v ∈ counterGammaAlpha.neighborFinset u, edgeWeight counterGammaAlpha u v =
      (Real.sqrt 68 + Real.sqrt 73 + 6 * Real.sqrt 65) +
      (Real.sqrt 68 + Real.sqrt 73 + 6 * Real.sqrt 65) +
      (2 * Real.sqrt 73 + Real.sqrt 13) +
      (Real.sqrt 13 + Real.sqrt 5) +
      (2 * Real.sqrt 68) + Real.sqrt 5 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [hw0, hw1, hw2, hw3, hw4, hw5]
    ring
  have hl1 : ∑ u ∈ cgLeaves1, ∑ v ∈ counterGammaAlpha.neighborFinset u, edgeWeight counterGammaAlpha u v =
      6 * Real.sqrt 65 := by
    have hrow : ∀ u ∈ cgLeaves1,
        ∑ v ∈ counterGammaAlpha.neighborFinset u, edgeWeight counterGammaAlpha u v = Real.sqrt 65 := by
      intro u hu
      dsimp only [cgLeaves1] at hu
      have hu' := (Finset.mem_filter.mp hu).2
      have hN : counterGammaAlpha.neighborFinset u = {0} := by
        ext v
        rw [mem_counterGammaAlpha_neighborFinset, mem_counterGammaAlpha_leaf1_aux u v hu']
        simp only [Finset.mem_singleton, Fin.ext_iff, f0]
      rw [hN, Finset.sum_singleton]
      simp only [edgeWeight, counterGammaAlpha_degree_eq]
      rw [if_neg (by omega : u.val ≠ 0), if_neg (by omega : u.val ≠ 1),
        if_neg (by omega : u.val ≠ 2), if_neg (by omega : u.val ≠ 3),
        if_neg (by omega : u.val ≠ 4), if_pos f0]
      norm_num
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, cgLeaves1_card, nsmul_eq_mul]
    norm_num
  have hl2 : ∑ u ∈ cgLeaves2, ∑ v ∈ counterGammaAlpha.neighborFinset u, edgeWeight counterGammaAlpha u v =
      6 * Real.sqrt 65 := by
    have hrow : ∀ u ∈ cgLeaves2,
        ∑ v ∈ counterGammaAlpha.neighborFinset u, edgeWeight counterGammaAlpha u v = Real.sqrt 65 := by
      intro u hu
      dsimp only [cgLeaves2] at hu
      have hu' := (Finset.mem_filter.mp hu).2
      have hN : counterGammaAlpha.neighborFinset u = {1} := by
        ext v
        rw [mem_counterGammaAlpha_neighborFinset, mem_counterGammaAlpha_leaf2_aux u v hu']
        simp only [Finset.mem_singleton, Fin.ext_iff, f1]
      rw [hN, Finset.sum_singleton]
      simp only [edgeWeight, counterGammaAlpha_degree_eq]
      rw [if_neg (by omega : u.val ≠ 0), if_neg (by omega : u.val ≠ 1),
        if_neg (by omega : u.val ≠ 2), if_neg (by omega : u.val ≠ 3),
        if_neg (by omega : u.val ≠ 4), if_neg (by decide : (1 : Fin 18).val ≠ 0), if_pos f1]
      norm_num
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, cgLeaves2_card, nsmul_eq_mul]
    norm_num
  rw [hcore, hl1, hl2]
  ring

/-- Formal proof of the Section 3 counterexample (`SO(Γ) < SO(Γ_α)` for `d(x₁) = d(x₂) = 8`,
refuting Lemma 3 of Hayat–Rehman 2023). -/
theorem hayat_rehman_counterexample :
    somborIndex counterGamma < somborIndex counterGammaAlpha := by
  have hs128 : Real.sqrt 128 < 11.32 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs18 : Real.sqrt 18 < 4.25 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs10 : Real.sqrt 10 < 3.17 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs68 : 8.24 < Real.sqrt 68 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs13 : 3.60 < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5 : 2.23 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [somborIndex_counterGamma, somborIndex_counterGammaAlpha]
  linarith

end HayatRehmanCounterexample

end SomborIndex
