import Mathlib

namespace MATH10221

/-! # Conway's Thrackle Conjecture (`MATH-10221`): Formal Reductions & Sharpness Witnesses

We formalize Conway's Thrackle Conjecture (1969) in standalone Lean 4.36.0 + Mathlib v4.36.0 and prove:
1. **Straight-Line Thrackle Theorem (`straightLine_thrackle_le_card`, Hopf–Pannwitz 1934 / Erdős 1946 / Perles):**
   Every finite straight-line thrackle `(G, pos)` in `ℝ²` satisfies `|E(G)| ≤ |V(G)|`, proved via
   orientation linearity (`not_openSegmentCross_of_opposite_sides`) and an injective edge-to-vertex
   charging map.
2. **Combinatorial Minimal-Counterexample & Excess-Degree Reductions:**
   - `sum_deg_sub_two_eq_two`: Any graph with `|E| = |V| + 1` and `δ ≥ 2` has `∑ v, (deg v - 2) = 2`.
   - `excess_two_branch_structure`: Any such graph has EITHER a unique vertex of degree `4` and all
     other vertices of degree `2` (figure-8 type), OR exactly two vertices of degree `3` and all
     other vertices of degree `2` (θ-graph / dumbbell type).
   - `edge_delete_to_excess_one`, `delete_deg_le_one_preserves_excess`, and
     `exists_minimal_excess_one_subgraph`: Every counterexample `|E(G)| > |V(G)|` contains an
     induced-vertex subgraph `H` on `S ⊆ V` with `δ(H) ≥ 2` and `|E(H)| = |S| + 1`, reducing
     Conway's conjecture for any hereditary graph family (including topological thrackles) to
     graphs with exact branch structure from `excess_two_branch_structure`.
3. **Sharpness Witnesses (`triangle_is_linearThrackle`, `pentagram_is_linearThrackle`):**
   Both `K_3` and the 5-cycle pentagram `C_5` (with nontrivial pairwise open-segment crossings)
   are certified straight-line thrackles achieving equality `|E| = |V|`.
-/

/-! ## Section 1: Straight-Line Thrackle Theorem (Hopf–Pannwitz 1934 / Erdős 1946 / Perles) -/

section LinearThrackle

/-- Twice the signed area (2D cross product) of triangle `(p, q, r)`. -/
def orient (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Two open line segments `(p₁, p₂)` and `(q₁, q₂)` intersect at an interior point. -/
def OpenSegmentCross (p₁ p₂ q₁ q₂ : ℝ × ℝ) : Prop :=
  ∃ t s : ℝ,
    0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
      (1 - t) * p₁.1 + t * p₂.1 = (1 - s) * q₁.1 + s * q₂.1 ∧
      (1 - t) * p₁.2 + t * p₂.2 = (1 - s) * q₁.2 + s * q₂.2

/-- A straight-line thrackle embedding `pos : V → ℝ × ℝ` of a finite simple graph `G`:
vertices are mapped injectively, no two incident edges are collinear, and every two
vertex-disjoint edges cross in their open interiors. -/
def IsLinearThrackle {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → ℝ × ℝ) : Prop :=
  Function.Injective pos ∧
  (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → orient (pos u) (pos v) (pos w) ≠ 0) ∧
  (∀ u v a b, G.Adj u v → G.Adj a b → u ≠ a → u ≠ b → v ≠ a → v ≠ b →
    OpenSegmentCross (pos u) (pos v) (pos a) (pos b))

theorem orient_antisymm (p q r : ℝ × ℝ) : orient p q r = -orient p r q := by
  unfold orient; ring

theorem orient_swap_first_two (p q r : ℝ × ℝ) : orient q p r = -orient p q r := by
  unfold orient; ring

/-- If `a` and `b` lie strictly on opposite sides of the line through `u` and `v`,
then the open segments `(u, a)` and `(v, b)` cannot intersect. -/
theorem not_openSegmentCross_of_opposite_sides (u v a b : ℝ × ℝ)
    (ha : 0 < orient u v a) (hb : orient u v b < 0) :
    ¬ OpenSegmentCross u a v b := by
  rintro ⟨t, s, ht, _, hs, _, hx, hy⟩
  have heq : t * orient u v a = s * orient u v b := by
    unfold orient
    linear_combination (v.1 - u.1) * hy - (v.2 - u.2) * hx
  have hpos : 0 < t * orient u v a := mul_pos ht ha
  have hneg : s * orient u v b < 0 := mul_neg_of_pos_of_neg hs hb
  linarith

/-- Symmetric version with reversed signs. -/
theorem not_openSegmentCross_of_opposite_sides' (u v a b : ℝ × ℝ)
    (ha : orient u v a < 0) (hb : 0 < orient u v b) :
    ¬ OpenSegmentCross u a v b := by
  rintro ⟨t, s, ht, _, hs, _, hx, hy⟩
  have heq : t * orient u v a = s * orient u v b := by
    unfold orient
    linear_combination (v.1 - u.1) * hy - (v.2 - u.2) * hx
  have hneg : t * orient u v a < 0 := mul_neg_of_pos_of_neg ht ha
  have hpos : 0 < s * orient u v b := mul_pos hs hb
  linarith

/-- Charging predicate: directed edge `(u, v)` is charged to `u` if all other neighbors of `u`
lie strictly to the left of the directed line `pos u → pos v` (vacuously true when `deg u = 1`). -/
def IsChargedTo {V : Type*} (G : SimpleGraph V) (pos : V → ℝ × ℝ) (u v : V) : Prop :=
  ∀ w, G.Adj u w → w ≠ v → 0 < orient (pos u) (pos v) (pos w)

/-- Every edge `{u, v}` of a straight-line thrackle is charged to at least one of its endpoints. -/
theorem exists_charged_endpoint {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {pos : V → ℝ × ℝ} (hT : IsLinearThrackle G pos) {u v : V} (huv : G.Adj u v) :
    IsChargedTo G pos u v ∨ IsChargedTo G pos v u := by
  by_cases hu : IsChargedTo G pos u v
  · exact Or.inl hu
  · right
    unfold IsChargedTo at hu
    push Not at hu
    rcases hu with ⟨a, hua, hav, ha_le⟩
    have ha_ne : orient (pos u) (pos v) (pos a) ≠ 0 := hT.2.1 u v a huv hua hav.symm
    have ha_lt : orient (pos u) (pos v) (pos a) < 0 := lt_of_le_of_ne ha_le ha_ne
    intro b hvb hbu
    have hb_ne : orient (pos v) (pos u) (pos b) ≠ 0 := hT.2.1 v u b huv.symm hvb hbu.symm
    by_contra hnotpos
    have hb_lt_vu : orient (pos v) (pos u) (pos b) < 0 := lt_of_le_of_ne (not_lt.1 hnotpos) hb_ne
    have hb_gt_uv : 0 < orient (pos u) (pos v) (pos b) := by
      rw [orient_swap_first_two] at hb_lt_vu; linarith
    have hab : a ≠ b := by
      intro h; subst h; linarith
    have hcross : OpenSegmentCross (pos u) (pos a) (pos v) (pos b) :=
      hT.2.2 u a v b hua hvb huv.ne hbu.symm hav hab
    exact not_openSegmentCross_of_opposite_sides' (pos u) (pos v) (pos a) (pos b) ha_lt hb_gt_uv hcross

/-- **Straight-Line Thrackle Theorem (`straightLine_thrackle_le_card`, Hopf–Pannwitz 1934 /
Erdős 1946 / Perles):** Every finite straight-line thrackle satisfies `|E(G)| ≤ |V(G)|`. -/
theorem straightLine_thrackle_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {pos : V → ℝ × ℝ}
    (hT : IsLinearThrackle G pos) :
    G.edgeFinset.card ≤ Fintype.card V := by
  have hcharge_exists : ∀ e : {e // e ∈ G.edgeFinset},
      ∃ u v : V, e.1 = s(u, v) ∧ G.Adj u v ∧ IsChargedTo G pos u v := by
    rintro ⟨e, he⟩
    rcases Sym2.mk_surjective e with ⟨⟨u, v⟩, rfl⟩
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
    rcases exists_charged_endpoint G hT huv with hu | hv
    · exact ⟨u, v, rfl, huv, hu⟩
    · exact ⟨v, u, Sym2.eq_swap, huv.symm, hv⟩
  choose charge other hcharge_eq hcharge_adj hcharge_prop using hcharge_exists
  have hinj : Function.Injective charge := by
    intro e₁ e₂ heq
    have h1 := hcharge_prop e₁
    have h2 := hcharge_prop e₂
    have hadj1 := hcharge_adj e₁
    have hadj2 := hcharge_adj e₂
    have hother_eq : other e₁ = other e₂ := by
      by_contra hne
      have hpos1 : 0 < orient (pos (charge e₁)) (pos (other e₁)) (pos (other e₂)) :=
        h1 (other e₂) (heq ▸ hadj2) (Ne.symm hne)
      have hpos2 : 0 < orient (pos (charge e₁)) (pos (other e₂)) (pos (other e₁)) := by
        rw [heq]; exact h2 (other e₁) (heq ▸ hadj1) hne
      rw [orient_antisymm] at hpos2
      linarith
    apply Subtype.ext
    rw [hcharge_eq e₁, hcharge_eq e₂, heq, hother_eq]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective charge hinj

end LinearThrackle

/-! ## Section 2: Combinatorial Excess-Degree & Minimal-Counterexample Reductions -/

section CombinatorialReductions

/-- For any finite simple graph `H` with `|E(H)| = |V| + 1` and minimum degree `≥ 2`,
the total degree excess `∑ v, (H.degree v - 2)` equals `2`. -/
theorem sum_deg_sub_two_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hedges : H.edgeFinset.card = Fintype.card V + 1)
    (hmin : ∀ v : V, 2 ≤ H.degree v) :
    ∑ v : V, (H.degree v - 2) = 2 := by
  have hhand : ∑ v : V, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, ((H.degree v - 2) + 2) = ∑ v : V, H.degree v := by
    apply Finset.sum_congr rfl
    intro v _
    exact Nat.sub_add_cancel (hmin v)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsplit
  omega

/-- **Branch-Vertex Structure (`excess_two_branch_structure`):** Any finite simple graph `H`
with `|E(H)| = |V| + 1` and `δ(H) ≥ 2` has EITHER a unique vertex of degree `4` and all other
vertices of degree `2` (figure-8 type), OR exactly two distinct vertices of degree `3` and all
other vertices of degree `2` (θ-graph / dumbbell type). -/
theorem excess_two_branch_structure {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hedges : H.edgeFinset.card = Fintype.card V + 1)
    (hmin : ∀ v : V, 2 ≤ H.degree v) :
    (∃ v : V, H.degree v = 4 ∧ ∀ w : V, w ≠ v → H.degree w = 2) ∨
    (∃ u v : V, u ≠ v ∧ H.degree u = 3 ∧ H.degree v = 3 ∧
      ∀ w : V, w ≠ u → w ≠ v → H.degree w = 2) := by
  have hsum : ∑ v : V, (H.degree v - 2) = 2 := sum_deg_sub_two_eq_two H hedges hmin
  have hex_pos : ∃ u : V, 0 < H.degree u - 2 := by
    by_contra h
    push Not at h
    have hzero : ∑ v : V, (H.degree v - 2) = 0 :=
      Finset.sum_eq_zero fun v _ => Nat.le_zero.1 (h v)
    omega
  obtain ⟨u, hu_pos⟩ := hex_pos
  have hu_le : H.degree u - 2 ≤ 2 := by
    have := Finset.single_le_sum (f := fun v : V => H.degree v - 2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)
    omega
  have hsum_erase : (H.degree u - 2) + ∑ v ∈ Finset.univ.erase u, (H.degree v - 2) = 2 := by
    rw [Finset.add_sum_erase Finset.univ (fun v : V => H.degree v - 2) (Finset.mem_univ u), hsum]
  by_cases hu4 : H.degree u - 2 = 2
  · left
    refine ⟨u, by have := hmin u; omega, fun w hwu => ?_⟩
    have hrest : ∑ v ∈ Finset.univ.erase u, (H.degree v - 2) = 0 := by omega
    have hw0 : H.degree w - 2 = 0 :=
      (Finset.sum_eq_zero_iff.1 hrest) w (Finset.mem_erase.2 ⟨hwu, Finset.mem_univ w⟩)
    have := hmin w
    omega
  · right
    have hu3 : H.degree u - 2 = 1 := by omega
    have hrest : ∑ v ∈ Finset.univ.erase u, (H.degree v - 2) = 1 := by omega
    have hex_v : ∃ v ∈ Finset.univ.erase u, 0 < H.degree v - 2 := by
      by_contra h
      push Not at h
      have hzero : ∑ v ∈ Finset.univ.erase u, (H.degree v - 2) = 0 :=
        Finset.sum_eq_zero fun v hv => Nat.le_zero.1 (h v hv)
      omega
    obtain ⟨v, hv_mem, hv_pos⟩ := hex_v
    have huv : u ≠ v := (Finset.mem_erase.1 hv_mem).1.symm
    have hsum_erase2 : (H.degree v - 2) +
        ∑ w ∈ (Finset.univ.erase u).erase v, (H.degree w - 2) = 1 := by
      rw [Finset.add_sum_erase (Finset.univ.erase u) (fun w : V => H.degree w - 2) hv_mem, hrest]
    have hv3 : H.degree v - 2 = 1 := by omega
    have hrest2 : ∑ w ∈ (Finset.univ.erase u).erase v, (H.degree w - 2) = 0 := by omega
    refine ⟨u, v, huv, by have := hmin u; omega, by have := hmin v; omega, fun w hwu hwv => ?_⟩
    have hw_mem : w ∈ (Finset.univ.erase u).erase v :=
      Finset.mem_erase.2 ⟨hwv, Finset.mem_erase.2 ⟨hwu, Finset.mem_univ w⟩⟩
    have hw0 : H.degree w - 2 = 0 := (Finset.sum_eq_zero_iff.1 hrest2) w hw_mem
    have := hmin w
    omega

/-- Any graph with `|E(G)| > |V|` has a spanning subgraph `H ≤ G` with `|E(H)| = |V| + 1`. -/
theorem edge_delete_to_excess_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hexcess : Fintype.card V < G.edgeFinset.card) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.edgeFinset.card = Fintype.card V + 1 := by
  obtain ⟨E, hEG, hEcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hexcess)
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hH_le : H ≤ G := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact SimpleGraph.mem_edgeFinset.1 (hEG huv.1)
  letI hdec : DecidableRel H.Adj := fun u v => by
    change Decidable (s(u, v) ∈ (E : Set (Sym2 V)) ∧ u ≠ v)
    infer_instance
  refine ⟨H, hdec, hH_le, ?_⟩
  rw [show Fintype.card V + 1 = E.card from hEcard.symm]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, H, SimpleGraph.fromEdgeSet_adj,
      Finset.mem_coe]
    constructor
    · exact And.left
    · intro he
      exact ⟨he, (SimpleGraph.mem_edgeFinset.1 (hEG he)).ne⟩

/-- Deleting a vertex `v` of degree `≤ 1` from a graph with `|E(G)| > |V|` preserves the
strict excess `|E| > |V|` in the induced subgraph on `V \ {v}`. -/
theorem delete_deg_le_one_preserves_excess {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hexcess : Fintype.card V < G.edgeFinset.card)
    (v : V) (hdeg : G.degree v ≤ 1) :
    Fintype.card {w : V // w ≠ v} <
      (G.induce {w : V | w ≠ v}).edgeFinset.card := by
  let S : Set V := {w : V | w ≠ v}
  let G' : SimpleGraph {w : V // w ≠ v} := G.induce S
  let emb : Sym2 {w : V // w ≠ v} → Sym2 V := Sym2.map Subtype.val
  have hemb_inj : Function.Injective emb := Sym2.map.injective Subtype.val_injective
  have himg : G'.edgeFinset.image emb = G.edgeFinset.filter (v ∉ ·) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_or]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ x y =>
          change s(x.1, y.1) = s(a, b) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he', x.2.symm, y.2.symm⟩
          · exact ⟨he'.symm, y.2.symm, x.2.symm⟩
      · rintro ⟨hab, hva, hvb⟩
        exact ⟨s(⟨a, Ne.symm hva⟩, ⟨b, Ne.symm hvb⟩), hab, rfl⟩
  have hcard_eq : G'.edgeFinset.card = (G.edgeFinset.filter (v ∉ ·)).card := by
    rw [← himg, Finset.card_image_of_injective _ hemb_inj]
  have hpart : (G.edgeFinset.filter (v ∈ ·)).card + (G.edgeFinset.filter (v ∉ ·)).card =
      G.edgeFinset.card := by
    have hdisj : Disjoint (G.edgeFinset.filter (v ∈ ·)) (G.edgeFinset.filter (v ∉ ·)) :=
      Finset.disjoint_left.2 fun e h1 h2 => (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hinc : (G.edgeFinset.filter (v ∈ ·)).card = G.degree v := by
    have hset : G.edgeFinset.filter (v ∈ ·) = G.incidenceFinset v := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset]
      rfl
    rw [hset, SimpleGraph.card_incidenceFinset_eq_degree]
  have hVcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := by
    have h1 : Fintype.card {w : V // w ≠ v} = (Finset.univ.erase v).card := by
      rw [Fintype.card_subtype]
      congr 1; ext w; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    omega
  change Fintype.card {w : V // w ≠ v} < G'.edgeFinset.card
  omega

/-- **Minimal-Counterexample Reduction (`exists_minimal_excess_one_subgraph`):**
Every finite simple graph `G` with `|E(G)| > |V|` contains a subset `S : Finset V` and a
subgraph `H ≤ G.induce (S : Set V)` such that `∀ v, 2 ≤ H.degree v` and
`H.edgeFinset.card = S.card + 1` (hence `H` has exact branch structure from
`excess_two_branch_structure`). -/
theorem exists_minimal_excess_one_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hexcess : Fintype.card V < G.edgeFinset.card) :
    ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj),
      H ≤ G.induce (S : Set V) ∧
      (∀ v : S, 2 ≤ H.degree v) ∧
      H.edgeFinset.card = S.card + 1 := by
  -- Strong induction on `m = S.card + K.edgeFinset.card`!
  suffices h : ∀ (m : ℕ) (S : Finset V) (K : SimpleGraph S) [DecidableRel K.Adj],
      S.card + K.edgeFinset.card = m →
      K ≤ G.induce (S : Set V) → S.card < K.edgeFinset.card →
      ∃ (S' : Finset V) (H : SimpleGraph S') (_ : DecidableRel H.Adj),
        H ≤ G.induce (S' : Set V) ∧
        (∀ v : S', 2 ≤ H.degree v) ∧
        H.edgeFinset.card = S'.card + 1 by
    let K₀ : SimpleGraph (Finset.univ : Finset V) := G.induce ((Finset.univ : Finset V) : Set V)
    have hK₀_card : (Finset.univ : Finset V).card < K₀.edgeFinset.card := by
      have heq : K₀.edgeFinset.card = G.edgeFinset.card := by
        let emb : Sym2 (Finset.univ : Finset V) → Sym2 V := Sym2.map Subtype.val
        have hinj : Function.Injective emb := Sym2.map.injective Subtype.val_injective
        have himg : K₀.edgeFinset.image emb = G.edgeFinset := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            constructor
            · rintro ⟨e', he', heq⟩
              induction e' using Sym2.ind with
              | _ x y =>
                change s(x.1, y.1) = s(a, b) at heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
            · intro hab
              exact ⟨s(⟨a, Finset.mem_univ a⟩, ⟨b, Finset.mem_univ b⟩), hab, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hinj]
      simpa only [Finset.card_univ, heq] using hexcess
    exact h _ Finset.univ K₀ rfl (le_refl _) hK₀_card
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S K _ hm hK_le hK_exc
    by_cases hdeg : ∃ v : S, K.degree v ≤ 1
    · rcases hdeg with ⟨v, hv_deg⟩
      let S' : Finset V := S.erase v.1
      have hS'_lt : S'.card < S.card := Finset.card_erase_lt_of_mem v.2
      have hK_exc' : Fintype.card S < K.edgeFinset.card := by simpa [Fintype.card_coe] using hK_exc
      have hdel := delete_deg_le_one_preserves_excess K hK_exc' v hv_deg
      let eEquiv : S' ≃ {w : S // w ≠ v} :=
        { toFun := fun x => ⟨⟨x.1, (Finset.mem_erase.1 x.2).2⟩, fun h => (Finset.mem_erase.1 x.2).1 (congrArg Subtype.val h)⟩
          invFun := fun y => ⟨y.1.1, Finset.mem_erase.2 ⟨fun h => y.2 (Subtype.ext h), y.1.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let K' : SimpleGraph S' := SimpleGraph.comap eEquiv (K.induce {w : S | w ≠ v})
      have hdec' : DecidableRel K'.Adj := fun a b => by
        change Decidable (K.Adj (eEquiv a).1 (eEquiv b).1)
        infer_instance
      have hK'_le : K' ≤ G.induce (S' : Set V) := fun a b hab => hK_le hab
      have hK'_edges : K'.edgeFinset.card = (K.induce {w : S | w ≠ v}).edgeFinset.card := by
        let emap : Sym2 S' → Sym2 {w : S // w ≠ v} := Sym2.map eEquiv
        have hinj : Function.Injective emap := Sym2.map.injective eEquiv.injective
        have himg : K'.edgeFinset.image emap = (K.induce {w : S | w ≠ v}).edgeFinset := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            constructor
            · rintro ⟨e', he', heq⟩
              induction e' using Sym2.ind with
              | _ x y =>
                change s(eEquiv x, eEquiv y) = s(a, b) at heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
            · intro hab
              refine ⟨s(eEquiv.symm a, eEquiv.symm b), ?_, by change s(eEquiv (eEquiv.symm a), eEquiv (eEquiv.symm b)) = _; simp⟩
              change K.Adj (eEquiv (eEquiv.symm a)).1 (eEquiv (eEquiv.symm b)).1
              simpa using hab
        rw [← himg, Finset.card_image_of_injective _ hinj]
      have hK'_le_K : K'.edgeFinset.card ≤ K.edgeFinset.card := by
        rw [hK'_edges]
        let emb : Sym2 {w : S // w ≠ v} → Sym2 S := Sym2.map Subtype.val
        have hinj : Function.Injective emb := Sym2.map.injective Subtype.val_injective
        have hsub : (K.induce {w : S | w ≠ v}).edgeFinset.image emb ⊆ K.edgeFinset := by
          intro e he
          rw [Finset.mem_image] at he
          rcases he with ⟨e', he', rfl⟩
          induction e' using Sym2.ind with
          | _ x y =>
            have hxy : K.Adj x.1 y.1 := SimpleGraph.mem_edgeFinset.1 he'
            change s(x.1, y.1) ∈ K.edgeFinset
            exact SimpleGraph.mem_edgeFinset.2 hxy
        calc (K.induce {w : S | w ≠ v}).edgeFinset.card
            = ((K.induce {w : S | w ≠ v}).edgeFinset.image emb).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ K.edgeFinset.card := Finset.card_le_card hsub
      have hS'_exc : S'.card < K'.edgeFinset.card := by
        rw [hK'_edges]
        have hc : S'.card = Fintype.card {w : S // w ≠ v} := by
          rw [← Fintype.card_coe S', Fintype.card_congr eEquiv]
        omega
      exact ih (S'.card + K'.edgeFinset.card) (by omega) S' K' rfl hK'_le hS'_exc
    · push Not at hdeg
      by_cases heq : K.edgeFinset.card = S.card + 1
      · exact ⟨S, K, inferInstance, hK_le, fun v => by have := hdeg v; omega, heq⟩
      · -- `S.card + 1 < K.edgeFinset.card`: delete one edge from `K` and recurse!
        have hK_exc' : Fintype.card S < K.edgeFinset.card := by simpa [Fintype.card_coe] using hK_exc
        obtain ⟨K', hdec', hK'_le_K, hK'_card⟩ := edge_delete_to_excess_one K hK_exc'
        have hK'_card' : K'.edgeFinset.card = S.card + 1 := by simpa [Fintype.card_coe] using hK'_card
        exact ih (S.card + K'.edgeFinset.card) (by omega) S K' rfl (hK'_le_K.trans hK_le) (by omega)

end CombinatorialReductions

/-! ## Section 3: Sharpness Witnesses (`K_3` and the 5-Cycle Pentagram `C_5`) -/

section SharpnessWitnesses

/-- Explicit coordinates for `K_3`: `(0, 0), (1, 0), (0, 1)`. -/
def trianglePos : Fin 3 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)

/-- `K_3` is a straight-line thrackle achieving equality `|E(K_3)| = |V(K_3)| = 3`. -/
theorem triangle_is_linearThrackle :
    IsLinearThrackle (⊤ : SimpleGraph (Fin 3)) trianglePos ∧
    (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = Fintype.card (Fin 3) := by
  refine ⟨⟨?_, ?_, ?_⟩, by decide⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [trianglePos] at hij ⊢
  · intro u v w huv huw hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp [trianglePos, orient] at huv huw hvw ⊢
  · intro u v a b huv hab hua hub hva hvb
    fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;>
      simp at huv hab hua hub hva hvb

/-- The 5-cycle `C_5` on `Fin 5`. -/
def c5Adj (u v : Fin 5) : Prop :=
  (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val

instance : DecidableRel c5Adj := fun u v => by unfold c5Adj; infer_instance

def c5Graph : SimpleGraph (Fin 5) where
  Adj := c5Adj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel c5Graph.Adj := fun u v => by
  change Decidable (c5Adj u v); infer_instance

/-- Explicit integer coordinates for the pentagram straight-line thrackle of `C_5`:
`0=(0,2), 1=(1,-1), 2=(-2,1), 3=(2,1), 4=(-1,-1)`. -/
def pentagramPos : Fin 5 → ℝ × ℝ
  | 0 => (0, 2)
  | 1 => (1, -1)
  | 2 => (-2, 1)
  | 3 => (2, 1)
  | 4 => (-1, -1)

private theorem openSegmentCross_swap_left {p₁ p₂ q₁ q₂ : ℝ × ℝ}
    (h : OpenSegmentCross p₁ p₂ q₁ q₂) : OpenSegmentCross p₂ p₁ q₁ q₂ := by
  rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
  exact ⟨1 - t, s, by linarith, by linarith, hs0, hs1, by linarith, by linarith⟩

private theorem openSegmentCross_swap_right {p₁ p₂ q₁ q₂ : ℝ × ℝ}
    (h : OpenSegmentCross p₁ p₂ q₁ q₂) : OpenSegmentCross p₁ p₂ q₂ q₁ := by
  rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
  exact ⟨t, 1 - s, ht0, ht1, by linarith, by linarith, by linarith, by linarith⟩

private theorem openSegmentCross_symm {p₁ p₂ q₁ q₂ : ℝ × ℝ}
    (h : OpenSegmentCross p₁ p₂ q₁ q₂) : OpenSegmentCross q₁ q₂ p₁ p₂ := by
  rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
  exact ⟨s, t, hs0, hs1, ht0, ht1, hx.symm, hy.symm⟩

private theorem pentagram_cross_01_23 :
    OpenSegmentCross (pentagramPos 0) (pentagramPos 1) (pentagramPos 2) (pentagramPos 3) :=
  ⟨1/3, 7/12, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [pentagramPos]; norm_num, by simp [pentagramPos]; norm_num⟩

private theorem pentagram_cross_01_34 :
    OpenSegmentCross (pentagramPos 0) (pentagramPos 1) (pentagramPos 3) (pentagramPos 4) :=
  ⟨7/11, 5/11, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [pentagramPos]; norm_num, by simp [pentagramPos]; norm_num⟩

private theorem pentagram_cross_12_34 :
    OpenSegmentCross (pentagramPos 1) (pentagramPos 2) (pentagramPos 3) (pentagramPos 4) :=
  ⟨1/3, 2/3, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [pentagramPos]; norm_num, by simp [pentagramPos]; norm_num⟩

private theorem pentagram_cross_12_40 :
    OpenSegmentCross (pentagramPos 1) (pentagramPos 2) (pentagramPos 4) (pentagramPos 0) :=
  ⟨6/11, 4/11, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [pentagramPos]; norm_num, by simp [pentagramPos]; norm_num⟩

private theorem pentagram_cross_23_40 :
    OpenSegmentCross (pentagramPos 2) (pentagramPos 3) (pentagramPos 4) (pentagramPos 0) :=
  ⟨5/12, 2/3, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [pentagramPos]; norm_num, by simp [pentagramPos]; norm_num⟩

/-- **Nontrivial Sharpness Witness (`pentagram_is_linearThrackle`):**
The 5-cycle pentagram `C_5` is a straight-line thrackle with nontrivial pairwise interior edge
crossings, achieving equality `|E(C_5)| = |V(C_5)| = 5`. -/
theorem pentagram_is_linearThrackle :
    IsLinearThrackle c5Graph pentagramPos ∧
    c5Graph.edgeFinset.card = Fintype.card (Fin 5) := by
  refine ⟨⟨?_, ?_, ?_⟩, by decide⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [pentagramPos] at hij ⊢ <;> norm_num at hij
  · intro u v w huv huw hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp [c5Graph, c5Adj, pentagramPos, orient] at huv huw hvw ⊢ <;>
      norm_num
  · intro u v a b huv hab hua hub hva hvb
    -- Reduce to canonical direction `u < v` and `a < b` (or handle the 5 undirected pairs cleanly).
    have hdir : ∀ x y p q : Fin 5, c5Graph.Adj x y → c5Graph.Adj p q →
        x < y → p < q → x < p → x ≠ p → x ≠ q → y ≠ p → y ≠ q →
        OpenSegmentCross (pentagramPos x) (pentagramPos y) (pentagramPos p) (pentagramPos q) := by
      intro x y p q hxy hpq hlt1 hlt2 hlt3 hxp hxq hyp hyq
      fin_cases x <;> fin_cases y <;> fin_cases p <;> fin_cases q <;>
        first
        | (exfalso; revert hxy hpq hlt1 hlt2 hlt3 hxp hxq hyp hyq; decide)
        | exact pentagram_cross_01_23
        | exact pentagram_cross_01_34
        | exact pentagram_cross_12_34
        | exact openSegmentCross_swap_left (openSegmentCross_symm pentagram_cross_12_40)
        | exact openSegmentCross_swap_left (openSegmentCross_symm pentagram_cross_23_40)
    -- Normalize `(u, v)` and `(a, b)` so `u < v`, `a < b`, and `min u v < min a b`.
    have hnorm : ∀ x y p q : Fin 5, c5Graph.Adj x y → c5Graph.Adj p q →
        x < y → p < q → x ≠ p → x ≠ q → y ≠ p → y ≠ q →
        OpenSegmentCross (pentagramPos x) (pentagramPos y) (pentagramPos p) (pentagramPos q) := by
      intro x y p q hxy hpq hlt1 hlt2 hxp hxq hyp hyq
      rcases lt_or_gt_of_ne hxp with hlt | hgt
      · exact hdir x y p q hxy hpq hlt1 hlt2 hlt hxp hxq hyp hyq
      · exact openSegmentCross_symm (hdir p q x y hpq hxy hlt2 hlt1 hgt hxp.symm hyp.symm hxq.symm hyq.symm)
    rcases lt_or_gt_of_ne huv.ne with huv_lt | huv_gt
    · rcases lt_or_gt_of_ne hab.ne with hab_lt | hab_gt
      · exact hnorm u v a b huv hab huv_lt hab_lt hua hub hva hvb
      · exact openSegmentCross_swap_right (hnorm u v b a huv hab.symm huv_lt hab_gt hub hua hvb hva)
    · rcases lt_or_gt_of_ne hab.ne with hab_lt | hab_gt
      · exact openSegmentCross_swap_left (hnorm v u a b huv.symm hab huv_gt hab_lt hva hvb hua hub)
      · exact openSegmentCross_swap_left (openSegmentCross_swap_right
          (hnorm v u b a huv.symm hab.symm huv_gt hab_gt hvb hva hub hua))

end SharpnessWitnesses

end MATH10221
