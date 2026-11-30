import Mathlib

namespace MATH10238

/-! # Cycle Double Cover Conjecture (`MATH-10238`): Formal Reductions & Certified Snark Witness

We formalize the Cycle Double Cover Conjecture (Szekeres 1973; Seymour 1979) for finite simple
graphs in Lean 4.36.0 + Mathlib v4.36.0 and prove:
1. **Even-Subgraph Decomposition (`evenEdgeSet_decomposes_into_cycles`) & Equivalence
   (`hasEDC_iff_hasCDC`):** Every finite even-degree subgraph decomposes into edge-disjoint
   simple cycles; hence a finite simple graph admits a cycle double cover iff it admits an
   even-subgraph double cover.
2. **Necessity of Bridgelessness (`hasCDC_implies_bridgeless`):** Every graph admitting a
   cycle double cover (or even-subgraph double cover) is bridgeless (`∀ e, ¬ G.IsBridge e`).
3. **Tutte 4-Flow / `ℤ₂ × ℤ₂`-Flow Sufficiency (`nowhereZeroZ2xZ2Flow_has_cdc`):** Every finite
   simple graph admitting a nowhere-zero `ZMod 2 × ZMod 2`-flow admits a 3-even-subgraph double
   cover, hence a cycle double cover.
4. **3-Edge-Colorable Cubic Graphs (`threeEdgeColorable_cubic_has_cdc`):** Every 3-edge-colorable
   cubic graph admits a nowhere-zero `ZMod 2 × ZMod 2`-flow, hence a cycle double cover.
5. **Certified Snark Witness (`petersen_has_cdc`):** The Petersen graph `P₁₀` (smallest snark)
   is cubic and admits an explicit 6-pentagon cycle double cover (the 6 faces of the
   hemi-dodecahedron).
-/

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree of vertex `v` in an edge set `E : Finset (Sym2 V)`. -/
def edgeDeg (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (E.filter (v ∈ ·)).card

/-- An edge set `E` is an even subgraph of `G` if `E ⊆ G.edgeFinset` and every vertex has even degree in `E`. -/
def IsEvenEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V)) : Prop :=
  E ⊆ G.edgeFinset ∧ ∀ v : V, Even (edgeDeg E v)

/-- Edges of a cyclic list of vertices `vs`. -/
def cycleEdgesList (vs : List V) : List (Sym2 V) :=
  (List.finRange vs.length).map fun i =>
    s(vs[i.val], vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

def cycleEdges (vs : List V) : Finset (Sym2 V) :=
  (cycleEdgesList vs).toFinset

/-- A simple cycle in `G`: edge set of a duplicate-free cyclic vertex list `vs` of length `≥ 3`
with every consecutive cyclic pair adjacent in `G`. -/
def IsSimpleCycle (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) : Prop :=
  ∃ vs : List V, 3 ≤ vs.length ∧ vs.Nodup ∧
    (∀ i : Fin vs.length,
      G.Adj (vs[i.val]) (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) ∧
    C = cycleEdges vs

/-- A cycle double cover of `G`: a list of simple cycles covering every edge of `G` exactly twice. -/
def IsCycleDoubleCover (G : SimpleGraph V) [DecidableRel G.Adj] (F : List (Finset (Sym2 V))) : Prop :=
  (∀ C ∈ F, IsSimpleCycle G C) ∧
  (∀ e ∈ G.edgeFinset, (F.filter (fun C => decide (e ∈ C))).length = 2)

/-- An even-subgraph double cover of `G`: a list of even subgraphs covering every edge of `G` exactly twice. -/
def IsEvenDoubleCover (G : SimpleGraph V) [DecidableRel G.Adj] (F : List (Finset (Sym2 V))) : Prop :=
  (∀ E ∈ F, IsEvenEdgeSet G E) ∧
  (∀ e ∈ G.edgeFinset, (F.filter (fun E => decide (e ∈ E))).length = 2)

def HasCDC (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ F, IsCycleDoubleCover G F

def HasEDC (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ F, IsEvenDoubleCover G F

/-- A nowhere-zero `ZMod 2 × ZMod 2`-flow on `G`. -/
def IsNowhereZeroZ2xZ2Flow (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → ZMod 2 × ZMod 2) : Prop :=
  (∀ e ∈ G.edgeFinset, f e ≠ (0, 0)) ∧
  (∀ v : V, ∑ e ∈ G.edgeFinset.filter (v ∈ ·), f e = (0, 0))

/-- A proper 3-edge-coloring of `G`: adjacent edges receive distinct colors in `Fin 3`. -/
def IsProper3EdgeColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → Fin 3) : Prop :=
  ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, e₁ ≠ e₂ → (∃ v, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂

end Definitions

/-! ## Section 1: Simple Cycles Are Even Subgraphs & Have Non-Bridge Edges -/

section CycleProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_cycleEdges_iff {vs : List V} {e : Sym2 V} :
    e ∈ cycleEdges vs ↔
      ∃ i : Fin vs.length,
        e = s(vs[i.val], vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) := by
  simp only [cycleEdges, cycleEdgesList, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩

/-- Every simple cycle is nonempty. -/
theorem isSimpleCycle_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)}
    (hC : IsSimpleCycle G C) : C.Nonempty := by
  rcases hC with ⟨vs, hlen, _, _, rfl⟩
  have hpos : 0 < vs.length := by omega
  refine ⟨s(vs[0], vs[(0 + 1) % vs.length]'(Nat.mod_lt _ hpos)), ?_⟩
  rw [mem_cycleEdges_iff]
  exact ⟨⟨0, hpos⟩, rfl⟩

/-- Every simple cycle of length `≥ 3` is an even subgraph of `G`. -/
theorem isSimpleCycle_isEven {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)}
    (hC : IsSimpleCycle G C) : IsEvenEdgeSet G C := by
  rcases hC with ⟨vs, hlen, hnodup, hadj, rfl⟩
  have hpos : 0 < vs.length := by omega
  constructor
  · intro e he
    rw [mem_cycleEdges_iff] at he
    rcases he with ⟨i, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact hadj i
  · intro v
    have hnodup_inj : ∀ a b (ha : a < vs.length) (hb : b < vs.length), vs[a] = vs[b] → a = b :=
      fun a b ha hb h => congrArg Fin.val
        ((List.nodup_iff_injective_getElem.1 hnodup) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
    by_cases hv : v ∈ vs
    · obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.1 hv
      let prevIdx : Fin vs.length := ⟨(k + vs.length - 1) % vs.length, Nat.mod_lt _ hpos⟩
      let currIdx : Fin vs.length := ⟨k, hk_lt⟩
      let eCurr : Sym2 V := s(vs[currIdx.val], vs[(currIdx.val + 1) % vs.length]'(Nat.mod_lt _ hpos))
      let ePrev : Sym2 V := s(vs[prevIdx.val], vs[(prevIdx.val + 1) % vs.length]'(Nat.mod_lt _ hpos))
      have hprev_succ : (prevIdx.val + 1) % vs.length = k := by
        dsimp [prevIdx]
        rw [Nat.mod_add_mod]
        have : k + vs.length - 1 + 1 = k + vs.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
      have hprev_ne_succ : prevIdx.val ≠ (currIdx.val + 1) % vs.length := by
        dsimp [prevIdx, currIdx]
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : (0 + vs.length - 1) % vs.length = vs.length - 1 := by
            simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have h2 : (0 + 1) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2]; omega
        · have h1 : (k + vs.length - 1) % vs.length = k - 1 := by
            have : k + vs.length - 1 = (k - 1) + vs.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          by_cases hlast : k + 1 = vs.length
          · rw [hlast, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hne_edges : eCurr ≠ ePrev := by
        intro heq
        dsimp [eCurr, ePrev] at heq
        simp only [hprev_succ] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have h1' := hnodup_inj _ _ _ _ h1
          have hkv : currIdx.val ≠ prevIdx.val := by
            dsimp [currIdx, prevIdx]
            by_cases hk0 : k = 0
            · subst hk0
              have h0 : (0 + vs.length - 1) % vs.length = vs.length - 1 := by
                simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
              rw [h0]; omega
            · have : k + vs.length - 1 = (k - 1) + vs.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          exact hkv h1'
        · have h2' := hnodup_inj _ _ _ _ h2
          exact hprev_ne_succ h2'.symm
      have hfilt : (cycleEdges vs).filter (vs[k] ∈ ·) = {eCurr, ePrev} := by
        ext e
        simp only [Finset.mem_filter, mem_cycleEdges_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, rfl⟩, hmem⟩
          rw [Sym2.mem_iff] at hmem
          rcases hmem with h1 | h2
          · left
            have hi : i.val = k := hnodup_inj _ _ _ _ h1.symm
            have : i = currIdx := Fin.ext hi
            subst this; rfl
          · right
            have hi : (i.val + 1) % vs.length = k := hnodup_inj _ _ _ _ h2.symm
            have hival : i.val = prevIdx.val := by
              dsimp [prevIdx]
              by_cases hk0 : k = 0
              · subst hk0
                have h1 : (0 + vs.length - 1) % vs.length = vs.length - 1 := by
                  simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                rw [h1]
                by_contra hne
                have : (i.val + 1) % vs.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                omega
              · have h1 : (k + vs.length - 1) % vs.length = k - 1 := by
                  have : k + vs.length - 1 = (k - 1) + vs.length := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1]
                by_cases hlast : i.val + 1 = vs.length
                · rw [hlast, Nat.mod_self] at hi; exact False.elim (hk0 hi.symm)
                · rw [Nat.mod_eq_of_lt (by omega)] at hi; omega
            have : i = prevIdx := Fin.ext hival
            subst this; rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨currIdx, rfl⟩, by simp [eCurr, currIdx]⟩
          · exact ⟨⟨prevIdx, rfl⟩, by simp [ePrev, hprev_succ]⟩
      refine ⟨1, ?_⟩
      unfold edgeDeg
      rw [hfilt, Finset.card_pair hne_edges]
    · refine ⟨0, ?_⟩
      unfold edgeDeg
      have hempty : (cycleEdges vs).filter (v ∈ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hmem
        rw [mem_cycleEdges_iff] at he
        rcases he with ⟨i, rfl⟩
        rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · exact hv (List.getElem_mem _)
        · exact hv (List.getElem_mem _)
      rw [hempty, Finset.card_empty]

/-- No edge of a simple cycle is a bridge of `G`. -/
theorem isSimpleCycle_not_bridge {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)}
    (hC : IsSimpleCycle G C) {e : Sym2 V} (he : e ∈ C) : ¬ G.IsBridge e := by
  rcases hC with ⟨vs, hlen, hnodup, hadj, rfl⟩
  have hnodup_inj : ∀ a b (ha : a < vs.length) (hb : b < vs.length), vs[a] = vs[b] → a = b :=
    fun a b ha hb h => congrArg Fin.val
      ((List.nodup_iff_injective_getElem.1 hnodup) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hpos : 0 < vs.length := by omega
  rw [mem_cycleEdges_iff] at he
  rcases he with ⟨i, rfl⟩
  rw [SimpleGraph.isBridge_iff]
  intro hnotreach
  apply hnotreach
  let e0 : Sym2 V := s(vs[i.val], vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hpos))
  have hstep : ∀ k : ℕ, k ≤ vs.length - 1 →
      (G.deleteEdges {e0}).Reachable
        (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hpos))
        (vs[(i.val + 1 + k) % vs.length]'(Nat.mod_lt _ hpos)) := by
    intro k hk
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have hprev := ih (by omega)
      refine hprev.trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.deleteEdges_adj]
      let j : Fin vs.length := ⟨(i.val + 1 + k) % vs.length, Nat.mod_lt _ hpos⟩
      have hj_next : (j.val + 1) % vs.length = (i.val + 1 + (k + 1)) % vs.length := by
        dsimp [j]; rw [Nat.mod_add_mod]; congr 1
      refine ⟨?_, ?_⟩
      · have h1 := hadj j
        simpa only [j, hj_next] using h1
      · intro hmem
        simp only [Set.mem_singleton_iff] at hmem
        have hne_ji : j.val ≠ i.val := by
          dsimp [j]
          intro heq
          have h1 : (i.val + (1 + k)) % vs.length = (i.val + 0) % vs.length := by
            rw [← Nat.add_assoc, heq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
          have h2 : (1 + k) % vs.length = 0 := by
            simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' i.val h1
          rw [Nat.mod_eq_of_lt (by omega)] at h2
          omega
        simp only [e0] at hmem
        rw [Sym2.eq_iff] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hne_ji (hnodup_inj _ _ _ _ h1)
        · have h3 := hnodup_inj _ _ _ _ h1
          have h4 := hnodup_inj _ _ _ _ h2
          have hk0 : k = 0 := by
            have h3' : (i.val + 1 + k) % vs.length = (i.val + 1 + 0) % vs.length := by
              rw [Nat.add_zero]; exact h3
            have : k % vs.length = 0 := by
              simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' (i.val + 1) h3'
            rwa [Nat.mod_eq_of_lt (by omega)] at this
          subst hk0
          have h2eq : (i.val + 2) % vs.length = (i.val + 0) % vs.length := by
            simp only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
            simpa only [Nat.add_assoc] using h4
          have : 2 % vs.length = 0 := by
            simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' i.val h2eq
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
  have hreach := hstep (vs.length - 1) (le_refl _)
  have hend : (i.val + 1 + (vs.length - 1)) % vs.length = i.val := by
    have : i.val + 1 + (vs.length - 1) = i.val + vs.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hreach' : (G.deleteEdges {e0}).Reachable (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hpos)) (vs[i.val]) := by
    simpa only [hend] using hreach
  exact hreach'.symm

/-! ## Section 2: Even-Subgraph Decomposition into Edge-Disjoint Simple Cycles -/

/-- In any nonempty even edge set `E ⊆ G.edgeFinset`, there exists a simple cycle `C ⊆ E`. -/
theorem exists_simpleCycle_of_nonempty_even {G : SimpleGraph V} [DecidableRel G.Adj]
    {E : Finset (Sym2 V)} (hE : IsEvenEdgeSet G E) (hne : E.Nonempty) :
    ∃ C : Finset (Sym2 V), IsSimpleCycle G C ∧ C ⊆ E := by
  have hE_adj : ∀ u v, s(u, v) ∈ E → G.Adj u v := fun u v h => (SimpleGraph.mem_edgeFinset).1 (hE.1 h)
  have hdeg_ge2 : ∀ u, (∃ w, s(u, w) ∈ E) → 2 ≤ edgeDeg E u := by
    intro u ⟨w, hw⟩
    obtain ⟨k, hk⟩ := hE.2 u
    have hpos : 0 < edgeDeg E u := Finset.card_pos.2 ⟨s(u, w), Finset.mem_filter.2 ⟨hw, by simp⟩⟩
    omega
  let ValidPath (p : List V) : Prop :=
    2 ≤ p.length ∧ p.Nodup ∧
    ∀ i (hi : i + 1 < p.length), s(p[i], p[i + 1]) ∈ E
  have hlen_le : ∀ p, ValidPath p → p.length ≤ Fintype.card V := fun p ⟨_, hnd, _⟩ =>
    List.Nodup.length_le_card hnd
  obtain ⟨e₀, he₀⟩ := hne
  rcases Sym2.mk_surjective e₀ with ⟨⟨u₀, v₀⟩, rfl⟩
  have huv_ne : u₀ ≠ v₀ := (hE_adj u₀ v₀ he₀).ne
  have hp0 : ValidPath [u₀, v₀] := by
    refine ⟨le_refl _, by simp [huv_ne], fun i hi => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact he₀
  -- Extend a valid path until no new neighbor outside `p` is incident to the last vertex.
  have hextend : ∀ (d : ℕ) (p : List V), ValidPath p → Fintype.card V - p.length ≤ d →
      ∃ p' : List V, ValidPath p' ∧
        ∀ (hpos : 0 < p'.length) (w : V), s(p'[p'.length - 1], w) ∈ E → w ∈ p' := by
    intro d
    induction d with
    | zero =>
      intro p hp hd
      refine ⟨p, hp, fun _ w hw => ?_⟩
      by_contra hnotin
      have hnd' : (p ++ [w]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hp.2.1, List.nodup_singleton w, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact fun h => hnotin (h ▸ hx)⟩
      have hle' : (p ++ [w]).length ≤ Fintype.card V := List.Nodup.length_le_card hnd'
      simp only [List.length_append, List.length_singleton] at hle'
      omega
    | succ d ih =>
      intro p hp hd
      by_cases hex : ∃ w : V, s(p[p.length - 1]'(by have := hp.1; omega), w) ∈ E ∧ w ∉ p
      · rcases hex with ⟨w, hw, hnotin⟩
        have hp' : ValidPath (p ++ [w]) := by
          refine ⟨by simp only [List.length_append, List.length_singleton]; have := hp.1; omega, ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hp.2.1, List.nodup_singleton w, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun h => hnotin (h ▸ hx)⟩
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hlt : i + 1 < p.length
            · have h1 : (p ++ [w])[i] = p[i] := List.getElem_append_left (by omega)
              have h2 : (p ++ [w])[i + 1] = p[i + 1] := List.getElem_append_left hlt
              rw [h1, h2]
              exact hp.2.2 i hlt
            · have hi_eq : i = p.length - 1 := by omega
              have h1 : (p ++ [w])[i] = p[p.length - 1]'(by have := hp.1; omega) := by
                rw [List.getElem_append_left (by omega)]; congr 1
              have h2 : (p ++ [w])[i + 1] = w := by
                have heq : i + 1 = p.length := by omega
                rw [List.getElem_append_right (by omega)]
                simp [heq]
              rw [h1, h2]
              exact hw
        have hle' : Fintype.card V - (p ++ [w]).length ≤ d := by
          simp only [List.length_append, List.length_singleton]
          have := hlen_le p hp
          omega
        exact ih (p ++ [w]) hp' hle'
      · refine ⟨p, hp, fun _ w hw => ?_⟩
        by_contra hnotin
        exact hex ⟨w, hw, hnotin⟩
  obtain ⟨p, hp, hmax⟩ := hextend (Fintype.card V - [u₀, v₀].length) [u₀, v₀] hp0 (le_refl _)
  have hplen : 2 ≤ p.length := hp.1
  let u : V := p[p.length - 1]'(by omega)
  let prev : V := p[p.length - 2]'(by omega)
  have hprev_edge : s(prev, u) ∈ E := by
    have := hp.2.2 (p.length - 2) (by omega)
    have hidx : p.length - 2 + 1 = p.length - 1 := by omega
    simpa only [hidx] using this
  have hprev_edge' : s(u, prev) ∈ E := by rwa [Sym2.eq_swap]
  have hu_deg : 2 ≤ edgeDeg E u := hdeg_ge2 u ⟨prev, hprev_edge'⟩
  -- Since `edgeDeg E u ≥ 2`, there is an edge `e' ∈ E` incident to `u` distinct from `s(u, prev)`.
  have hex_e' : ∃ e' ∈ E.filter (u ∈ ·), e' ≠ s(u, prev) := by
    have hcard : 1 < (E.filter (u ∈ ·)).card := by unfold edgeDeg at hu_deg; omega
    obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.1 hcard
    by_cases h1 : e₁ = s(u, prev)
    · exact ⟨e₂, he₂, fun h2 => hne12 (h1.trans h2.symm)⟩
    · exact ⟨e₁, he₁, h1⟩
  obtain ⟨e', he'_mem, he'_ne⟩ := hex_e'
  rw [Finset.mem_filter] at he'_mem
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 he'_mem.2
  have hw_in_E : s(u, w) ∈ E := he'_mem.1
  have hw_ne_prev : w ≠ prev := fun h => he'_ne (by rw [h])
  have hw_ne_u : w ≠ u := (hE_adj u w hw_in_E).ne.symm
  have hw_mem_p : w ∈ p := hmax (by omega) w hw_in_E
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hw_mem_p
  have hidx_ne_last : idx ≠ p.length - 1 := fun h => hw_ne_u (by rw [← hidx_eq]; congr 1)
  have hidx_ne_prev : idx ≠ p.length - 2 := fun h => hw_ne_prev (by rw [← hidx_eq]; congr 1)
  have hidx_bound : idx + 2 < p.length := by omega
  -- Take the suffix `vs = p.drop idx`; it forms a simple cycle of length `≥ 3` inside `E`!
  let vs : List V := p.drop idx
  have hvs_len : vs.length = p.length - idx := List.length_drop
  have hvs_ge3 : 3 ≤ vs.length := by omega
  have hvs_nodup : vs.Nodup := hp.2.1.drop
  have hvs_edges : ∀ i : Fin vs.length,
      s(vs[i.val], vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))) ∈ E := by
    intro i
    by_cases hlast : i.val + 1 < vs.length
    · have hmod : (i.val + 1) % vs.length = i.val + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod, vs, List.getElem_drop]
      have h1 := hp.2.2 (idx + i.val) (by omega)
      have h2 : idx + (i.val + 1) = idx + i.val + 1 := by omega
      simpa only [h2] using h1
    · have hi_eq : i.val = vs.length - 1 := by omega
      have hmod : (i.val + 1) % vs.length = 0 := by
        have : i.val + 1 = vs.length := by omega
        rw [this, Nat.mod_self]
      simp only [hmod, vs, List.getElem_drop]
      have h1 : idx + i.val = p.length - 1 := by omega
      have h2 : idx + 0 = idx := by omega
      simp only [h1, h2, hidx_eq]
      exact hw_in_E
  refine ⟨cycleEdges vs, ⟨vs, hvs_ge3, hvs_nodup, fun i => hE_adj _ _ (hvs_edges i), rfl⟩, ?_⟩
  intro e he
  rw [mem_cycleEdges_iff] at he
  rcases he with ⟨i, rfl⟩
  exact hvs_edges i

/-- Removing a simple cycle `C ⊆ E` from an even edge set `E` leaves a strictly smaller even edge set. -/
theorem evenEdgeSet_sdiff_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {E C : Finset (Sym2 V)} (hE : IsEvenEdgeSet G E) (hC : IsSimpleCycle G C) (hCE : C ⊆ E) :
    IsEvenEdgeSet G (E \ C) ∧ (E \ C).card < E.card := by
  have hC_even : IsEvenEdgeSet G C := isSimpleCycle_isEven hC
  refine ⟨⟨Finset.sdiff_subset.trans hE.1, fun v => ?_⟩, ?_⟩
  · have hdisj : Disjoint ((E \ C).filter (v ∈ ·)) (C.filter (v ∈ ·)) :=
      Finset.disjoint_left.2 fun e he1 he2 =>
        (Finset.mem_sdiff.1 (Finset.mem_filter.1 he1).1).2 (Finset.mem_filter.1 he2).1
    have hunion : ((E \ C).filter (v ∈ ·)) ∪ (C.filter (v ∈ ·)) = E.filter (v ∈ ·) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨he, _⟩, hv⟩ | ⟨he, hv⟩)
        · exact ⟨he, hv⟩
        · exact ⟨hCE he, hv⟩
      · rintro ⟨he, hv⟩
        by_cases h : e ∈ C
        · exact Or.inr ⟨h, hv⟩
        · exact Or.inl ⟨⟨he, h⟩, hv⟩
    have hcard : edgeDeg (E \ C) v + edgeDeg C v = edgeDeg E v := by
      unfold edgeDeg
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    obtain ⟨kE, hkE⟩ := hE.2 v
    obtain ⟨kC, hkC⟩ := hC_even.2 v
    refine ⟨kE - kC, ?_⟩
    omega
  · exact Finset.card_lt_card (Finset.sdiff_ssubset hCE (isSimpleCycle_nonempty hC))

/-- Every even edge set `E` decomposes into a list of edge-disjoint simple cycles
covering each edge of `E` once and each edge outside `E` zero times. -/
theorem evenEdgeSet_decomposes_into_cycles {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : IsEvenEdgeSet G E) :
    ∃ L : List (Finset (Sym2 V)),
      (∀ C ∈ L, IsSimpleCycle G C) ∧
      (∀ e : Sym2 V, (L.filter (fun C => decide (e ∈ C))).length = if e ∈ E then 1 else 0) := by
  suffices h : ∀ n : ℕ, ∀ E : Finset (Sym2 V), E.card = n → IsEvenEdgeSet G E →
      ∃ L : List (Finset (Sym2 V)),
        (∀ C ∈ L, IsSimpleCycle G C) ∧
        (∀ e : Sym2 V, (L.filter (fun C => decide (e ∈ C))).length = if e ∈ E then 1 else 0) by
    exact h E.card E rfl hE
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hcard hE
    by_cases hne : E.Nonempty
    · obtain ⟨C, hC, hCE⟩ := exists_simpleCycle_of_nonempty_even hE hne
      obtain ⟨hdiff_even, hdiff_lt⟩ := evenEdgeSet_sdiff_cycle hE hC hCE
      obtain ⟨L, hL_cyc, hL_cov⟩ := ih (E \ C).card (by omega) (E \ C) rfl hdiff_even
      refine ⟨C :: L, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.1 hX with rfl | hXL
        · exact hC
        · exact hL_cyc X hXL
      · intro e
        simp only [List.filter_cons]
        by_cases heC : e ∈ C
        · have heE : e ∈ E := hCE heC
          have heDiff : e ∉ E \ C := fun h => (Finset.mem_sdiff.1 h).2 heC
          simp only [decide_eq_true heC, ↓reduceIte, List.length_cons, hL_cov e, heDiff, heE]
        · simp only [decide_eq_false heC, Bool.false_eq_true, ↓reduceIte, hL_cov e]
          by_cases heE : e ∈ E
          · have heDiff : e ∈ E \ C := Finset.mem_sdiff.2 ⟨heE, heC⟩
            simp [heDiff, heE]
          · have heDiff : e ∉ E \ C := fun h => heE (Finset.mem_sdiff.1 h).1
            simp [heDiff, heE]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨[], by simp, by simp⟩

/-- **Reduction 1 (`hasEDC_iff_hasCDC`):** A finite simple graph admits an even-subgraph double
cover if and only if it admits a cycle double cover. -/
theorem hasEDC_iff_hasCDC {G : SimpleGraph V} [DecidableRel G.Adj] :
    HasEDC G ↔ HasCDC G := by
  constructor
  · rintro ⟨F, hF_even, hF_cov⟩
    -- Decompose each even subgraph `E ∈ F` into edge-disjoint simple cycles and concatenate.
    have hdecomp : ∀ E : Finset (Sym2 V),
        ∃ L : List (Finset (Sym2 V)),
          IsEvenEdgeSet G E →
            (∀ C ∈ L, IsSimpleCycle G C) ∧
            (∀ e : Sym2 V, (L.filter (fun C => decide (e ∈ C))).length = if e ∈ E then 1 else 0) := by
      intro E
      by_cases hE : IsEvenEdgeSet G E
      · obtain ⟨L, hL⟩ := evenEdgeSet_decomposes_into_cycles E hE
        exact ⟨L, fun _ => hL⟩
      · exact ⟨[], fun h => False.elim (hE h)⟩
    choose g hg using hdecomp
    refine ⟨F.flatMap g, ?_, ?_⟩
    · intro C hC
      rw [List.mem_flatMap] at hC
      rcases hC with ⟨E, hEF, hCg⟩
      exact (hg E (hF_even E hEF)).1 C hCg
    · intro e he
      have hlen : ∀ L : List (Finset (Sym2 V)), (∀ E ∈ L, IsEvenEdgeSet G E) →
          ((L.flatMap g).filter (fun C => decide (e ∈ C))).length =
            (L.filter (fun E => decide (e ∈ E))).length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons E rest ih =>
          intro hL
          have hE := hL E List.mem_cons_self
          have hrest : ∀ X ∈ rest, IsEvenEdgeSet G X := fun X hX => hL X (List.mem_cons_of_mem E hX)
          simp only [List.flatMap_cons, List.filter_append, List.length_append, ih hrest,
            (hg E hE).2 e, List.filter_cons]
          by_cases heE : e ∈ E
          · simp [heE]; omega
          · simp [heE]
      rw [hlen F hF_even, hF_cov e he]
  · rintro ⟨F, hF_cyc, hF_cov⟩
    exact ⟨F, fun C hC => isSimpleCycle_isEven (hF_cyc C hC), hF_cov⟩

/-! ## Section 3: Necessity of Bridgelessness -/

/-- **Reduction 2 (`hasCDC_implies_bridgeless`):** Every graph admitting a cycle double cover is bridgeless. -/
theorem hasCDC_implies_bridgeless {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : HasCDC G) : ∀ e ∈ G.edgeFinset, ¬ G.IsBridge e := by
  rcases h with ⟨F, hF_cyc, hF_cov⟩
  intro e he hbridge
  have hlen : (F.filter (fun C => decide (e ∈ C))).length = 2 := hF_cov e he
  have hne : F.filter (fun C => decide (e ∈ C)) ≠ [] := by
    intro hnil; rw [hnil] at hlen; simp at hlen
  obtain ⟨C, hCmem⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter, decide_eq_true_eq] at hCmem
  exact isSimpleCycle_not_bridge (hF_cyc C hCmem.1) hCmem.2 hbridge

/-- Every graph admitting an even-subgraph double cover is bridgeless. -/
theorem hasEDC_implies_bridgeless {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : HasEDC G) : ∀ e ∈ G.edgeFinset, ¬ G.IsBridge e :=
  hasCDC_implies_bridgeless (hasEDC_iff_hasCDC.1 h)

/-! ## Section 4: Nowhere-Zero `ℤ₂ × ℤ₂`-Flows (Tutte 4-Flows) & 3-Edge-Colorable Cubic Graphs -/

private theorem even_card_of_sum_zmod2_eq_zero {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ZMod 2) (hsum : ∑ x ∈ S, f x = 0) :
    Even (S.filter (fun x => f x = 1)).card := by
  have h1 : ∑ x ∈ S, f x = ∑ x ∈ S.filter (fun x => f x = 1), (1 : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => f x = 1) f]
    have hzero : ∑ x ∈ S.filter (fun x => ¬ f x = 1), f x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne1 : f x ≠ 1 := (Finset.mem_filter.1 hx).2
      generalize hfx : f x = y at hne1 ⊢
      fin_cases y
      · rfl
      · exact False.elim (hne1 rfl)
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro x hx
    exact (Finset.mem_filter.1 hx).2
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hdvd : 2 ∣ (S.filter (fun x => f x = 1)).card := (ZMod.natCast_eq_zero_iff _ 2).1 hsum
  exact even_iff_two_dvd.2 hdvd

/-- **Reduction 3 (`nowhereZeroZ2xZ2Flow_has_edc`):** Every finite simple graph admitting a
nowhere-zero `ZMod 2 × ZMod 2`-flow admits a 3-even-subgraph double cover. -/
theorem nowhereZeroZ2xZ2Flow_has_edc {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : Sym2 V → ZMod 2 × ZMod 2} (hf : IsNowhereZeroZ2xZ2Flow G f) :
    HasEDC G := by
  let E₁ : Finset (Sym2 V) := G.edgeFinset.filter (fun e => (f e).1 = 1)
  let E₂ : Finset (Sym2 V) := G.edgeFinset.filter (fun e => (f e).2 = 1)
  let E₃ : Finset (Sym2 V) := G.edgeFinset.filter (fun e => (f e).1 + (f e).2 = 1)
  have hE₁ : IsEvenEdgeSet G E₁ := by
    refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
    have hv : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).1 = 0 := by
      have := congrArg Prod.fst (hf.2 v)
      simpa [Prod.fst_sum] using this
    have heq : E₁.filter (v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).filter (fun e => (f e).1 = 1) := by
      ext e; simp only [E₁, Finset.mem_filter]; tauto
    unfold edgeDeg
    rw [heq]
    exact even_card_of_sum_zmod2_eq_zero _ (fun e => (f e).1) hv
  have hE₂ : IsEvenEdgeSet G E₂ := by
    refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
    have hv : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).2 = 0 := by
      have := congrArg Prod.snd (hf.2 v)
      simpa [Prod.snd_sum] using this
    have heq : E₂.filter (v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).filter (fun e => (f e).2 = 1) := by
      ext e; simp only [E₂, Finset.mem_filter]; tauto
    unfold edgeDeg
    rw [heq]
    exact even_card_of_sum_zmod2_eq_zero _ (fun e => (f e).2) hv
  have hE₃ : IsEvenEdgeSet G E₃ := by
    refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
    have hv : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), ((f e).1 + (f e).2) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).1 = 0 := by
        have := congrArg Prod.fst (hf.2 v); simpa [Prod.fst_sum] using this
      have h2 : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).2 = 0 := by
        have := congrArg Prod.snd (hf.2 v); simpa [Prod.snd_sum] using this
      rw [h1, h2, add_zero]
    have heq : E₃.filter (v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).filter (fun e => (f e).1 + (f e).2 = 1) := by
      ext e; simp only [E₃, Finset.mem_filter]; tauto
    unfold edgeDeg
    rw [heq]
    exact even_card_of_sum_zmod2_eq_zero _ (fun e => (f e).1 + (f e).2) hv
  refine ⟨[E₁, E₂, E₃], ?_, ?_⟩
  · intro E hE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    · exact hE₁
    · exact hE₂
    · exact hE₃
  · intro e he
    have hlen3 : ∀ (p : Finset (Sym2 V) → Bool) (x y z : Finset (Sym2 V)),
        ([x, y, z].filter p).length =
          (if p x then 1 else 0) + (if p y then 1 else 0) + (if p z then 1 else 0) := by
      intro p x y z; cases hx : p x <;> cases hy : p y <;> cases hz : p z <;> simp [List.filter_cons, hx, hy, hz]
    have h1 : e ∈ E₁ ↔ (f e).1 = 1 := by simp [E₁, he]
    have h2 : e ∈ E₂ ↔ (f e).2 = 1 := by simp [E₂, he]
    have h3 : e ∈ E₃ ↔ (f e).1 + (f e).2 = 1 := by simp [E₃, he]
    have hnz : f e ≠ (0, 0) := hf.1 e he
    rcases hfe : f e with ⟨a, b⟩
    rw [hfe] at hnz h1 h2 h3
    rw [hlen3]
    simp only [h1, h2, h3]
    fin_cases a <;> fin_cases b
    · exact False.elim (hnz rfl)
    · decide
    · decide
    · decide

/-- Every finite simple graph admitting a nowhere-zero `ZMod 2 × ZMod 2`-flow admits a cycle double cover. -/
theorem nowhereZeroZ2xZ2Flow_has_cdc {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : Sym2 V → ZMod 2 × ZMod 2} (hf : IsNowhereZeroZ2xZ2Flow G f) :
    HasCDC G :=
  hasEDC_iff_hasCDC.1 (nowhereZeroZ2xZ2Flow_has_edc hf)

/-- Map from `Fin 3` to the 3 nonzero elements of `ZMod 2 × ZMod 2`. -/
def colorToZ2xZ2 : Fin 3 → ZMod 2 × ZMod 2
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)

/-- **Reduction 4 (`threeEdgeColorable_cubic_has_cdc`):** Every 3-edge-colorable cubic graph
admits a nowhere-zero `ZMod 2 × ZMod 2`-flow, and therefore admits a cycle double cover.
(Thus any counterexample to the Cycle Double Cover Conjecture among cubic graphs must be a snark.) -/
theorem threeEdgeColorable_cubic_has_cdc {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ v : V, G.degree v = 3)
    {c : Sym2 V → Fin 3} (hc : IsProper3EdgeColoring G c) :
    HasCDC G := by
  apply nowhereZeroZ2xZ2Flow_has_cdc (f := fun e => colorToZ2xZ2 (c e))
  constructor
  · intro e _
    dsimp only
    generalize c e = k
    fin_cases k <;> decide
  · intro v
    have hcard : (G.edgeFinset.filter (v ∈ ·)).card = 3 := by
      have hinc : G.edgeFinset.filter (v ∈ ·) = G.incidenceFinset v := by
        ext e
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset]
        rfl
      rw [hinc, SimpleGraph.card_incidenceFinset_eq_degree, hcubic v]
    have hinj : Set.InjOn c (G.edgeFinset.filter (v ∈ ·) : Set (Sym2 V)) := by
      intro e₁ he₁ e₂ he₂ hceq
      by_contra hne
      simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      exact hc e₁ he₁.1 e₂ he₂.1 hne ⟨v, he₁.2, he₂.2⟩ hceq
    have himg : (G.edgeFinset.filter (v ∈ ·)).image c = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
    have hsum : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), colorToZ2xZ2 (c e) =
        ∑ k ∈ (G.edgeFinset.filter (v ∈ ·)).image c, colorToZ2xZ2 k := by
      rw [Finset.sum_image (fun e₁ he₁ e₂ he₂ h => hinj he₁ he₂ h)]
    rw [hsum, himg]
    decide

end CycleProperties

/-! ## Section 5: Certified Snark Witness — The Petersen Graph `P₁₀` -/

section PetersenWitness

/-- Adjacency relation of the Petersen graph `P₁₀`:
outer 5-cycle `0-1-2-3-4`, inner 5-star `5-7-9-6-8`, spokes `i ↔ i+5`. -/
def petersenAdj (u v : Fin 10) : Prop :=
  let a := u.val
  let b := v.val
  (a < 5 ∧ b < 5 ∧ ((a + 1) % 5 = b ∨ (b + 1) % 5 = a)) ∨
  (5 ≤ a ∧ 5 ≤ b ∧ (((a - 5) + 2) % 5 = b - 5 ∨ ((b - 5) + 2) % 5 = a - 5)) ∨
  (a < 5 ∧ b = a + 5) ∨
  (b < 5 ∧ a = b + 5)

instance : DecidableRel petersenAdj := fun u v => by
  unfold petersenAdj
  infer_instance

def petersenGraph : SimpleGraph (Fin 10) where
  Adj := petersenAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel petersenGraph.Adj := fun u v => by
  change Decidable (petersenAdj u v)
  infer_instance

/-- The Petersen graph is 3-regular (cubic). -/
theorem petersen_is_cubic : ∀ v : Fin 10, petersenGraph.degree v = 3 := by
  decide

/-- The 6 pentagons of the hemi-dodecahedron forming a cycle double cover of `P₁₀`. -/
def petersenCycleVerts : List (List (Fin 10)) :=
  [ [0, 1, 2, 3, 4]
  , [0, 1, 6, 8, 5]
  , [1, 2, 7, 9, 6]
  , [2, 3, 8, 5, 7]
  , [3, 4, 9, 6, 8]
  , [4, 0, 5, 7, 9]
  ]

def petersenCycles : List (Finset (Sym2 (Fin 10))) :=
  petersenCycleVerts.map cycleEdges

/-- **Certified Snark Witness (`petersen_has_cdc`):** The Petersen graph `P₁₀` admits an explicit
6-pentagon cycle double cover. -/
theorem petersen_has_cdc : HasCDC petersenGraph := by
  refine ⟨petersenCycles, ?_, ?_⟩
  · intro C hC
    simp only [petersenCycles, petersenCycleVerts, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[0, 1, 2, 3, 4], by decide, by decide, by decide, rfl⟩
    · exact ⟨[0, 1, 6, 8, 5], by decide, by decide, by decide, rfl⟩
    · exact ⟨[1, 2, 7, 9, 6], by decide, by decide, by decide, rfl⟩
    · exact ⟨[2, 3, 8, 5, 7], by decide, by decide, by decide, rfl⟩
    · exact ⟨[3, 4, 9, 6, 8], by decide, by decide, by decide, rfl⟩
    · exact ⟨[4, 0, 5, 7, 9], by decide, by decide, by decide, rfl⟩
  · decide

end PetersenWitness

end MATH10238
