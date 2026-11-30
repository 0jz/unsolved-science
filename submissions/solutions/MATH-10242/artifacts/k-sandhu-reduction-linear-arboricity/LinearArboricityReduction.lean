import Mathlib

/-!
# Formal Reduction for the Linear Arboricity Conjecture (MATH-10242)

The **Linear Arboricity Conjecture** (Akiyama, Exoo, and Harary, 1981) asserts that the edge set
of every finite simple graph `G` with maximum degree `Δ(G)` can be partitioned into (equivalently,
covered by) at most `⌈(Δ(G) + 1) / 2⌉` linear forests (acyclic simple graphs with maximum degree `≤ 2`).

We formalize linear forests, linear arboricity covers/partitions, and prove five exact structural
theorems in standalone Lean 4.36.0 + Mathlib v4.36.0 (zero `sorry`, standard axioms only):
1. `hasLinearForestCover_iff_partition` & `hasLinearForestCover_of_hom`: Covering `E(G)` by `k`
   linear forests is equivalent to partitioning `E(G)` into `k` edge-disjoint linear forests, and
   `HasLinearForestCover` pulls back along any injective graph homomorphism (in particular, is
   monotone under subgraphs).
2. `linearForestCover_ge_half_deg` & `regular_linearForestCover_sharp`: Every graph satisfies
   `Δ(G) ≤ 2 * k`, and every `d`-regular graph (`d ≥ 1`, `n ≥ 2`) satisfies `k ≥ ⌈(d + 1) / 2⌉`
   (since every acyclic graph on `n ≥ 1` vertices has `∑ v, deg v ≤ 2 * (n - 1)`), proving that the
   conjectured bound is **exact for every regular graph**.
3. `exists_regular_embedding` & `lac_iff_regular`: Every finite simple graph `G` with `Δ(G) ≤ d`
   embeds into a `d`-regular finite simple graph (via iterated deficiency-reducing doubling),
   yielding the exact equivalence reducing the full Linear Arboricity Conjecture to `d`-regular graphs.
4. `star_hasLinearForestCover` & `cycle_hasLinearForestCover`: Exact linear-forest decompositions
   for all stars `K_{1,m}` (`⌈m / 2⌉` forests) and all cycles `C_n` (`n ≥ 3`, `2` forests).
5. `completeGraph_even_hasLinearForestCover` & `completeGraph_odd_hasLinearForestCover`: Exact
   linear-forest decompositions for all complete graphs `K_{2m}` (`m` Hamilton paths via the
   Walecki modular zig-zag construction) and `K_{2m - 1}` (`m` forests).
-/

open scoped BigOperators Classical

namespace MATH10242

/-- Neighborhood of `v` in `G` as a `Finset`. -/
noncomputable def nbrs {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

/-- Degree of `v` in `G`. -/
noncomputable def deg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (nbrs G v).card

/-- A linear forest is an acyclic simple graph in which every vertex has degree at most `2`. -/
def IsLinearForest {V : Type*} [Fintype V] (F : SimpleGraph V) : Prop :=
  F.IsAcyclic ∧ ∀ v : V, deg F v ≤ 2

/-- `G` admits a cover of its edges by `k` linear forests. -/
def HasLinearForestCover {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V,
    (∀ i, IsLinearForest (F i)) ∧ (∀ u v, G.Adj u v → ∃ i, (F i).Adj u v)

/-- `G` admits an edge-disjoint partition of its edges into `k` linear forests. -/
def HasLinearForestPartition {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V,
    (∀ i, IsLinearForest (F i)) ∧
    (∀ i, F i ≤ G) ∧
    (∀ i j, i ≠ j → ∀ u v, ¬ ((F i).Adj u v ∧ (F j).Adj u v)) ∧
    (∀ u v, G.Adj u v → ∃ i, (F i).Adj u v)

/-- The **Linear Arboricity Conjecture** (Akiyama–Exoo–Harary, 1981; `MATH-10242`):
in `ℕ`, `⌈(Δ + 1) / 2⌉ = (Δ + 2) / 2`. -/
def LinearArboricityConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (Δ : ℕ),
    (∀ v, deg G v ≤ Δ) → HasLinearForestCover G ((Δ + 2) / 2)

/-- The Linear Arboricity Conjecture restricted to `d`-regular graphs. -/
def LinearArboricityRegular : Prop :=
  ∀ (n d : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, deg G v = d) → HasLinearForestCover G ((d + 2) / 2)

/-! ### Section 1: Monotonicity, Pullback, and Cover-vs-Partition Equivalence -/

lemma deg_le_of_le {V : Type*} [Fintype V] {H G : SimpleGraph V} (hle : H ≤ G) (v : V) :
    deg H v ≤ deg G v := by
  apply Finset.card_le_card
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hle (Finset.mem_filter.mp hu).2⟩

lemma isLinearForest_of_le {V : Type*} [Fintype V] {H F : SimpleGraph V}
    (hle : H ≤ F) (hF : IsLinearForest F) : IsLinearForest H := by
  refine ⟨fun v p hp => ?_, fun v => (deg_le_of_le hle v).trans (hF.2 v)⟩
  let hom : H →g F := ⟨id, fun h => hle h⟩
  exact hF.1 (p.map hom) (hp.map Function.injective_id)

/-- Pullback of a graph along an injective map. -/
def pullbackGraph {U V : Type*} (f : U → V) (G : SimpleGraph V) : SimpleGraph U where
  Adj u₁ u₂ := G.Adj (f u₁) (f u₂)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun u h => G.loopless.irrefl (f u) h⟩

lemma isLinearForest_pullback {U V : Type*} [Fintype U] [Fintype V]
    {f : U → V} (hf : Function.Injective f) {F : SimpleGraph V} (hF : IsLinearForest F) :
    IsLinearForest (pullbackGraph f F) := by
  constructor
  · intro u p hp
    let hom : pullbackGraph f F →g F := ⟨f, fun h => h⟩
    exact hF.1 (p.map hom) (hp.map hf)
  · intro u
    have hle : (nbrs (pullbackGraph f F) u).card ≤ (nbrs F (f u)).card := by
      have hsub : (nbrs (pullbackGraph f F) u).image f ⊆ nbrs F (f u) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      calc (nbrs (pullbackGraph f F) u).card
          = ((nbrs (pullbackGraph f F) u).image f).card := (Finset.card_image_of_injective _ hf).symm
        _ ≤ (nbrs F (f u)).card := Finset.card_le_card hsub
    exact hle.trans (hF.2 (f u))

/-- **Theorem 1a (Pullback / Subgraph Monotonicity):**
If `f : U → V` is an injective graph homomorphism from `H` to `G`, then any `k`-linear-forest
cover of `G` pulls back to a `k`-linear-forest cover of `H`. -/
theorem hasLinearForestCover_of_hom {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {f : U → V}
    (hf : Function.Injective f) (hadj : ∀ u₁ u₂, H.Adj u₁ u₂ → G.Adj (f u₁) (f u₂))
    {k : ℕ} (hcov : HasLinearForestCover G k) : HasLinearForestCover H k := by
  rcases hcov with ⟨F, hF, hE⟩
  refine ⟨fun i => pullbackGraph f (F i), fun i => isLinearForest_pullback hf (hF i), ?_⟩
  intro u₁ u₂ h
  exact hE (f u₁) (f u₂) (hadj u₁ u₂ h)

/-- **Theorem 1b (Cover ↔ Edge-Disjoint Partition Equivalence):**
Covering `E(G)` by `k` linear forests is equivalent to partitioning `E(G)` into `k` edge-disjoint
linear forests. -/
theorem hasLinearForestCover_iff_partition {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    HasLinearForestCover G k ↔ HasLinearForestPartition G k := by
  constructor
  · rintro ⟨F, hF, hE⟩
    let F' : Fin k → SimpleGraph V := fun i =>
      { Adj := fun u v => G.Adj u v ∧ (F i).Adj u v ∧ ∀ j : Fin k, j < i → ¬ (F j).Adj u v
        symm := ⟨fun u v ⟨hG, hFi, hmin⟩ =>
          ⟨G.symm.symm _ _ hG, (F i).symm.symm _ _ hFi,
            fun j hj hFj => hmin j hj ((F j).symm.symm _ _ hFj)⟩⟩
        loopless := ⟨fun u ⟨hG, _, _⟩ => G.loopless.irrefl u hG⟩ }
    refine ⟨F', ?_, ?_, ?_, ?_⟩
    · intro i
      exact isLinearForest_of_le (fun _ _ h => h.2.1) (hF i)
    · intro i _ _ h
      exact h.1
    · intro i j hij u v ⟨hi, hj⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hj.2.2 i hlt hi.2.1
      · exact hij rfl
      · exact hi.2.2 j hgt hj.2.1
    · intro u v huv
      have hex : ∃ n : ℕ, ∃ hn : n < k, (F ⟨n, hn⟩).Adj u v := by
        rcases hE u v huv with ⟨i, hi⟩
        exact ⟨i.1, i.2, hi⟩
      let m := Nat.find hex
      have hm : ∃ hn : m < k, (F ⟨m, hn⟩).Adj u v := Nat.find_spec hex
      rcases hm with ⟨hmk, hFm⟩
      refine ⟨⟨m, hmk⟩, huv, hFm, fun j hj hFj => ?_⟩
      exact Nat.find_min hex hj ⟨j.2, hFj⟩
  · rintro ⟨F, hF, _, _, hE⟩
    exact ⟨F, hF, hE⟩

/-! ### Section 2: Universal Lower Bound and Sharpness for Regular Graphs -/

/-- **Theorem 2a (Universal Lower Bound `Δ(G) ≤ 2k`):** -/
theorem linearForestCover_ge_half_deg {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hcov : HasLinearForestCover G k) (v : V) :
    deg G v ≤ 2 * k := by
  rcases hcov with ⟨F, hF, hE⟩
  have hsub : nbrs G v ⊆ Finset.univ.biUnion (fun i : Fin k => nbrs (F i) v) := by
    intro u hu
    rcases hE v u (Finset.mem_filter.mp hu).2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hi⟩⟩
  calc deg G v
      ≤ (Finset.univ.biUnion (fun i : Fin k => nbrs (F i) v)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin k, (nbrs (F i) v).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum fun i _ => (hF i).2 v
    _ = 2 * k := by simp [mul_comm]

/-- A list of vertices where consecutive elements are adjacent in `F`. -/
def IsAdjChain {V : Type*} (F : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => F.Adj a b ∧ IsAdjChain F (b :: rest)

/-- In a finite acyclic graph with at least one edge, there is a vertex of degree `1` (a leaf).
Proved by taking a longest simple path (`IsPath`) and observing its endpoint cannot have
another neighbor without extending the path or closing a cycle. -/
lemma exists_deg_one_of_acyclic {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hacyc : F.IsAcyclic) (hedge : ∃ u v : V, F.Adj u v) :
    ∃ v : V, deg F v = 1 := by
  let IsSimplePath : List V → Prop := fun L => L.Nodup ∧ IsAdjChain F L
  have hlen_le : ∀ L : List V, IsSimplePath L → L.length ≤ Fintype.card V := fun L ⟨hnd, _⟩ =>
    hnd.length_le_card
  have hex2 : ∃ m : ℕ, ∃ L : List V, IsSimplePath L ∧ L.length = m ∧ 2 ≤ m := by
    rcases hedge with ⟨u, v, huv⟩
    refine ⟨2, [u, v], ⟨?_, ⟨huv, trivial⟩⟩, rfl, le_rfl⟩
    simp [F.ne_of_adj huv]
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun m => ∃ L : List V, IsSimplePath L ∧ L.length = m)
  have hS_ne : S.Nonempty := by
    rcases hex2 with ⟨m, L, hL, hm, _⟩
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, L, hL, hm⟩⟩
    have := hlen_le L hL
    omega
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  rcases (Finset.mem_filter.mp hm_mem).2 with ⟨L, ⟨hnd, hch⟩, hLlen⟩
  have hm_ge2 : 2 ≤ m := by
    rcases hex2 with ⟨m0, L0, hL0, hm0, h2⟩
    have hm0_mem : m0 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hlen_le L0 hL0; omega), L0, hL0, hm0⟩
    exact h2.trans (Finset.le_max' S m0 hm0_mem)
  match L with
  | [] => simp at hLlen; omega
  | [_] => simp at hLlen; omega
  | a :: b :: rest =>
    refine ⟨a, ?_⟩
    have hab : F.Adj a b := hch.1
    have hch_b : IsAdjChain F (b :: rest) := hch.2
    have hb_in : b ∈ nbrs F a := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
    have huniq : nbrs F a = {b} := by
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · intro hw
        have haw : F.Adj a w := (Finset.mem_filter.mp hw).2
        by_contra hwb
        by_cases hwin : w ∈ (a :: b :: rest)
        · have hwa : w ≠ a := (F.ne_of_adj haw).symm
          have hw_rest : w ∈ rest := by
            simp only [List.mem_cons] at hwin
            rcases hwin with rfl | rfl | hr
            · exact absurd rfl hwa
            · exact absurd rfl hwb
            · exact hr
          have hwalk_of_chain : ∀ (xs : List V) (x y : V),
              (x :: xs).Nodup → IsAdjChain F (x :: xs) → y ∈ xs →
              ∃ p : F.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ (x :: xs) := by
            intro xs
            induction xs with
            | nil => intro _ _ _ _ hy; simp at hy
            | cons c cs ih =>
              intro x y hnd' hch' hy
              have hxc : F.Adj x c := hch'.1
              have hch_c : IsAdjChain F (c :: cs) := hch'.2
              have hnd_c : (c :: cs).Nodup := (List.nodup_cons.mp hnd').2
              have hx_notin : x ∉ (c :: cs) := (List.nodup_cons.mp hnd').1
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hycs
              · refine ⟨SimpleGraph.Walk.cons hxc SimpleGraph.Walk.nil, ?_, ?_⟩
                · rw [SimpleGraph.Walk.isPath_def]
                  simp [F.ne_of_adj hxc]
                · intro z hz
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases ih c y hnd_c hch_c hycs with ⟨p, hp, hsupp⟩
                refine ⟨SimpleGraph.Walk.cons hxc p, ?_, ?_⟩
                · rw [SimpleGraph.Walk.isPath_def] at hp ⊢
                  simp only [SimpleGraph.Walk.support_cons, List.nodup_cons]
                  exact ⟨fun hx => hx_notin (hsupp x hx), hp⟩
                · intro z hz
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with rfl | hz'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (hsupp z hz')
          rcases hwalk_of_chain rest b w (List.nodup_cons.mp hnd).2 hch_b hw_rest with ⟨p, hp, hsupp⟩
          have ha_notin_p : a ∉ p.support := fun ha =>
            (List.nodup_cons.mp hnd).1 (hsupp a ha)
          let q : F.Walk a w := SimpleGraph.Walk.cons hab p
          have hq_path : q.IsPath := by
            rw [SimpleGraph.Walk.isPath_def] at hp ⊢
            simp only [q, SimpleGraph.Walk.support_cons, List.nodup_cons]
            exact ⟨ha_notin_p, hp⟩
          let cyc : F.Walk w w := SimpleGraph.Walk.cons (F.symm.symm _ _ haw) q
          have hnotmem : s(w, a) ∉ q.edges := by
            intro hmem
            simp only [q, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem_p
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨h, _⟩
              · exact F.ne_of_adj haw h.symm
              · exact hwb h
            · have ha_mem : a ∈ p.support :=
                SimpleGraph.Walk.fst_mem_support_of_mem_edges p (Sym2.eq_swap ▸ hmem_p)
              exact ha_notin_p ha_mem
          have hcyc : cyc.IsCycle :=
            { edges_nodup := by
                simp only [cyc, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                exact ⟨hnotmem, hq_path.edges_nodup⟩
              ne_nil := by simp [cyc]
              support_nodup := by
                simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons]
                exact hq_path.support_nodup }
          exact hacyc cyc hcyc
        · have hL' : IsSimplePath (w :: a :: b :: rest) :=
            ⟨List.nodup_cons.mpr ⟨hwin, hnd⟩, ⟨F.symm.symm _ _ haw, hch⟩⟩
          have hm1_mem : m + 1 ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, w :: a :: b :: rest, hL', ?_⟩
            · have := hlen_le (w :: a :: b :: rest) hL'
              simp only [List.length_cons] at this hLlen ⊢
              omega
            · simp only [List.length_cons] at hLlen ⊢
              omega
          have hle := Finset.le_max' S (m + 1) hm1_mem
          omega
      · rintro rfl; exact hb_in
    rw [deg, huniq, Finset.card_singleton]

/-- **Lemma (Acyclic Degree-Sum Bound `∑ v, deg v ≤ 2(n - 1)`):** -/
theorem acyclic_sum_deg_le :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (_ : Fintype.card V = n) (_ : 1 ≤ n)
      {F : SimpleGraph V} (_ : F.IsAcyclic),
      ∑ v : V, deg F v ≤ 2 * (n - 1) := by
  intro n
  induction n with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro V _ hcard _ F hacyc
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : ∀ v : V, deg F v = 0 := by
        intro v
        have hempty : nbrs F v = ∅ := by
          ext u
          simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro hvu
          have hsub : ({v, u} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem (by simp [F.ne_of_adj hvu]),
            Finset.card_singleton, hcard] at hsub
          omega
        rw [deg, hempty, Finset.card_empty]
      simp [h0]
    · by_cases hedge : ∃ u v : V, F.Adj u v
      · rcases exists_deg_one_of_acyclic hacyc hedge with ⟨v₀, hv₀⟩
        let V' := {x : V // x ≠ v₀}
        let F' : SimpleGraph V' := pullbackGraph Subtype.val F
        have hF'_acyc : F'.IsAcyclic := fun u p hp =>
          hacyc (p.map ⟨Subtype.val, fun h => h⟩) (hp.map Subtype.val_injective)
        have hcard' : Fintype.card V' = m := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
          omega
        have hIH := ih hcard' (by omega) hF'_acyc
        -- Relate ∑ v : V, deg F v to ∑ x : V', deg F' x + 2 * deg F v₀.
        have hdeg_split : ∀ x : V', deg F x.1 = deg F' x + (if F.Adj x.1 v₀ then 1 else 0) := by
          intro x
          have hmap : (nbrs F' x).map ⟨Subtype.val, Subtype.val_injective⟩ =
              (nbrs F x.1).erase v₀ := by
            ext u
            simp only [Finset.mem_map, Finset.mem_erase, nbrs, F', pullbackGraph,
              Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨⟨y, hy⟩, hxy, rfl⟩
              exact ⟨hy, hxy⟩
            · rintro ⟨hu, hxu⟩
              exact ⟨⟨u, hu⟩, hxu, rfl⟩
          have hcard_er : deg F' x = ((nbrs F x.1).erase v₀).card := by
            rw [deg, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
          rw [hcard_er, deg]
          by_cases hadj : F.Adj x.1 v₀
          · have hmem : v₀ ∈ nbrs F x.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hadj⟩
            rw [if_pos hadj, Finset.card_erase_of_mem hmem]
            have hpos : 0 < (nbrs F x.1).card := Finset.card_pos.mpr ⟨v₀, hmem⟩
            omega
          · have hnmem : v₀ ∉ nbrs F x.1 := fun hm => hadj (Finset.mem_filter.mp hm).2
            rw [if_neg hadj, Finset.erase_eq_of_notMem hnmem, add_zero]
        have hsum_v : ∑ v : V, deg F v = deg F v₀ + ∑ x : V', deg F x.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
          congr 1
          symm
          refine Finset.sum_nbij (fun x : V' => x.1) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro u hu
            exact ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        have hsum_adj : ∑ x : V', (if F.Adj x.1 v₀ then 1 else 0) = deg F v₀ := by
          rw [← Finset.card_filter, deg]
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              F.symm.symm _ _ (Finset.mem_filter.mp hx).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro u hu
            have hvu : F.Adj v₀ u := (Finset.mem_filter.mp hu).2
            exact ⟨⟨u, (F.ne_of_adj hvu).symm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.symm.symm _ _ hvu⟩, rfl⟩
        have htotal : ∑ v : V, deg F v = 2 * deg F v₀ + ∑ x : V', deg F' x := by
          rw [hsum_v]
          simp_rw [hdeg_split]
          rw [Finset.sum_add_distrib, hsum_adj]
          omega
        rw [htotal, hv₀]
        omega
      · push Not at hedge
        have h0 : ∀ v : V, deg F v = 0 := by
          intro v
          have hempty : nbrs F v = ∅ := by
            ext u; simp [nbrs, hedge v u]
          rw [deg, hempty, Finset.card_empty]
        simp [h0]

/-- **Theorem 2b (Exact Sharpness for ALL `d`-Regular Graphs):**
Every `d`-regular graph (`d ≥ 1`) on `n ≥ 2` vertices requires strictly more than `d / 2` linear
forests, i.e., `k ≥ (d + 2) / 2 = ⌈(d + 1) / 2⌉`. -/
theorem regular_linearForestCover_sharp {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d k : ℕ}
    (hcard : Fintype.card V = n) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hreg : ∀ v, deg G v = d) (hcov : HasLinearForestCover G k) :
    (d + 2) / 2 ≤ k := by
  rcases hcov with ⟨F, hF, hE⟩
  have hsum_le : ∑ v : V, deg G v ≤ ∑ i : Fin k, ∑ v : V, deg (F i) v := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have hsub : nbrs G v ⊆ Finset.univ.biUnion (fun i : Fin k => nbrs (F i) v) := by
      intro u hu
      rcases hE v u (Finset.mem_filter.mp hu).2 with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hi⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hG_sum : ∑ v : V, deg G v = n * d := by
    simp [hreg, hcard]
  have hF_sum : ∑ i : Fin k, ∑ v : V, deg (F i) v ≤ k * (2 * (n - 1)) := by
    calc ∑ i : Fin k, ∑ v : V, deg (F i) v
        ≤ ∑ _i : Fin k, 2 * (n - 1) :=
          Finset.sum_le_sum fun i _ => acyclic_sum_deg_le n hcard (by omega) (hF i).1
      _ = k * (2 * (n - 1)) := by simp
  have hcomb : n * d ≤ k * (2 * (n - 1)) := by omega
  have hgt : d < 2 * k := by
    by_contra hle
    push Not at hle
    have h1 : k * (2 * (n - 1)) ≤ d * (n - 1) := by nlinarith
    have h2 : n * d ≤ d * (n - 1) := hcomb.trans h1
    have h3 : d * n ≤ d * (n - 1) := by linarith
    have h4 : d * (n - 1) + d = d * n := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  omega

/-! ### Section 3: Exact Reduction of LAC to Regular Graphs -/

lemma mem_nbrs {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) :
    u ∈ nbrs G v ↔ G.Adj v u := by
  simp [nbrs]

/-- One doubling step: given `G` on `V` with `deg G v ≤ d`, construct `doubleStep G d` on `V ⊕ V`
connecting `inl v` to `inr v` whenever `deg G v < d`. -/
noncomputable def doubleStep {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => G.Adj u v
    | Sum.inl u, Sum.inr v => u = v ∧ deg G u < d
    | Sum.inr u, Sum.inl v => u = v ∧ deg G u < d
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact G.symm.symm _ _ h
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact G.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (u | u) h <;> exact G.loopless.irrefl u h⟩

lemma deg_doubleStep_inl {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (u : V) :
    deg (doubleStep G d) (Sum.inl u) = deg G u + if deg G u < d then 1 else 0 := by
  let S₁ : Finset (V ⊕ V) := (nbrs G u).map ⟨Sum.inl, Sum.inl_injective⟩
  let S₂ : Finset (V ⊕ V) := if deg G u < d then {Sum.inr u} else ∅
  have heq : nbrs (doubleStep G d) (Sum.inl u) = S₁ ∪ S₂ := by
    ext x
    rw [mem_nbrs, Finset.mem_union]
    cases x with
    | inl v =>
      have h1 : Sum.inl v ∈ S₁ ↔ G.Adj u v := by simp [S₁, mem_nbrs]
      have h2 : Sum.inl v ∉ S₂ := by
        by_cases hlt : deg G u < d <;> simp [S₂, hlt]
      change G.Adj u v ↔ _
      rw [h1]
      exact ⟨Or.inl, fun h => h.resolve_right h2⟩
    | inr v =>
      have h1 : Sum.inr v ∉ S₁ := by simp [S₁]
      have h2 : Sum.inr v ∈ S₂ ↔ u = v ∧ deg G u < d := by
        by_cases hlt : deg G u < d <;> simp [S₂, hlt, eq_comm]
      change (u = v ∧ deg G u < d) ↔ _
      rw [h2]
      exact ⟨Or.inr, fun h => h.resolve_left h1⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [S₁, Finset.mem_map, Function.Embedding.coeFn_mk] at h1
    rcases h1 with ⟨_, _, rfl⟩
    by_cases hlt : deg G u < d <;> simp [S₂, hlt] at h2
  have hS₂ : S₂.card = if deg G u < d then 1 else 0 := by
    dsimp only [S₂]
    split_ifs <;> simp
  rw [deg, heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, hS₂]
  rfl

lemma deg_doubleStep_inr {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (u : V) :
    deg (doubleStep G d) (Sum.inr u) = deg G u + if deg G u < d then 1 else 0 := by
  let S₁ : Finset (V ⊕ V) := (nbrs G u).map ⟨Sum.inr, Sum.inr_injective⟩
  let S₂ : Finset (V ⊕ V) := if deg G u < d then {Sum.inl u} else ∅
  have heq : nbrs (doubleStep G d) (Sum.inr u) = S₁ ∪ S₂ := by
    ext x
    rw [mem_nbrs, Finset.mem_union]
    cases x with
    | inl v =>
      have h1 : Sum.inl v ∉ S₁ := by simp [S₁]
      have h2 : Sum.inl v ∈ S₂ ↔ u = v ∧ deg G u < d := by
        by_cases hlt : deg G u < d <;> simp [S₂, hlt, eq_comm]
      change (u = v ∧ deg G u < d) ↔ _
      rw [h2]
      exact ⟨Or.inr, fun h => h.resolve_left h1⟩
    | inr v =>
      have h1 : Sum.inr v ∈ S₁ ↔ G.Adj u v := by simp [S₁, mem_nbrs]
      have h2 : Sum.inr v ∉ S₂ := by
        by_cases hlt : deg G u < d <;> simp [S₂, hlt]
      change G.Adj u v ↔ _
      rw [h1]
      exact ⟨Or.inl, fun h => h.resolve_right h2⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [S₁, Finset.mem_map, Function.Embedding.coeFn_mk] at h1
    rcases h1 with ⟨_, _, rfl⟩
    by_cases hlt : deg G u < d <;> simp [S₂, hlt] at h2
  have hS₂ : S₂.card = if deg G u < d then 1 else 0 := by
    dsimp only [S₂]
    split_ifs <;> simp
  rw [deg, heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, hS₂]
  rfl

/-- **Theorem 3a (Regularization Embedding):**
Every finite simple graph `G` on `Fin n` with `Δ(G) ≤ d` embeds as a subgraph of a `d`-regular
finite simple graph `H` on `Fin m`. -/
theorem exists_regular_embedding (d : ℕ) :
    ∀ (r : ℕ) (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, d - r ≤ deg G v ∧ deg G v ≤ d) →
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : Fin n → Fin m),
        Function.Injective f ∧ (∀ u v, G.Adj u v → H.Adj (f u) (f v)) ∧ (∀ w, deg H w = d) := by
  intro r
  induction r with
  | zero =>
    intro n G hdeg
    refine ⟨n, G, id, Function.injective_id, fun _ _ h => h, fun v => ?_⟩
    have := hdeg v
    omega
  | succ r ih =>
    intro n G hdeg
    let G' := doubleStep G d
    let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
    let G'' : SimpleGraph (Fin (n + n)) := pullbackGraph e.symm G'
    have hdeg_G'' : ∀ w : Fin (n + n), d - r ≤ deg G'' w ∧ deg G'' w ≤ d := by
      intro w
      have hcard_eq : deg G'' w = deg G' (e.symm w) := by
        refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro _ _ _ _ h; exact e.symm.injective h
        · intro y hy
          exact ⟨e y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G'', pullbackGraph] using (Finset.mem_filter.mp hy).2⟩,
            by simp⟩
      rw [hcard_eq]
      cases hw : e.symm w with
      | inl u =>
        rw [deg_doubleStep_inl]
        have hu := hdeg u
        split_ifs <;> omega
      | inr u =>
        rw [deg_doubleStep_inr]
        have hu := hdeg u
        split_ifs <;> omega
    rcases ih (n + n) G'' hdeg_G'' with ⟨m, H, f, hf_inj, hf_adj, hH_reg⟩
    refine ⟨m, H, fun u => f (e (Sum.inl u)), hf_inj.comp (e.injective.comp Sum.inl_injective), ?_, hH_reg⟩
    intro u v huv
    apply hf_adj
    simp only [G'', pullbackGraph, Equiv.symm_apply_apply]
    exact huv

/-- **Theorem 3b (Exact Reduction of LAC to Regular Graphs):**
The full Linear Arboricity Conjecture holds for all finite simple graphs if and only if it holds
for all `d`-regular finite simple graphs. -/
theorem lac_iff_regular : LinearArboricityConjecture ↔ LinearArboricityRegular := by
  constructor
  · intro hLAC n d G hreg
    exact hLAC n G d (fun v => (hreg v).le)
  · intro hReg n G Δ hΔ
    rcases exists_regular_embedding Δ Δ n G (fun v => ⟨by omega, hΔ v⟩) with
      ⟨m, H, f, hf_inj, hf_adj, hH_reg⟩
    exact hasLinearForestCover_of_hom hf_inj hf_adj (hReg m Δ H hH_reg)

/-! ### Section 4: Exact Decompositions for Stars, Cycles, and Complete Graphs -/

/-- Star graph `K_{1,m}` on `Fin (m + 1)` with center `0`. -/
def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (u.1 ≠ 0 ∧ v.1 = 0)
  symm := ⟨by
    rintro u v (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨by
    rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h2 h1
    · exact h1 h2⟩

/-- **Theorem 4a (Stars `K_{1,m}`):** `la(K_{1,m}) ≤ ⌈m / 2⌉ = (m + 1) / 2`. -/
theorem star_hasLinearForestCover (m : ℕ) :
    HasLinearForestCover (starGraph m) ((m + 1) / 2) := by
  let k := (m + 1) / 2
  let F : Fin k → SimpleGraph (Fin (m + 1)) := fun i =>
    { Adj := fun u v =>
        (u.1 = 0 ∧ (v.1 = 2 * i.1 + 1 ∨ v.1 = 2 * i.1 + 2)) ∨
        (v.1 = 0 ∧ (u.1 = 2 * i.1 + 1 ∨ u.1 = 2 * i.1 + 2))
      symm := ⟨by
        rintro u v (h | h)
        · exact Or.inr h
        · exact Or.inl h⟩
      loopless := ⟨by rintro u (⟨h0, h1 | h1⟩ | ⟨h0, h1 | h1⟩) <;> omega⟩ }
  refine ⟨F, fun i => ⟨?_, ?_⟩, ?_⟩
  · -- Acyclicity: every non-zero vertex has degree ≤ 1, so no cycle of length ≥ 3 can exist!
    intro v p hp
    -- Every edge in F i has 0 as an endpoint, so every step alternates between 0 and nonzero.
    -- In a cycle of length ≥ 3, some vertex x in p.support is nonzero, and all its neighbors are 0,
    -- which contradicts a cycle having ≥ 2 distinct neighbors for every vertex!
    have hlen3 : 3 ≤ p.length := hp.three_le_length
    -- Actually, check if v = 0 or v ≠ 0: take the second edge of p!
    cases p with
    | nil => simp at hlen3
    | cons h1 q =>
      rename_i u₁
      cases q with
      | nil => simp at hlen3
      | cons h2 r =>
        rename_i u₂
        -- Either u₁ = 0 or u₁ ≠ 0.
        -- If u₁ ≠ 0, then both v = 0 and u₂ = 0 (since every edge has an endpoint = 0),
        -- contradicting v ≠ u₂ (or p.tail.Nodup since p starts with v, u₁, u₂ and length ≥ 3)!
        have hnd : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 r)).support.tail.Nodup :=
          hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
        by_cases hu1 : u₁.1 = 0
        · -- Then v.1 ≠ 0 and u₂.1 ≠ 0. Also r must have length ≥ 1, so let its first step go to u₃.
          cases r with
          | nil => simp at hlen3
          | cons h3 s =>
            rename_i u₃
            -- Edge h2 : u₁ - u₂ has u₁ = 0, so u₂ ≠ 0; edge h3 : u₂ - u₃ has u₂ ≠ 0, so u₃ = 0 = u₁!
            have hu2_ne : u₂.1 ≠ 0 := by rcases h2 with ⟨_, h | h⟩ | ⟨h, _⟩ <;> omega
            have hu3_eq : u₃.1 = 0 := by rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            have hu1_eq_u3 : u₁ = u₃ := Fin.ext (hu1.trans hu3_eq.symm)
            have hu3_in : u₃ ∈ (SimpleGraph.Walk.cons h3 s).support := by simp
            exact hnd.1 (List.mem_cons_of_mem u₂ (hu1_eq_u3 ▸ by
              cases s <;> simp_all))
        · -- u₁.1 ≠ 0, so both v.1 = 0 and u₂.1 = 0, hence v = u₂!
          have hv0 : v.1 = 0 := by rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hu20 : u₂.1 = 0 := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hvu2 : v = u₂ := Fin.ext (hv0.trans hu20.symm)
          -- Then r is a walk from u₂ = v to v of length ≥ 1, so v appears twice in tail!
          have hv_in_r : v ∈ r.support := SimpleGraph.Walk.end_mem_support r
          -- Wait: if r = nil, length = 2 < 3; if r = cons _ _, then u₂ = v appears in r.support.tail!
          cases r with
          | nil => simp at hlen3
          | cons h3 s =>
            have hnd2 := (List.nodup_cons.mp hnd.2).1
            exact hnd2 (hvu2 ▸ SimpleGraph.Walk.end_mem_support s)
  · intro v
    by_cases hv : v.1 = 0
    · have hsub : nbrs (F i) v ⊆ Finset.univ.filter (fun u : Fin (m + 1) => u.1 = 2 * i.1 + 1 ∨ u.1 = 2 * i.1 + 2) := by
        intro u hu
        have hadj : (F i).Adj v u := (mem_nbrs _ _ _).mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
        rcases hadj with ⟨_, h⟩ | ⟨_, h | h⟩ <;> omega
      have hcard2 : (Finset.univ.filter (fun u : Fin (m + 1) => u.1 = 2 * i.1 + 1 ∨ u.1 = 2 * i.1 + 2)).card ≤ 2 := by
        have hsub2 : Finset.univ.filter (fun u : Fin (m + 1) => u.1 = 2 * i.1 + 1 ∨ u.1 = 2 * i.1 + 2) ⊆
            (Finset.univ.filter (fun u : Fin (m + 1) => u.1 = 2 * i.1 + 1)) ∪
            (Finset.univ.filter (fun u : Fin (m + 1) => u.1 = 2 * i.1 + 2)) := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        have hle1 : ∀ c : ℕ, (Finset.univ.filter (fun u : Fin (m + 1) => u.1 = c)).card ≤ 1 := fun c =>
          Finset.card_le_one.mpr fun a ha b hb =>
            Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        calc _ ≤ _ := Finset.card_le_card hsub2
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add (hle1 _) (hle1 _)
      exact (Finset.card_le_card hsub).trans hcard2
    · have hsub : nbrs (F i) v ⊆ {⟨0, Nat.zero_lt_succ m⟩} := by
        intro u hu
        have hadj : (F i).Adj v u := (mem_nbrs _ _ _).mp hu
        have hu0 : u.1 = 0 := by rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        exact Finset.mem_singleton.mpr (Fin.ext hu0)
      exact (Finset.card_le_card hsub).trans (by simp)
  · intro u v huv
    rcases huv with ⟨hu0, hvne⟩ | ⟨hune, hv0⟩
    · refine ⟨⟨(v.1 - 1) / 2, by omega⟩, Or.inl ⟨hu0, ?_⟩⟩
      show v.1 = 2 * ((v.1 - 1) / 2) + 1 ∨ v.1 = 2 * ((v.1 - 1) / 2) + 2
      omega
    · refine ⟨⟨(u.1 - 1) / 2, by omega⟩, Or.inr ⟨hv0, ?_⟩⟩
      show u.1 = 2 * ((u.1 - 1) / 2) + 1 ∨ u.1 = 2 * ((u.1 - 1) / 2) + 2
      omega

/-- Standard path graph `P_n` on `Fin n` (`u.1 + 1 = v.1 ∨ v.1 + 1 = u.1`). -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨by
    rintro u v (h | h)
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨by rintro u (h | h) <;> omega⟩

/-- A walk in `pathGraph n` which starts above `c` and never visits `c` stays above `c`. -/
lemma pathGraph_walk_stay_ge {n : ℕ} (c : Fin n) {x w : Fin n} (r : (pathGraph n).Walk x w) :
    c ∉ r.support → c.1 + 1 ≤ x.1 → ∀ z ∈ r.support, c.1 + 1 ≤ z.1 := by
  induction r with
  | nil =>
    intro _ hx z hz
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact hx
  | cons h s ih =>
    intro hc hx z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc hz
    rcases hz with rfl | hz
    · exact hx
    · have hcs : c ∉ s.support := fun hm => hc (Or.inr hm)
      refine ih hcs ?_ z hz
      have hval := Fin.val_ne_of_ne
        (ne_of_mem_of_not_mem (SimpleGraph.Walk.start_mem_support s) hcs)
      rcases h with h | h <;> omega

/-- A walk in `pathGraph n` which starts below `c` and never visits `c` stays below `c`. -/
lemma pathGraph_walk_stay_le {n : ℕ} (c : Fin n) {x w : Fin n} (r : (pathGraph n).Walk x w) :
    c ∉ r.support → x.1 + 1 ≤ c.1 → ∀ z ∈ r.support, z.1 + 1 ≤ c.1 := by
  induction r with
  | nil =>
    intro _ hx z hz
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact hx
  | cons h s ih =>
    intro hc hx z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc hz
    rcases hz with rfl | hz
    · exact hx
    · have hcs : c ∉ s.support := fun hm => hc (Or.inr hm)
      refine ih hcs ?_ z hz
      have hval := Fin.val_ne_of_ne
        (ne_of_mem_of_not_mem (SimpleGraph.Walk.start_mem_support s) hcs)
      rcases h with h | h <;> omega

/-- The standard path graph `P_n` is a linear forest! -/
theorem pathGraph_isLinearForest (n : ℕ) : IsLinearForest (pathGraph n) := by
  constructor
  · -- Acyclicity: a cycle `v → u → w → ⋯ → v` has `u` strictly between `v` and `w`, and the
    -- remainder of the cycle starting at `w` can never cross `u` to get back to `v`.
    intro v p hp
    -- Now apply to the cycle `p = cons h1 r` (v -> u -> ... -> v)!
    cases p with
    | nil => exact absurd hp.three_le_length (by simp)
    | cons h1 r =>
      rename_i u
      -- Wait: `r` is a path from `u` to `v` with `r.support.Nodup`!
      -- Actually `p.support.tail = r.support` is Nodup, and `v ∈ r.support` (at the end).
      -- Drop the last edge of `r`? Even simpler: `p = cons h1 r` has `r` from `u` to `v`,
      -- and `r` has length ≥ 2, so `r = cons h2 s` (u -> w -> ... -> v), where `w ≠ v`!
      cases r with
      | nil => exact absurd hp.three_le_length (by simp)
      | cons h2 s =>
        rename_i w
        -- `r.support` is `u :: w :: ... :: v` and is Nodup, so `u ∉ (cons h2 s).support.tail`?
        -- Even better: `(cons h2 s).support` has `u` at the head, `w` next, and `v` at the end!
        have hnd_r : (SimpleGraph.Walk.cons h2 s).support.Nodup := hp.support_nodup
        -- Since `u` is adjacent to both `v` (via `h1`) and `w` (via `h2`), and `v ≠ w`:
        have hvw : v ≠ w := by
          intro heq
          subst heq
          have hnd2 := (List.nodup_cons.mp hnd_r).2
          have hv_in : v ∈ s.support := SimpleGraph.Walk.end_mem_support s
          cases s with
          | nil => exact absurd hp.three_le_length (by simp)
          | cons _ t =>
            exact (List.nodup_cons.mp hnd2).1 (SimpleGraph.Walk.end_mem_support t)
        have hstep_r : (u.1 + 1 = w.1 ∧ v.1 + 1 = u.1) ∨ (w.1 + 1 = u.1 ∧ u.1 + 1 = v.1) := by
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact Or.inl ⟨h2, h1⟩
          · exact absurd (Fin.ext (by omega : v.1 = w.1)) hvw
          · exact absurd (Fin.ext (by omega : v.1 = w.1)) hvw
          · exact Or.inr ⟨h2, h1⟩
        have hu_notin : u ∉ s.support := by
          rw [SimpleGraph.Walk.support_cons] at hnd_r
          exact (List.nodup_cons.mp hnd_r).1
        have hv_in : v ∈ s.support := SimpleGraph.Walk.end_mem_support s
        rcases hstep_r with ⟨huw, hvu⟩ | ⟨hwu, huv⟩
        · have hv_ge := pathGraph_walk_stay_ge u s hu_notin (le_of_eq huw) v hv_in
          omega
        · have hv_le := pathGraph_walk_stay_le u s hu_notin (le_of_eq hwu) v hv_in
          omega
  · intro v
    have hsub : nbrs (pathGraph n) v ⊆
        (Finset.univ.filter (fun u : Fin n => u.1 = v.1 + 1)) ∪
        (Finset.univ.filter (fun u : Fin n => u.1 + 1 = v.1)) := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    have h1 : (Finset.univ.filter (fun u : Fin n => u.1 = v.1 + 1)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb =>
        Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have h2 : (Finset.univ.filter (fun u : Fin n => u.1 + 1 = v.1)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb =>
        Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add h1 h2)

/-- Cycle graph `C_n` on `Fin n` (`n ≥ 3`): `pathGraph n` plus the closing edge `{0, n - 1}`. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
    (u.1 ≠ v.1 ∧ ((u.1 = 0 ∧ v.1 + 1 = n) ∨ (v.1 = 0 ∧ u.1 + 1 = n)))
  symm := ⟨by
    rintro u v ((h | h) | ⟨hne, h | h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨hne.symm, Or.inr h⟩
    · exact Or.inr ⟨hne.symm, Or.inl h⟩⟩
  loopless := ⟨by
    rintro u ((h | h) | ⟨hne, _⟩)
    · omega
    · omega
    · exact hne rfl⟩

/-- **Theorem 4b (Cycles `C_n`):** For every `n ≥ 3`, `la(C_n) ≤ 2 = ⌈(2 + 1) / 2⌉`. -/
theorem cycle_hasLinearForestCover (n : ℕ) (hn : 3 ≤ n) :
    HasLinearForestCover (cycleGraph n) 2 := by
  let singleEdge : SimpleGraph (Fin n) :=
    { Adj := fun u v => (u.1 = 0 ∧ v.1 + 1 = n) ∨ (v.1 = 0 ∧ u.1 + 1 = n)
      symm := ⟨by
        rintro u v (h | h)
        · exact Or.inr h
        · exact Or.inl h⟩
      loopless := ⟨by rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩ }
  have hsingle : IsLinearForest singleEdge := by
    constructor
    · intro v p hp
      have hlen3 := hp.three_le_length
      cases p with
      | nil => simp at hlen3
      | cons h1 q =>
        rename_i u₁
        cases q with
        | nil => simp at hlen3
        | cons h2 r =>
          rename_i u₂
          have hv_eq_u2 : v = u₂ := by
            rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · omega
            · exact Fin.ext (by omega)
            · exact Fin.ext (by omega)
            · omega
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
          cases r with
          | nil => simp at hlen3
          | cons _ s =>
            exact (List.nodup_cons.mp hnd.2).1 (hv_eq_u2 ▸ SimpleGraph.Walk.end_mem_support s)
    · intro v
      have hle1 : deg singleEdge v ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        have h1 : singleEdge.Adj v a := (mem_nbrs _ _ _).mp ha
        have h2 : singleEdge.Adj v b := (mem_nbrs _ _ _).mp hb
        rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Fin.ext (by omega)
        · omega
        · omega
        · exact Fin.ext (by omega)
      omega
  refine ⟨fun i => if i = 0 then pathGraph n else singleEdge, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using pathGraph_isLinearForest n
    · simpa using hsingle
  · intro u v huv
    rcases huv with hpath | ⟨_, hedge⟩
    · exact ⟨0, hpath⟩
    · exact ⟨1, hedge⟩

/-- **Theorem 5a (Complete Graphs `K_{2m}` via Walecki Zig-Zag Hamilton Path Decomposition):**
For every `m ≥ 1`, `K_{2m}` on `ZMod (2 * m)` decomposes into `m` Hamilton paths (`la(K_{2m}) = m`). -/
theorem completeGraph_even_hasLinearForestCover (m : ℕ) (hm : 1 ≤ m) :
    HasLinearForestCover (⊤ : SimpleGraph (Fin (2 * m))) m := by
  haveI : NeZero (2 * m) := ⟨by omega⟩
  -- Define the canonical zig-zag bijection `zig : Fin (2 * m) → ZMod (2 * m)`:
  -- 0 ↦ 0, 1 ↦ 1, 2 ↦ -1, 3 ↦ 2, 4 ↦ -2, ..., 2m-1 ↦ m.
  let zig : Fin (2 * m) → ZMod (2 * m) := fun t =>
    if t.1 % 2 = 0 then -((t.1 / 2 : ℕ) : ZMod (2 * m))
    else (((t.1 + 1) / 2 : ℕ) : ZMod (2 * m))
  have hzig_inj : Function.Injective zig := by
    intro a b hab
    have hval : ∀ x : Fin (2 * m), (zig x).val =
        if x.1 % 2 = 0 then (if x.1 = 0 then 0 else 2 * m - x.1 / 2)
        else (x.1 + 1) / 2 := by
      intro x
      dsimp only [zig]
      split_ifs with hev h0
      · simp [h0]
      · have hlt : x.1 / 2 < 2 * m := by omega
        have hpos : 0 < x.1 / 2 := by omega
        have hne : ((x.1 / 2 : ℕ) : ZMod (2 * m)) ≠ 0 := by
          intro h
          have hdvd := (ZMod.natCast_eq_zero_iff (x.1 / 2) (2 * m)).mp h
          have := Nat.le_of_dvd hpos hdvd
          omega
        rw [ZMod.neg_val, if_neg hne, ZMod.val_natCast_of_lt hlt]
      · exact ZMod.val_natCast_of_lt (by omega)
    have hveq : (zig a).val = (zig b).val := congrArg ZMod.val hab
    rw [hval a, hval b] at hveq
    apply Fin.ext
    split_ifs at hveq <;> omega
  -- Hence `zig` is a bijection `Fin (2 * m) ≃ ZMod (2 * m)`.
  let zigEquiv : Fin (2 * m) ≃ ZMod (2 * m) :=
    Equiv.ofBijective zig ((Fintype.bijective_iff_injective_and_card zig).mpr
      ⟨hzig_inj, by rw [Fintype.card_fin, ZMod.card]⟩)
  -- For each `i : Fin m`, define `F i` on `ZMod (2 * m)` as the image of `pathGraph (2 * m)`
  -- under `t ↦ zig t + i`.
  let φ (i : Fin m) : Fin (2 * m) ≃ ZMod (2 * m) :=
    zigEquiv.trans (Equiv.addRight (i.1 : ZMod (2 * m)))
  -- Key property: consecutive zig-zag vertices satisfy `zig t + zig (t + 1) ∈ {0, 1}` in `ZMod (2 * m)`!
  have hzig_adj : ∀ t : Fin (2 * m), ∀ hlt : t.1 + 1 < 2 * m,
      zig t + zig ⟨t.1 + 1, hlt⟩ = 0 ∨ zig t + zig ⟨t.1 + 1, hlt⟩ = 1 := by
    intro t hlt
    dsimp only [zig]
    by_cases hev : t.1 % 2 = 0
    · have hodd : (t.1 + 1) % 2 ≠ 0 := by omega
      rw [if_pos hev, if_neg hodd]
      have hdiv : (t.1 + 1 + 1) / 2 = t.1 / 2 + 1 := by omega
      rw [hdiv, Nat.cast_add, Nat.cast_one]
      exact Or.inr (by ring)
    · have hev2 : (t.1 + 1) % 2 = 0 := by omega
      rw [if_neg hev, if_pos hev2]
      have hdiv : (t.1 + 1) / 2 = (t.1 + 1) / 2 := rfl
      exact Or.inl (by ring)
  -- Conversely, EVERY distinct pair `x ≠ y` in `ZMod (2 * m)` with `x + y = 0 ∨ x + y = 1`
  -- is adjacent in `pullbackGraph zigEquiv.symm (pathGraph (2 * m))`!
  have hzig_cover : ∀ x y : ZMod (2 * m), x ≠ y → (x + y = 0 ∨ x + y = 1) →
      (pathGraph (2 * m)).Adj (zigEquiv.symm x) (zigEquiv.symm y) := by
    intro x y hne hsum
    set a := zigEquiv.symm x
    set b := zigEquiv.symm y
    have hxa : zig a = x := zigEquiv.apply_symm_apply x
    have hyb : zig b = y := zigEquiv.apply_symm_apply y
    have hab_ne : a ≠ b := fun h => hne (hxa ▸ hyb ▸ congrArg zig h)
    -- Show a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 by comparing values in ZMod (2 * m)!
    have hval_sum : ∀ u : Fin (2 * m),
        (zig u = -((u.1 / 2 : ℕ) : ZMod (2 * m)) ∧ u.1 % 2 = 0) ∨
        (zig u = (((u.1 + 1) / 2 : ℕ) : ZMod (2 * m)) ∧ u.1 % 2 = 1) := by
      intro u
      by_cases h : u.1 % 2 = 0
      · exact Or.inl ⟨by simp [zig, h], h⟩
      · exact Or.inr ⟨by simp [zig, h], by omega⟩
    have hnat_eq : ∀ p q : ℕ, p < 2 * m → q < 2 * m →
        ((p : ZMod (2 * m)) = (q : ZMod (2 * m))) → p = q := fun p q hp hq heq => by
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] at this
    rcases hval_sum a with ⟨ha_eq, ha_par⟩ | ⟨ha_eq, ha_par⟩ <;>
    rcases hval_sum b with ⟨hb_eq, hb_par⟩ | ⟨hb_eq, hb_par⟩ <;>
    rw [← hxa, ← hyb, ha_eq, hb_eq] at hsum
    · -- Both even: -(a/2) - (b/2) = 0 or 1 mod 2m, so a/2 + b/2 = 0 or 2m - 1.
      -- Since a/2 ≤ m - 1 and b/2 ≤ m - 1, a/2 + b/2 ≤ 2m - 2 < 2m - 1!
      -- And a/2 + b/2 = 0 forces a = 0 = b, contradicting a ≠ b!
      have hcast : (((a.1 / 2 + b.1 / 2 : ℕ) : ZMod (2 * m)) = 0) ∨
                   (((a.1 / 2 + b.1 / 2 + 1 : ℕ) : ZMod (2 * m)) = 0) := by
        rcases hsum with h0 | h1
        · left
          rw [Nat.cast_add]
          linear_combination -h0
        · right
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
          linear_combination -h1
      rcases hcast with h0 | h1
      · have h0' := hnat_eq (a.1 / 2 + b.1 / 2) 0 (by omega) (by omega) (by simpa using h0)
        exact absurd (Fin.ext (by omega : a.1 = b.1)) hab_ne
      · have h1' := hnat_eq (a.1 / 2 + b.1 / 2 + 1) 0 (by omega) (by omega) (by simpa using h1)
        omega
    · -- a even, b odd: -(a/2) + (b+1)/2 = 0 or 1 mod 2m!
      rcases hsum with h0 | h1
      · have heq : (((b.1 + 1) / 2 : ℕ) : ZMod (2 * m)) = ((a.1 / 2 : ℕ) : ZMod (2 * m)) := by
          linear_combination h0
        have := hnat_eq ((b.1 + 1) / 2) (a.1 / 2) (by omega) (by omega) heq
        exact Or.inr (by omega)
      · have heq : (((b.1 + 1) / 2 : ℕ) : ZMod (2 * m)) = ((a.1 / 2 + 1 : ℕ) : ZMod (2 * m)) := by
          rw [Nat.cast_add (R := ZMod (2 * m)) _ 1, Nat.cast_one]
          linear_combination h1
        have := hnat_eq ((b.1 + 1) / 2) (a.1 / 2 + 1) (by omega) (by omega) heq
        exact Or.inl (by omega)
    · -- a odd, b even: (a+1)/2 - (b/2) = 0 or 1 mod 2m!
      rcases hsum with h0 | h1
      · have heq : (((a.1 + 1) / 2 : ℕ) : ZMod (2 * m)) = ((b.1 / 2 : ℕ) : ZMod (2 * m)) := by
          linear_combination h0
        have := hnat_eq ((a.1 + 1) / 2) (b.1 / 2) (by omega) (by omega) heq
        exact Or.inl (by omega)
      · have heq : (((a.1 + 1) / 2 : ℕ) : ZMod (2 * m)) = ((b.1 / 2 + 1 : ℕ) : ZMod (2 * m)) := by
          rw [Nat.cast_add (R := ZMod (2 * m)) _ 1, Nat.cast_one]
          linear_combination h1
        have := hnat_eq ((a.1 + 1) / 2) (b.1 / 2 + 1) (by omega) (by omega) heq
        exact Or.inr (by omega)
    · -- Both odd: (a+1)/2 + (b+1)/2 = 0 or 1 mod 2m!
      -- Since 1 ≤ (a+1)/2 ≤ m and 1 ≤ (b+1)/2 ≤ m, their sum is in [2, 2m]!
      -- Sum = 0 mod 2m forces sum = 2m, so (a+1)/2 = m and (b+1)/2 = m, so a = 2m-1 = b, contradiction!
      -- Sum = 1 mod 2m is impossible since 2 ≤ sum ≤ 2m!
      rcases hsum with h0 | h1
      · have hcast : (((a.1 + 1) / 2 + (b.1 + 1) / 2 : ℕ) : ZMod (2 * m)) = 0 := by
          rw [Nat.cast_add]
          linear_combination h0
        have hdvd := (ZMod.natCast_eq_zero_iff _ (2 * m)).mp hcast
        have hle := Nat.le_of_dvd (by omega) hdvd
        exact absurd (Fin.ext (by omega : a.1 = b.1)) hab_ne
      · have hcast : (((a.1 + 1) / 2 + (b.1 + 1) / 2 - 1 : ℕ) : ZMod (2 * m)) = 0 := by
          have hge1 : 1 ≤ (a.1 + 1) / 2 + (b.1 + 1) / 2 := by omega
          rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]
          linear_combination h1
        have hdvd := (ZMod.natCast_eq_zero_iff _ (2 * m)).mp hcast
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
  -- Now transport the `m` Hamilton paths on `ZMod (2 * m)` back to `Fin (2 * m)` via `finEquiv`.
  let eFin : Fin (2 * m) ≃ ZMod (2 * m) := ZMod.finEquiv (2 * m)
  refine ⟨fun i => pullbackGraph (fun u => (φ i).symm (eFin u)) (pathGraph (2 * m)), ?_, ?_⟩
  · intro i
    exact isLinearForest_pullback ((φ i).symm.injective.comp eFin.injective)
      (pathGraph_isLinearForest (2 * m))
  · intro u v huv
    have hne : eFin u ≠ eFin v := fun h => huv (eFin.injective h)
    let s : ZMod (2 * m) := eFin u + eFin v
    let idx : Fin m := ⟨s.val / 2, by have := ZMod.val_lt s; omega⟩
    refine ⟨idx, ?_⟩
    have hshift : (eFin u - (idx.1 : ZMod (2 * m))) + (eFin v - (idx.1 : ZMod (2 * m))) = 0 ∨
                  (eFin u - (idx.1 : ZMod (2 * m))) + (eFin v - (idx.1 : ZMod (2 * m))) = 1 := by
      have hs_eq : s = ((s.val : ℕ) : ZMod (2 * m)) := (ZMod.natCast_zmod_val s).symm
      by_cases hev : s.val % 2 = 0
      · left
        have h2 : s.val = 2 * idx.1 := by
          show s.val = 2 * (s.val / 2)
          omega
        have hs2 : s = 2 * (idx.1 : ZMod (2 * m)) := by
          rw [hs_eq, h2, Nat.cast_mul, Nat.cast_ofNat]
        linear_combination hs2
      · right
        have h2 : s.val = 2 * idx.1 + 1 := by
          show s.val = 2 * (s.val / 2) + 1
          omega
        have hs2 : s = 2 * (idx.1 : ZMod (2 * m)) + 1 := by
          rw [hs_eq, h2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linear_combination hs2
    have hne' : eFin u - (idx.1 : ZMod (2 * m)) ≠ eFin v - (idx.1 : ZMod (2 * m)) := by
      intro h; exact hne (sub_left_inj.mp h)
    simpa [pullbackGraph, φ, Equiv.symm_trans_apply, Equiv.addRight_symm_apply, sub_eq_add_neg]
      using hzig_cover _ _ hne' hshift

/-- **Theorem 5b (Complete Graphs `K_{2m - 1}`):**
For every `m ≥ 1`, `K_{2m - 1}` admits a cover by `m = ⌈((2m - 2) + 1) / 2⌉` linear forests. -/
theorem completeGraph_odd_hasLinearForestCover (m : ℕ) (hm : 1 ≤ m) :
    HasLinearForestCover (⊤ : SimpleGraph (Fin (2 * m - 1))) m := by
  let emb : Fin (2 * m - 1) → Fin (2 * m) := fun u => ⟨u.1, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    have hval : (emb a).1 = (emb b).1 := congrArg Fin.val h
    exact Fin.ext hval
  have hadj : ∀ u v, (⊤ : SimpleGraph (Fin (2 * m - 1))).Adj u v →
      (⊤ : SimpleGraph (Fin (2 * m))).Adj (emb u) (emb v) := fun u v h =>
    (SimpleGraph.top_adj _ _).mpr fun heq => h.ne (hemb_inj heq)
  exact hasLinearForestCover_of_hom hemb_inj hadj (completeGraph_even_hasLinearForestCover m hm)

end MATH10242
