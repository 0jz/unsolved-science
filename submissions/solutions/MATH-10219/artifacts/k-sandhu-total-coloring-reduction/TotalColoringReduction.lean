import Mathlib

namespace TotalColoringReduction

structure TotalColoring {V : Type*} (G : SimpleGraph V) (α : Type*) where
  vc : V → α
  ec : G.edgeSet → α
  adj_ne : ∀ {u v : V}, G.Adj u v → vc u ≠ vc v
  inc_ne : ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → vc v ≠ ec e
  edge_ne : ∀ (e₁ e₂ : G.edgeSet), e₁ ≠ e₂ →
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → ec e₁ ≠ ec e₂

structure EdgeColoring {V : Type*} (G : SimpleGraph V) (α : Type*) where
  ec : G.edgeSet → α
  edge_ne : ∀ (e₁ e₂ : G.edgeSet), e₁ ≠ e₂ →
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → ec e₁ ≠ ec e₂

def TotalColoring.ofLE {V α : Type*} {H G : SimpleGraph V}
    (h : H ≤ G) (c : TotalColoring G α) : TotalColoring H α where
  vc := c.vc
  ec := fun e => c.ec ⟨e.1, SimpleGraph.edgeSet_mono h e.2⟩
  adj_ne := fun hab => c.adj_ne (h hab)
  inc_ne := fun e v hv => c.inc_ne _ v hv
  edge_ne := by
    intro e₁ e₂ hne hv
    apply c.edge_ne _ _ ?_ hv
    intro heq
    apply hne
    exact Subtype.ext (congrArg (fun x : G.edgeSet => x.val) heq)

def TotalColoring.ofVertexAndEdge {V α β : Type*} {G : SimpleGraph V}
    (cv : G.Coloring α) (ce : EdgeColoring G β) : TotalColoring G (α ⊕ β) where
  vc := fun v => Sum.inl (cv v)
  ec := fun e => Sum.inr (ce.ec e)
  adj_ne := by
    intro u v huv heq
    exact cv.valid huv (Sum.inl.inj heq)
  inc_ne := by intros; exact Sum.inl_ne_inr
  edge_ne := by
    intro e₁ e₂ hne hv heq
    exact ce.edge_ne e₁ e₂ hne hv (Sum.inr.inj heq)


theorem totalColoring_card_ge_deg_add_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : TotalColoring G (Fin k)) (v : V) : G.degree v + 1 ≤ k := by
  classical
  let edge : G.neighborSet v → G.edgeSet := fun w => ⟨s(v, w.1), by exact w.2⟩
  let f : (G.neighborSet v ⊕ Unit) → Fin k := Sum.elim (fun w => c.ec (edge w)) (fun _ => c.vc v)
  have hinj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        congr 1
        apply Subtype.ext
        by_contra hxy
        have he : edge x ≠ edge y := by
          intro h
          have hh := congrArg (fun e : G.edgeSet => (e : Sym2 V)) h
          have : x.1 = y.1 := by
            have hh' : x.1 = y.1 ∨ v = y.1 ∧ x.1 = v := by simpa [edge] using hh
            rcases hh' with h | ⟨_, h⟩
            · exact h
            · exact False.elim (G.ne_of_adj x.2 h.symm)
          exact hxy this
        exact c.edge_ne _ _ he ⟨v, by simp [edge], by simp [edge]⟩ hab
      | inr y =>
        exact False.elim ((c.inc_ne (edge x) v (by simp [edge])) hab.symm)
    | inr x =>
      cases b with
      | inl y => exact False.elim ((c.inc_ne (edge y) v (by simp [edge])) hab)
      | inr y => congr
  have h := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] using h

theorem totalColoring_card_ge_maxDegree_add_one {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : TotalColoring G (Fin k)) : G.maxDegree + 1 ≤ k := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv]
  exact totalColoring_card_ge_deg_add_one c v

noncomputable def completeGraph_odd_totalColoring (m : ℕ) :
    TotalColoring (⊤ : SimpleGraph (ZMod (2 * m + 1))) (ZMod (2 * m + 1)) := by
  let N := 2 * m + 1
  have hunit : IsUnit (2 : ZMod N) := by
    apply (ZMod.isUnit_iff_coprime 2 N).2
    dsimp [N]
    exact (Nat.coprime_mul_left_add_right 2 1 m).2 (Nat.coprime_one_right 2)
  refine { vc := fun v => 2 * v
           ec := fun e => Sym2.lift ⟨fun u v => u + v, fun u v => add_comm u v⟩ e.1
           adj_ne := ?_
           inc_ne := ?_
           edge_ne := ?_ }
  · intro u v huv heq
    exact huv (hunit.mul_left_cancel heq)
  · intro ⟨e, he⟩ v hv
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
      simp only [Sym2.mem_iff] at hv
      simp only [Sym2.lift_mk]
      rcases hv with rfl | rfl
      · intro h; apply he; linear_combination h
      · intro h; apply he; linear_combination -h
  · intro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hne hv
    induction e₁ using Sym2.inductionOn with
    | _ a b =>
      induction e₂ using Sym2.inductionOn with
      | _ c d =>
        simp only [Sym2.mem_iff] at hv
        simp only [Sym2.lift_mk]
        intro heq
        apply hne
        apply Subtype.ext
        rcases hv with ⟨v, hv₁, hv₂⟩
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;>
          simp_all [Sym2.eq_iff, add_comm]

def TotalColoring.pullback {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f)
    (ha : ∀ {u v}, G.Adj u v → H.Adj (f u) (f v))
    (c : TotalColoring H α) : TotalColoring G α := by
  let edge : G.edgeSet → H.edgeSet := fun e => ⟨Sym2.map f e.1, by
    obtain ⟨s, hs⟩ := e
    induction s using Sym2.inductionOn with
    | _ u v => exact ha hs⟩
  refine { vc := c.vc ∘ f, ec := fun e => c.ec (edge e),
           adj_ne := fun h => c.adj_ne (ha h), inc_ne := ?_, edge_ne := ?_ }
  · intro e v hv
    apply c.inc_ne (edge e) (f v)
    exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    apply c.edge_ne _ _ ?_ ⟨f v, Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩,
      Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩⟩
    intro he
    apply hne
    apply Subtype.ext
    apply Sym2.map.injective hf
    exact congrArg (fun e : H.edgeSet => e.val) he

def TotalColoring.mapEquiv {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : TotalColoring H α) : TotalColoring G α :=
  c.pullback e e.injective (fun h => e.map_rel_iff.mpr h)

noncomputable def completeGraph_even_totalColoring (m : ℕ) :
    TotalColoring (⊤ : SimpleGraph (Fin (2 * m))) (ZMod (2 * m + 1)) := by
  let f : Fin (2 * m) → ZMod (2 * m + 1) := fun i => (i.val : ZMod (2 * m + 1))
  have hf : Function.Injective f := by
    intro a b h
    apply Fin.ext
    have h' := congrArg ZMod.val h
    simpa [f, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : a.val < 2 * m + 1),
      Nat.mod_eq_of_lt (by omega : b.val < 2 * m + 1)] using h'
  exact (completeGraph_odd_totalColoring m).pullback f hf (by
    intro u v huv
    exact fun heq => huv (hf heq))

def TotalColoring.mapColors {V α β : Type*} {G : SimpleGraph V}
    (c : TotalColoring G α) (f : α → β) (hf : Function.Injective f) :
    TotalColoring G β where
  vc := f ∘ c.vc
  ec := f ∘ c.ec
  adj_ne := fun h he => c.adj_ne h (hf he)
  inc_ne := fun e v hv he => c.inc_ne e v hv (hf he)
  edge_ne := fun e₁ e₂ hne hv he => c.edge_ne e₁ e₂ hne hv (hf he)

noncomputable def bipartite_totalColoring_of_edgeColoring {V : Type*}
    {G : SimpleGraph V} {d : ℕ} (cv : G.Coloring (Fin 2))
    (ce : EdgeColoring G (Fin d)) : TotalColoring G (Fin (d + 2)) := by
  let e : (Fin 2 ⊕ Fin d) ≃ Fin (d + 2) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 d)))
  exact (TotalColoring.ofVertexAndEdge cv ce).mapColors e e.injective

noncomputable def TotalColoring.disjointUnion {V W α : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (c : TotalColoring G α) (d : TotalColoring H α) : TotalColoring (G.sum H) α := by
  let equiv := SimpleGraph.edgeSetSumEquiv (G := G) (H := H)
  have hl (a : G.edgeSet) : ((equiv.symm (Sum.inl a) : (G.sum H).edgeSet) : Sym2 (V ⊕ W)) = Sym2.map Sum.inl a := by
    rcases a with ⟨⟨u, v⟩, h⟩
    rfl
  have hr (a : H.edgeSet) : ((equiv.symm (Sum.inr a) : (G.sum H).edgeSet) : Sym2 (V ⊕ W)) = Sym2.map Sum.inr a := by
    rcases a with ⟨⟨u, v⟩, h⟩
    rfl
  refine { vc := Sum.elim c.vc d.vc,
           ec := fun e => Sum.elim c.ec d.ec (equiv e),
           adj_ne := ?_, inc_ne := ?_, edge_ne := ?_ }
  · intro u v h
    cases u <;> cases v <;> simp_all [SimpleGraph.sum_adj, c.adj_ne, d.adj_ne]
  · intro e v hv
    obtain ⟨a, rfl⟩ := equiv.symm.surjective e
    cases a with
    | inl a =>
      rw [hl, Sym2.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      simpa using c.inc_ne a x hx
    | inr a =>
      rw [hr, Sym2.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      simpa using d.inc_ne a x hx
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    obtain ⟨a, rfl⟩ := equiv.symm.surjective e₁
    obtain ⟨b, rfl⟩ := equiv.symm.surjective e₂
    cases a with
    | inl a =>
      rw [hl, Sym2.mem_map] at hv₁
      obtain ⟨x, hx, rfl⟩ := hv₁
      cases b with
      | inl b =>
        rw [hl, Sym2.mem_map] at hv₂
        obtain ⟨y, hy, hxy⟩ := hv₂
        cases Sum.inl.inj hxy
        simp only [Equiv.apply_symm_apply, Sum.elim_inl]
        apply c.edge_ne a b ?_ ⟨x, hx, hy⟩
        intro hab; apply hne; cases hab; rfl
      | inr b =>
        rw [hr, Sym2.mem_map] at hv₂
        obtain ⟨y, hy, he⟩ := hv₂
        cases he
    | inr a =>
      rw [hr, Sym2.mem_map] at hv₁
      obtain ⟨x, hx, rfl⟩ := hv₁
      cases b with
      | inl b =>
        rw [hl, Sym2.mem_map] at hv₂
        obtain ⟨y, hy, he⟩ := hv₂
        cases he
      | inr b =>
        rw [hr, Sym2.mem_map] at hv₂
        obtain ⟨y, hy, hxy⟩ := hv₂
        cases Sum.inr.inj hxy
        simp only [Equiv.apply_symm_apply, Sum.elim_inr]
        apply d.edge_ne a b ?_ ⟨x, hx, hy⟩
        intro hab; apply hne; cases hab; rfl

/-- Type-2 necessity for even complete graphs `K_{2m}` (`m ≥ 1`):
    no proper total `2m`-coloring of `K_{2m}` exists, proving `χ''(K_{2m}) = 2m + 1 = Δ + 2`. -/
theorem completeGraph_even_no_n_coloring (m : ℕ) (hm : 1 ≤ m) :
    IsEmpty (TotalColoring (⊤ : SimpleGraph (Fin (2 * m))) (Fin (2 * m))) := by
  classical
  refine ⟨fun c => ?_⟩
  let V := Fin (2 * m)
  let G : SimpleGraph V := ⊤
  have hvc_inj : Function.Injective c.vc := by
    intro u v huv
    by_contra hne
    exact c.adj_ne hne huv
  have hvc_surj : Function.Surjective c.vc := Finite.injective_iff_surjective.mp hvc_inj
  -- Each color class of edges is a matching missing the unique vertex of that color,
  -- hence has at most `m - 1` edges.
  have hcol_bound : ∀ col : V,
      (Finset.univ.filter (fun e : G.edgeSet => c.ec e = col)).card ≤ m - 1 := by
    intro col
    obtain ⟨v₀, hv₀⟩ := hvc_surj col
    let E : Finset G.edgeSet := Finset.univ.filter (fun e : G.edgeSet => c.ec e = col)
    let S : G.edgeSet → Finset V := fun e => Finset.univ.filter (fun v : V => v ∈ (e : Sym2 V))
    have hS_card : ∀ e : G.edgeSet, (S e).card = 2 := by
      intro e
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u w =>
        have huw : u ≠ w := he
        have hEq : S ⟨s(u, w), he⟩ = {u, w} := by
          ext x
          simp [S, Sym2.mem_iff]
        rw [hEq, Finset.card_pair huw]
    have hdisj : Set.PairwiseDisjoint (E : Set G.edgeSet) S := by
      intro e₁ he₁ e₂ he₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [E, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact c.edge_ne e₁ e₂ hne ⟨v, hv₁, hv₂⟩ (he₁.trans he₂.symm)
    have hsub : E.biUnion S ⊆ Finset.univ.erase v₀ := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨e, he, hve⟩ := hv
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hve
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ v⟩
      intro hv_eq
      subst hv_eq
      exact c.inc_ne e v hve (hv₀.trans he.symm)
    have hcard_le : (E.biUnion S).card ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hcard_le
    have hsum : ∑ e ∈ E, (S e).card = 2 * E.card := by
      rw [Finset.sum_congr rfl (fun e _ => hS_card e), Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at hcard_le
    change E.card ≤ m - 1
    omega
  -- Sum over all `2 * m` colors: `|E(K_{2m})| ≤ 2 * m * (m - 1)`.
  have hedge_upper : Fintype.card G.edgeSet ≤ 2 * m * (m - 1) := by
    have hpart : Fintype.card G.edgeSet =
        ∑ col : V, (Finset.univ.filter (fun e : G.edgeSet => c.ec e = col)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := c.ec) (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    calc ∑ col : V, (Finset.univ.filter (fun e : G.edgeSet => c.ec e = col)).card
        ≤ ∑ _col : V, (m - 1) := Finset.sum_le_sum (fun col _ => hcol_bound col)
      _ = 2 * m * (m - 1) := by simp [V]
  -- Lower bound: ordered pairs `(u, v)` with `u ≠ v` map `≤ 2`-to-1 onto `G.edgeSet`.
  let P : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)
  have hP_card : P.card = 2 * m * (2 * m - 1) := by
    have hdiag : (Finset.univ.filter (fun p : V × V => p.1 = p.2)).card = 2 * m := by
      have : Finset.univ.filter (fun p : V × V => p.1 = p.2) =
          Finset.univ.image (fun v : V => (v, v)) := by
        ext ⟨u, v⟩
        simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      simp [V]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (V × V)))
      (p := fun p : V × V => p.1 = p.2)
    have huniv : (Finset.univ : Finset (V × V)).card = 2 * m * (2 * m) := by simp [V]
    have hP_eq : P = Finset.univ.filter (fun p : V × V => ¬ p.1 = p.2) := rfl
    rw [← hP_eq, hdiag, huniv] at htot
    zify [show 1 ≤ 2 * m by omega] at htot ⊢
    linarith
  have hP_le : P.card ≤ 2 * Fintype.card G.edgeSet := by
    let f : V × V → Option G.edgeSet := fun p =>
      if h : p.1 ≠ p.2 then some ⟨s(p.1, p.2), h⟩ else none
    have hfib : ∀ e ∈ (Finset.univ : Finset G.edgeSet),
        (P.filter (fun p => f p = some e)).card ≤ 2 := by
      intro e _
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u w =>
        have hsub : P.filter (fun p => f p = some ⟨s(u, w), he⟩) ⊆ {(u, w), (w, u)} := by
          intro p hp
          simp only [P, f, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨hne, hfe⟩
          rw [dif_pos hne] at hfe
          have hs : s(p.1, p.2) = s(u, w) := by
            have := Option.some.inj hfe
            exact congrArg Subtype.val this
          rw [Sym2.eq_iff] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact Prod.ext h1 h2
          · right; exact Prod.ext h1 h2
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hsum_P : P.card = ∑ e : G.edgeSet, (P.filter (fun p => f p = some e)).card := by
      have hmaps : ∀ p ∈ P, f p ∈ (Finset.univ : Finset G.edgeSet).image some := by
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_image]
        exact ⟨⟨s(p.1, p.2), hp⟩, Finset.mem_univ _, by simp [f, hp]⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    rw [hsum_P]
    calc ∑ e : G.edgeSet, (P.filter (fun p => f p = some e)).card
        ≤ ∑ _e : G.edgeSet, 2 := Finset.sum_le_sum (fun e he => hfib e he)
      _ = 2 * Fintype.card G.edgeSet := by simp [mul_comm]
  have hcontra : 2 * m * (2 * m - 1) ≤ 2 * (2 * m * (m - 1)) := by omega
  have hm2 : 2 * m - 1 + 1 = 2 * m := by omega
  have hsub : 2 * m * (2 * m - 1) = 4 * m * m - 2 * m := by
    zify [show 1 ≤ 2 * m by omega, show 2 * m ≤ 4 * m * m by nlinarith]
    ring
  have hsub2 : 2 * (2 * m * (m - 1)) = 4 * m * m - 4 * m := by
    zify [hm, show 4 * m ≤ 4 * m * m by nlinarith]
    ring
  rw [hsub, hsub2] at hcontra
  have hle : 4 * m ≤ 4 * m * m := by nlinarith
  omega

end TotalColoringReduction



