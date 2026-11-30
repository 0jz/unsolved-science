import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open Finset

namespace PGadget

abbrev Edges := Finset (ℕ × ℕ)

def supports (D S P : Finset ℕ) (E : Edges) : Prop :=
  ∀ e ∈ E, e.1 ∈ D ∧ e.2 ∈ S ∪ P

def robust (D S P : Finset ℕ) (E : Edges) : Prop :=
  ∀ Q : Finset ℕ, Q ⊆ P → Q.card ≤ 2 →
    ∃ f : ℕ → ℕ, Set.InjOn f ↑D ∧
      ∀ v ∈ D, f v ∈ (S ∪ P) \ Q ∧ (v, f v) ∈ E

def nb (E : Edges) (u : ℕ) : Finset ℕ :=
  ((E.filter fun e => e.1 = u).image Prod.snd)

lemma mem_nb {u x : ℕ} {E : Edges} : x ∈ nb E u ↔ (u,x) ∈ E := by
  simp [nb, Finset.mem_image]

noncomputable def redirect (E : Edges) (u s x : ℕ) : Edges :=
  (E.filter fun e => e.1 ≠ u).image
    (fun e => if e.2 = s then (e.1,x) else e)

lemma redirect_card (E : Edges) (u s x : ℕ) :
    (redirect E u s x).card ≤ E.card :=
  (Finset.card_image_le).trans (Finset.card_filter_le _ _)

lemma redirect_support (D S P : Finset ℕ) (E : Edges) {u s x : ℕ}
    (h : supports D S P E) (hx : x ∈ S.erase s ∪ P) :
    supports (D.erase u) (S.erase s) P (redirect E u s x) := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨haE, hau⟩ := Finset.mem_filter.mp ha
  obtain ⟨haD, haSP⟩ := h a haE
  split_ifs with hxs
  · exact ⟨Finset.mem_erase.mpr ⟨hau, haD⟩, hx⟩
  · refine ⟨Finset.mem_erase.mpr ⟨hau, haD⟩, ?_⟩
    rcases Finset.mem_union.mp haSP with hS | hP
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxs,hS⟩)
    · exact Finset.mem_union_right _ hP

lemma redirect_robust (D S P : Finset ℕ) (E : Edges) {u s x : ℕ}
    (h : robust D S P E) (hu : u ∈ D) (hx : x ∈ S.erase s ∪ P)
    (hux : ∀ w ∈ nb E u, w = s ∨ w = x) :
    robust (D.erase u) (S.erase s) P (redirect E u s x) := by
  intro Q hQP hQ
  obtain ⟨f, hfinj, hf⟩ := h Q hQP hQ
  let g : ℕ → ℕ := fun v => if f v = s then x else f v
  have hxQ : (∃ v ∈ D.erase u, f v = s) → x ∉ Q := by
    rintro ⟨v,hv,hvs⟩
    obtain ⟨hvu,hvD⟩ := Finset.mem_erase.mp hv
    have hne : f u ≠ s := by
      intro hus
      have h := hfinj hvD hu (hvs.trans hus.symm)
      exact hvu h
    have hfu := hux (f u) (mem_nb.mpr (hf u hu).2)
    have huf : f u = x := hfu.resolve_left hne
    exact huf ▸ (Finset.mem_sdiff.mp (hf u hu).1).2
  refine ⟨g, ?_, ?_⟩
  · intro a ha b hb hg
    obtain ⟨hau,haD⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbu,hbD⟩ := Finset.mem_erase.mp hb
    change (if f a = s then x else f a) = (if f b = s then x else f b) at hg
    by_cases hac : f a = s <;> by_cases hbc : f b = s
    · exact hfinj haD hbD (hac.trans hbc.symm)
    · simp [hac, hbc] at hg
      have hus : f u ≠ s := by
        intro hfus
        exact hau (hfinj haD hu (hac.trans hfus.symm))
      have hufx := (hux (f u) (mem_nb.mpr (hf u hu).2)).resolve_left hus
      exact (hbu (hfinj hbD hu (hg.symm.trans hufx.symm))).elim
    · simp [hac, hbc] at hg
      have hus : f u ≠ s := by
        intro hfus
        exact hbu (hfinj hbD hu (hbc.trans hfus.symm))
      have hufx := (hux (f u) (mem_nb.mpr (hf u hu).2)).resolve_left hus
      exact (hau (hfinj haD hu (hg.trans hufx.symm))).elim
    · simp [hac, hbc] at hg
      exact hfinj haD hbD hg
  · intro v hv
    obtain ⟨hvu,hvD⟩ := Finset.mem_erase.mp hv
    obtain ⟨hfside, hfedge⟩ := hf v hvD
    refine ⟨?_, ?_⟩
    · dsimp [g]
      split_ifs with hvs
      · exact Finset.mem_sdiff.mpr ⟨hx, hxQ ⟨v,hv,hvs⟩⟩
      · obtain ⟨hside, hnot⟩ := Finset.mem_sdiff.mp hfside
        refine Finset.mem_sdiff.mpr ⟨?_, hnot⟩
        rcases Finset.mem_union.mp hside with hS | hP
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvs,hS⟩)
        · exact Finset.mem_union_right _ hP
    · apply Finset.mem_image.mpr
      exact ⟨(v,f v), Finset.mem_filter.mpr ⟨hfedge,hvu⟩, by dsimp [g]; split_ifs <;> rfl⟩


lemma large_degree_lower (D S P : Finset ℕ) (E : Edges)
    (hSupport : supports D S P E)
    (hDegree : ∀ u ∈ D, 3 ≤ (nb E u).card) : 3 * D.card ≤ E.card := by
  let fiber (u : ℕ) := E.filter (fun e => e.1 = u)
  have hD : (↑D : Set ℕ).PairwiseDisjoint fiber := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e hea heb
    apply hab
    exact (Finset.mem_filter.mp hea).2.symm.trans (Finset.mem_filter.mp heb).2
  have hE : D.biUnion fiber = E := by
    ext e
    constructor
    · intro h
      obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp he).1
    · intro he
      exact Finset.mem_biUnion.mpr ⟨e.1, (hSupport e he).1, by simp [fiber, he]⟩
  conv_rhs => rw [←hE, Finset.card_biUnion hD]
  calc
    3 * D.card = ∑ _u ∈ D, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ u ∈ D, (fiber u).card := by
      apply Finset.sum_le_sum
      intro u hu
      exact (hDegree u hu).trans Finset.card_image_le

lemma good_redirect (D S P : Finset ℕ) (E : Edges) (u : ℕ)
    (hu : u ∈ D) (hp : P.Nonempty) (hSupport : supports D S P E)
    (hRob : robust D S P E) (hLow : (nb E u).card ≤ 2) :
    ∃ s ∈ S, ∃ x ∈ S.erase s ∪ P, ∀ w ∈ nb E u, w = s ∨ w = x := by
  let Q := nb E u ∩ P
  have hQP : Q ⊆ P := Finset.inter_subset_right
  have hQ : Q.card ≤ 2 := (Finset.card_le_card (Finset.inter_subset_left : Q ⊆ nb E u)).trans hLow
  obtain ⟨f, hfinj, hf⟩ := hRob Q hQP hQ
  let s := f u
  have hsN : s ∈ nb E u := mem_nb.mpr (hf u hu).2
  have hsSide := Finset.mem_sdiff.mp (hf u hu).1
  have hsS : s ∈ S := by
    rcases Finset.mem_union.mp hsSide.1 with h | h
    · exact h
    · exact (hsSide.2 (Finset.mem_inter.mpr ⟨hsN,h⟩)).elim
  refine ⟨s, hsS, ?_⟩
  by_cases hRest : ((nb E u).erase s).Nonempty
  · obtain ⟨x,hx⟩ := hRest
    have hne := (Finset.mem_erase.mp hx).1
    have hxSide := (hSupport (u,x) (mem_nb.mp (Finset.mem_erase.mp hx).2)).2
    have hxS : x ∈ S.erase s ∪ P := by
      rcases Finset.mem_union.mp hxSide with h | h
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, h⟩)
      · exact Finset.mem_union_right _ h
    refine ⟨x,hxS,?_⟩
    intro w hw
    by_cases hws : w = s
    · exact Or.inl hws
    · have hc : ((nb E u).erase s).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hsN]
        omega
      exact Or.inr (Finset.card_le_one.mp hc w (Finset.mem_erase.mpr ⟨hws,hw⟩) x hx)
  · obtain ⟨x,hx⟩ := hp
    refine ⟨x, Finset.mem_union_right _ hx, ?_⟩
    intro w hw
    apply Or.inl
    by_contra hws
    exact hRest ⟨w, Finset.mem_erase.mpr ⟨hws,hw⟩⟩

theorem robust_edge_lower_bound (D S P : Finset ℕ) (E : Edges)
    (hp : P.Nonempty) (hSupport : supports D S P E)
    (hRob : robust D S P E) : 3 * (D.card - S.card) ≤ E.card := by
  classical
  induction D using Finset.strongInductionOn generalizing S E with
  | _ D ih =>
    by_cases hDegree : ∀ u ∈ D, 3 ≤ (nb E u).card
    · have hLarge := large_degree_lower D S P E hSupport hDegree
      omega
    · push Not at hDegree
      obtain ⟨u,hu,hLow⟩ := hDegree
      obtain ⟨s,hs,x,hx,hr⟩ :=
        good_redirect D S P E u hu hp hSupport hRob (by omega)
      have hIn := Finset.erase_ssubset hu
      have hBound := ih (D.erase u) hIn (S.erase s) (redirect E u s x)
        (redirect_support D S P E hSupport hx)
        (redirect_robust D S P E hRob hu hx hr)
      have hEdges := redirect_card E u s x
      rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hs] at hBound
      have hd := Finset.card_pos.mpr ⟨u,hu⟩
      have hs' := Finset.card_pos.mpr ⟨s,hs⟩
      omega

#print axioms robust_edge_lower_bound

end PGadget
