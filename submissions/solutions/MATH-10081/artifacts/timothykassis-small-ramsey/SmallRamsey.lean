import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace SmallRamsey
open SimpleGraph Finset

/-- A graph avoiding both prescribed monochromatic cliques. -/
def Avoids {V : Type} (G : SimpleGraph V) (r s : ℕ) :=
  G.CliqueFree r ∧ Gᶜ.CliqueFree s

def Upper (r s n : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), Avoids G r s → Fintype.card V < n

private theorem swap {V : Type} {G : SimpleGraph V} {r s} (h : Avoids G r s) :
    Avoids Gᶜ s r := ⟨h.2, by simpa using h.1⟩

private theorem two (k : ℕ) : Upper 2 k k := by
  classical
  intro V _ G h
  obtain ⟨hg, hc⟩ := h
  obtain rfl := cliqueFree_two.mp hg
  by_contra! hk
  obtain ⟨t, _, ht⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hk)
  apply hc t
  exact ⟨fun _ _ _ _ hab => ⟨hab, by simp⟩, ht⟩

private theorem complInduce {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext a b
  simp [compl_adj, Subtype.ext_iff]

private theorem neighborBound {r s n} (u : Upper r s n) {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : Avoids G (r+1) s) (v : V) :
    G.degree v < n := by
  classical
  let S := G.neighborSet v
  have hc : G.CliqueFreeOn Set.univ (r+1) := h.1.cliqueFreeOn
  have hn : G.CliqueFreeOn S r := by simpa [S] using CliqueFreeOn.of_succ G hc (Set.mem_univ v)
  have hb : Avoids (G.induce S) r s :=
    ⟨(cliqueFree_induce_iff ..).2 hn, by rw [complInduce, cliqueFree_induce_iff]; exact h.2.cliqueFreeOn⟩
  rw [← card_neighborSet_eq_degree]
  exact u (G.induce S) hb

private theorem step {r s a b} (ha : Upper r (s+1) a) (hb : Upper s (r+1) b)
    (hp : 0 < a+b) : Upper (r+1) (s+1) (a+b) := by
  classical
  intro V _ G h
  cases isEmpty_or_nonempty V with
  | inl => simpa using hp
  | inr hv =>
    obtain ⟨v⟩ := hv
    have h₁ := neighborBound ha G h v
    have h₂ := neighborBound hb Gᶜ (swap h) v
    rw [degree_compl] at h₂
    omega

theorem upper33 : Upper 3 3 6 := step (two 3) (two 3) (by decide)

theorem upper34 : Upper 3 4 9 := by
  classical
  intro V _ G h
  by_contra! h₉
  have d (v : V) : G.degree v = 3 := by
    have h₁ := neighborBound (two 4) G h v
    have h₂ := neighborBound upper33 Gᶜ (swap h) v
    rw [degree_compl] at h₂
    omega
  have h₁₀ := step (two 4) upper33 (by decide) G h
  have he := G.even_card_odd_degree_vertices
  simp [d, show Odd 3 by decide] at he
  obtain ⟨k, hk⟩ := he
  omega

theorem upper35 : Upper 3 5 14 :=
  step (two 5) (fun G h => upper34 Gᶜ (swap h)) (by decide)

/-- Undirected cyclic steps of lengths 1 and k. Setting k = 1 gives a cycle. -/
def cyclic (n k : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val ∨
    (a.val + k) % n = b.val ∨ (b.val + k) % n = a.val)
  symm := by constructor; intro a b h; exact ⟨h.1.symm, by tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n k) : DecidableRel (cyclic n k).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _ ∨ _)))

/-- Choose a vertex and search its remaining neighbors for a smaller clique. -/
private def hasClique {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → List V → Bool
  | 0, _ => true
  | k+1, vs => vs.any fun v =>
      hasClique G k (vs.filter (fun w => decide (G.Adj v w)))

private theorem searchComplete {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (vs : List V) (t : Finset V) (ht : G.IsNClique k t)
    (hin : ∀ w ∈ t, w ∈ vs) : hasClique G k vs = true := by
  classical
  induction k generalizing vs t with
  | zero => rfl
  | succ k ih =>
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < t.card by rw [ht.2]; omega)
    apply List.any_eq_true.mpr
    refine ⟨v, hin v hv, ih _ (t.erase v) (ht.erase_of_mem hv) ?_⟩
    intro w hw
    obtain ⟨hne, hwt⟩ := Finset.mem_erase.mp hw
    exact List.mem_filter.mpr ⟨hin w hwt, decide_eq_true (ht.1 hv hwt hne.symm)⟩

private theorem checkVertices {n k} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : hasClique G k (List.finRange n) = false) : G.CliqueFree k := by
  intro t ht
  have := searchComplete G k (List.finRange n) t ht (by simp)
  simp_all

theorem cycle5 : Avoids (cyclic 5 1) 3 3 := by
  constructor <;> apply checkVertices <;> decide

theorem circulant8 : Avoids (cyclic 8 4) 3 4 := by
  constructor <;> apply checkVertices <;> decide

theorem circulant13 : Avoids (cyclic 13 5) 3 5 := by
  constructor <;> apply checkVertices <;> decide

/-- The usual forcing property on graphs of exactly n vertices. -/
def Forces (r s n : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
    (∃ t, G.IsNClique r t) ∨ (∃ t, Gᶜ.IsNClique s t)

private theorem forces_iff_upper {r s n} : Forces r s n ↔ Upper r s n := by
  classical
  constructor
  · intro hf V _ G h
    by_contra! hn
    obtain ⟨t, _, ht⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hn)
    let S := (t : Set V)
    have hcard : Fintype.card S = n := by simpa [S] using ht
    rcases hf (G.induce S) hcard with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ((cliqueFree_induce_iff ..).2 h.1.cliqueFreeOn) c hc
    · rw [complInduce] at hc
      exact ((cliqueFree_induce_iff ..).2 h.2.cliqueFreeOn) c hc
  · intro hu V _ G hn
    by_contra! h
    exact (hu G ⟨h.1, h.2⟩).ne hn

/-- The least graph order with the monochromatic clique property. -/
def Exact (r s n : ℕ) := IsLeast {m | Forces r s m} n

private theorem exactOfWitness {r s n} (hu : Upper r s (n+1))
    {G : SimpleGraph (Fin n)} (hw : Avoids G r s) : Exact r s (n+1) := by
  refine ⟨forces_iff_upper.mpr hu, ?_⟩
  intro m hm
  simpa using forces_iff_upper.mp (show Forces r s m from hm) G hw

theorem ramsey33 : Exact 3 3 6 := exactOfWitness upper33 cycle5
theorem ramsey34 : Exact 3 4 9 := exactOfWitness upper34 circulant8
theorem ramsey35 : Exact 3 5 14 := exactOfWitness upper35 circulant13

end SmallRamsey
