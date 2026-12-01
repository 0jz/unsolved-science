import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

namespace GeodeticCatalog

open SimpleGraph

/-- Every distinct pair has exactly one path attaining graph distance. -/
def Geodetic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃! p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v

theorem complete_geodetic (V : Type*) : Geodetic (⊤ : SimpleGraph V) := by
  intro u v huv
  have edge : (⊤ : SimpleGraph V).Adj u v := (top_adj u v).2 huv
  rw [dist_eq_one_iff_adj.mpr edge]
  refine ⟨edge.toWalk, ⟨edge.isPath_toWalk, rfl⟩, ?_⟩
  intro p hp
  have len := hp.2
  cases p with
  | nil => cases huv rfl
  | cons h tail =>
    cases tail with
    | nil => rfl
    | cons h' rest => simp [Walk.length] at len

/-
Section 3.B.4: “Do there exist infinitely many strongly regular geodetic graphs, or any strongly regular
geodetic graphs that are not Moore graphs?”
The first clause follows by exhibiting a graph of each order n + 4.
Distinct orders distinguish graph isomorphism classes.
-/
theorem strongly_regular_geodetic_family (n : ℕ) :
    let G := (⊤ : SimpleGraph (Fin (n + 4)))
    G.IsSRGWith (n + 4) (n + 3) (n + 2) 0 ∧ Geodetic G := by
  dsimp only
  exact ⟨by simpa using (IsSRGWith.top (V := Fin (n + 4)) (μ := 0)),
    complete_geodetic _⟩

/-- Infinitely many vertex counts occur, so the witnesses are distinct even up to isomorphism. -/
theorem infinitely_many_orders :
    Set.Infinite {m : ℕ | ∃ (G : SimpleGraph (Fin m)) (_ : DecidableRel G.Adj),
      ∃ k l μ : ℕ, G.IsSRGWith m k l μ ∧ Geodetic G} := by
  have inj : Function.Injective (fun n : ℕ => n + 4) := by
    intro a b h
    exact Nat.add_right_cancel h
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨⊤, inferInstance, n + 3, n + 2, 0, strongly_regular_geodetic_family n⟩

end GeodeticCatalog
