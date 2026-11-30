import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max

namespace WeightedMetric

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The distance from the start along a shortest walk equals the prefix length. -/
private theorem shortest_prefix {s z : V} (w : G.Walk s z)
    (hw : w.length = G.dist s z) (i : ℕ) (hi : i ≤ w.length) :
    G.dist s (w.getVert i) = i := by
  have h := SimpleGraph.length_eq_dist_of_subwalk (G := G) hw (w.isSubwalk_take i)
  simpa [Walk.take_length, min_eq_left hi] using h.symm

/-- If one vertex resolves a finite connected unweighted graph, the graph is a path. -/
theorem path_of_injective_distance [Fintype V] (hG : G.Connected) (s : V)
    (hResolve : Function.Injective (G.dist s)) :
    ∃ n : ℕ, Nonempty (G ≃g pathGraph n) := by
  classical
  let levels := Finset.univ.image (G.dist s)
  have hlevels : levels.Nonempty := ⟨G.dist s s, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let top := levels.max' hlevels
  obtain ⟨z, -, hz⟩ := Finset.mem_image.mp (levels.max'_mem hlevels)
  have hzTop : G.dist s z = top := hz
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist s z
  have hwTop : w.length = top := hw.trans hzTop
  have hBound (u : V) : G.dist s u < top + 1 := by
    apply Nat.lt_succ_of_le
    exact Finset.le_max' levels _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let f (u : V) : Fin (top + 1) := ⟨G.dist s u, hBound u⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      exact hResolve (congrArg Fin.val huv)
    · intro i
      refine ⟨w.getVert i, Fin.ext ?_⟩
      have hi : i.val ≤ w.length := by omega
      exact shortest_prefix w hw i hi
  refine ⟨top + 1, ⟨⟨Equiv.ofBijective f hf, ?_⟩⟩⟩
  intro u v
  change (pathGraph (top + 1)).Adj (f u) (f v) ↔ G.Adj u v
  rw [pathGraph_adj]
  change G.dist s u + 1 = G.dist s v ∨ G.dist s v + 1 = G.dist s u ↔ G.Adj u v
  constructor
  · intro h
    have hu : w.getVert (G.dist s u) = u :=
      hResolve (shortest_prefix w hw _ (by have := hBound u; omega))
    have hv : w.getVert (G.dist s v) = v :=
      hResolve (shortest_prefix w hw _ (by have := hBound v; omega))
    rcases h with h | h
    · have hstep := w.adj_getVert_succ (i := G.dist s u) (by have := hBound v; omega)
      rwa [h, hu, hv] at hstep
    · have hstep := w.adj_getVert_succ (i := G.dist s v) (by have := hBound u; omega)
      rw [h, hv, hu] at hstep
      exact hstep.symm
  · intro hadj
    have hne : G.dist s u ≠ G.dist s v := fun h => hadj.ne (hResolve h)
    rcases hadj.diff_dist_adj (u := s) with h | h | h
    · exact (hne h.symm).elim
    · exact Or.inl h.symm
    · exact Or.inr (by omega)

end WeightedMetric
