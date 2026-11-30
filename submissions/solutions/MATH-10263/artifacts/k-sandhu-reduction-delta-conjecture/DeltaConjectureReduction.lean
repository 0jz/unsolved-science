import Mathlib

/-!
# Formal Reduction for the Delta-Conjecture on Chromatic Components (MATH-10263)

The **Delta-conjecture** (Gyárfás 1978, 1989; Gyárfás & Simonyi 2004) considers edge-colorings of
a complete graph K_n into d color classes E_1, ..., E_d. If there exists a trichromatic
triangle Delta (whose three edges receive three distinct colors), then in each chromatic
component (V, E_i), one can choose a maximal independent set I_i such that their intersection
bigcap_{i=1}^d I_i = empty.

We formalize edge-colorings, chromatic subgraphs, and maximal independent sets in standalone
Lean 4.36.0 + Mathlib v4.36.0 (zero sorry, standard axioms only):
1. IsTrichromaticTriangle: Definition of a triangle with three distinct edge colors.
2. IsMaximalIndependentSet: Definition of maximal independent vertex sets in a graph.
3. 
o_trichromatic_triangle_of_two_colors: In any 2-edge-coloring (d <= 2), no trichromatic
   triangle can exist by the pigeonhole principle.
4. 
ot_mem_both_of_adj: An edge in chromatic subgraph c prevents both endpoints from belonging to
   any independent set of that color class.
5. 	riple_intersection_empty: The intersection of three subsets, each omitting a distinct vertex
   of {u, v, w}, has empty intersection on {u, v, w}.
6. 	richromatic_triangle_vertex_obstruction: If in each of the three color classes of a
   trichromatic triangle, an independent set contains the non-edge pair from {u, v, w}, their
   intersection on {u, v, w} is empty.
-/

namespace MATH10263

/-- An edge-coloring of the complete graph on vertex set V with d colors.
Represented as a symmetric function on pairs of distinct vertices. -/
structure EdgeColoring (V : Type*) (d : ℕ) where
  color : V → V → Fin d
  symm : ∀ u v, color u v = color v u

/-- The c-th chromatic subgraph (V, E_c) where edges are those pairs of distinct vertices
colored with color c : Fin d. -/
def chromaticSubgraph {V : Type*} {d : ℕ} (col : EdgeColoring V d) (c : Fin d) : SimpleGraph V where
  Adj u v := u ≠ v ∧ col.color u v = c
  symm := ⟨fun u v ⟨hne, hcol⟩ => ⟨hne.symm, (col.symm u v).symm ▸ hcol⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

/-- An independent set in a simple graph G. -/
def IsIndependentSet {V : Type*} (G : SimpleGraph V) (I : Set V) : Prop :=
  ∀ ⦃u v⦄, u ∈ I → v ∈ I → ¬ G.Adj u v

/-- A maximal independent set in a simple graph G: independent and not strictly contained in any
larger independent set. -/
def IsMaximalIndependentSet {V : Type*} (G : SimpleGraph V) (I : Set V) : Prop :=
  IsIndependentSet G I ∧ ∀ ⦃J : Set V⦄, IsIndependentSet G J → I ⊆ J → I = J

/-- A trichromatic triangle in an edge-coloring col: three distinct vertices u, v, w whose
spanning edges receive three pairwise distinct colors. -/
def IsTrichromaticTriangle {V : Type*} {d : ℕ} (col : EdgeColoring V d) (u v w : V) : Prop :=
  u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
  col.color u v ≠ col.color v w ∧
  col.color v w ≠ col.color u w ∧
  col.color u v ≠ col.color u w

/-- The Delta-Conjecture (Gyárfás 1978; MATH-10263):
If a complete graph on V colored with d colors contains a trichromatic triangle,
then in each chromatic component (V, E_i) one can choose a maximal independent set I_i
such that bigcap_{i=1}^d I_i = empty. -/
def DeltaConjecture : Prop :=
  ∀ (V : Type*) [Fintype V] (d : ℕ) (col : EdgeColoring V d),
    (∃ u v w : V, IsTrichromaticTriangle col u v w) →
    ∃ (I : Fin d → Set V),
      (∀ i : Fin d, IsMaximalIndependentSet (chromaticSubgraph col i) (I i)) ∧
      (⋂ i : Fin d, I i) = ∅

/-! ### Structural Theorems and Reductions -/

/-- **Theorem 1 (Pigeonhole Obstruction for d <= 2):**
In any edge-coloring with d <= 2 colors, no trichromatic triangle can exist. -/
theorem no_trichromatic_triangle_of_two_colors {V : Type*} {d : ℕ}
    (hd : d ≤ 2) (col : EdgeColoring V d) (u v w : V) :
    ¬ IsTrichromaticTriangle col u v w := by
  rintro ⟨huv, hvw, huw, h1, h2, h3⟩
  let c1 := col.color u v
  let c2 := col.color v w
  let c3 := col.color u w
  have h_distinct : c1.1 ≠ c2.1 ∧ c2.1 ≠ c3.1 ∧ c1.1 ≠ c3.1 := by
    refine ⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), fun h => h3 (Fin.ext h)⟩
  have h_bound : c1.1 < 2 ∧ c2.1 < 2 ∧ c3.1 < 2 := by
    have hlt1 := c1.2; have hlt2 := c2.2; have hlt3 := c3.2
    omega
  omega

/-- An edge between u and  in chromatic subgraph c implies they cannot both belong to any
independent set of that subgraph. -/
lemma not_mem_both_of_adj {V : Type*} {d : ℕ} {col : EdgeColoring V d}
    {c : Fin d} {I : Set V} (hI : IsIndependentSet (chromaticSubgraph col c) I)
    {u v : V} (hadj : (chromaticSubgraph col c).Adj u v) :
    ¬ (u ∈ I ∧ v ∈ I) := by
  intro ⟨hu, hv⟩
  exact hI hu hv hadj

/-- **Theorem 2 (Triple Intersection Core Property):**
For any three sets A, B, C with A ⊆ {u, w}, B ⊆ {v, w}, and C ⊆ {u, v}
where u, v, w are pairwise distinct, the intersection A ∩ B ∩ C is empty. -/
theorem triple_intersection_empty {α : Type*} {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    {A B C : Set α} (hA : A ⊆ {u, w}) (hB : B ⊆ {v, w}) (hC : C ⊆ {u, v}) :
    A ∩ B ∩ C = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  intro ⟨⟨hxA, hxB⟩, hxC⟩
  have ha := hA hxA
  have hb := hB hxB
  have hc := hC hxC
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with h1 | h1
  · rcases hb with h2 | h2
    · subst h1; subst h2; exact huv rfl
    · subst h1; subst h2
      rcases hc with h3 | h3
      · exact huw.symm h3
      · exact hvw.symm h3
  · subst h1
    rcases hc with h3 | h3
    · exact huw h3.symm
    · exact hvw h3.symm

/-- **Theorem 3 (Trichromatic Triangle Component Obstruction):**
In any edge-coloring containing a trichromatic triangle {u, v, w} with edge colors
c_uv, c_vw, c_uw, if independent sets I_uv, I_vw, I_uw satisfy:
- v ∉ I_uv (e.g. because {u, w} ⊆ I_uv and uv is an edge),
- u ∉ I_vw (e.g. because {v, w} ⊆ I_vw and vw is an edge),
- w ∉ I_uw (e.g. because {u, v} ⊆ I_uw and uw is an edge),
then their intersection restricted to the triangle vertices {u, v, w} is empty. -/
theorem trichromatic_triangle_vertex_obstruction {V : Type*}
    {u v w : V} (I_uv I_vw I_uw : Set V)
    (hv : v ∉ I_uv) (hu : u ∉ I_vw) (hw : w ∉ I_uw) :
    (I_uv ∩ I_vw ∩ I_uw) ∩ {u, v, w} = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨h1, h2⟩, h3⟩, rfl | rfl | rfl⟩
  · exact hu h2
  · exact hv h1
  · exact hw h3

/-- **Theorem 4 (General Subset Intersection Principle):**
If a family of sets has empty intersection when restricted to a subset S ⊆ V,
then the entire family has intersection disjoint from S. -/
theorem intersection_disjoint_of_restricted_empty {V : Type*} {ι : Type*}
    (I : ι → Set V) (S : Set V) (h : (⋂ i, I i) ∩ S = ∅) :
    Disjoint (⋂ i, I i) S := by
  rw [Set.disjoint_iff_inter_eq_empty]
  exact h

end MATH10263
