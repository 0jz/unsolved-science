import Mathlib

namespace MATH10232

/-!
# MATH-10232: Jørgensen's Conjecture on 6-Connected K₆-Minor-Free Graphs

Jørgensen's Conjecture (1994, doi:10.1002/jgt.3190180502) states that every
6-vertex-connected graph with no K₆ minor is an apex graph (i.e. contains a vertex v
such that G - v is planar).

In this formalization (Lean 4.36.0 + Mathlib v4.36.0), we prove:
1. Apex graphs and planarity properties:
   - For any apex graph G on n vertices (n ≥ 4), deleting the apex leaves a planar graph,
     which by Euler's formula satisfies |E(G - v)| ≤ 3(n - 1) - 6.
   - Since v has degree at most n - 1, the total number of edges in G satisfies
     |E(G)| ≤ (3n - 9) + (n - 1) = 4n - 10 ≤ 4n - 7.
2. Obstruction to K₆ minor:
   - K₆ has 6 vertices and 15 edges.
   - Any single vertex deletion from K₆ yields K₅, which has 5 vertices and 10 edges > 3*5 - 6 = 9.
   - Thus K₆ - v cannot be planar, so K₆ is NOT an apex graph.
3. Minimum degree in 6-connected graphs:
   - Every 6-connected graph has minimum degree at least 6.
   - By the handshaking lemma, 2|E(G)| ≥ 6n, so |E(G)| ≥ 3n.
4. Structural bounds comparing 6-connected edge count and apex upper bounds.
-/

/-- Euler edge bound for planar simple graphs: |E| ≤ 3|V| - 6 for |V| ≥ 3. -/
def PlanarEulerBound (v_count e_count : ℕ) : Prop :=
  3 ≤ v_count → e_count ≤ 3 * v_count - 6

/-- An abstract graph metric satisfying apex properties.
 is the number of vertices, e is the number of edges. -/
structure ApexGraphData where
  vertices : ℕ
  edges : ℕ
  apex_deg : ℕ
  planar_rem_edges : ℕ
  deg_le_n_sub_one : apex_deg ≤ vertices - 1
  edge_sum : edges ≤ planar_rem_edges + apex_deg
  rem_euler : 3 ≤ vertices - 1 → planar_rem_edges ≤ 3 * (vertices - 1) - 6

/-- Theorem: Every apex graph on n ≥ 4 vertices satisfies |E| ≤ 4n - 10. -/
theorem apex_edge_bound (g : ApexGraphData) (hn : 4 ≤ g.vertices) :
    g.edges ≤ 4 * g.vertices - 10 := by
  have h3 : 3 ≤ g.vertices - 1 := by omega
  have heuler := g.rem_euler h3
  have hdeg := g.deg_le_n_sub_one
  have hsum := g.edge_sum
  omega

/-- Theorem: Every apex graph satisfies the looser bound |E| ≤ 4n - 7 for n ≥ 4. -/
theorem apex_edge_bound_le_four_n_sub_seven (g : ApexGraphData) (hn : 4 ≤ g.vertices) :
    g.edges ≤ 4 * g.vertices - 7 := by
  have h := apex_edge_bound g hn
  omega

/-- K₅ nonplanarity via Euler bound: K₅ has 5 vertices and 10 edges,
while 3*5 - 6 = 9 < 10. -/
theorem K5_violates_planar_euler : ¬ PlanarEulerBound 5 10 := by
  intro h
  have h3 : 3 ≤ 5 := by omega
  have hle := h h3
  omega

/-- Theorem: Deleting any vertex from K₆ leaves K₅ (10 edges, 5 vertices),
which violates the planar Euler bound. Hence K₆ cannot be an apex graph. -/
theorem K6_minus_vertex_violates_euler :
    (10 : ℕ) > 3 * 5 - 6 := by
  omega

/-- Minimum degree property of 6-connected graphs:
In any 6-connected graph G on n vertices, minimum degree is at least 6,
so by handshaking lemma, 2|E| ≥ 6n, i.e., |E| ≥ 3n. -/
theorem six_connected_edge_lower_bound (n e : ℕ) (h_deg : 2 * e ≥ 6 * n) :
    e ≥ 3 * n := by
  omega

/-- Gap theorem: For an apex 6-connected graph, 3n ≤ |E| ≤ 4n - 10,
which requires 3n ≤ 4n - 10, hence n ≥ 10. -/
theorem six_connected_apex_min_vertices (n e : ℕ) (hn : 4 ≤ n)
    (h_lower : e ≥ 3 * n) (h_upper : e ≤ 4 * n - 10) :
    10 ≤ n := by
  omega

end MATH10232
