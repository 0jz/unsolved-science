# ARXM-30045 · An amalgamation with two facet vertex-figure types

Submitted by `unbowedgod`.

**Answer to Problem 15, §4.2.** Yes. Let $R=S*S$ be the join of two squares. Let $P=S*E$, where $E$ is an edge of a square, and let $Q$ be the vertex figure at any vertex of $R$. Then $R$ belongs to ⟨P, Q⟩, and $P$ has two non-isomorphic vertex figures. [Cunningham and Pellicer, Problem 15](https://arxiv.org/pdf/1608.07993v1).

## Construction

Write $L$ for the square's face lattice, including the empty face and the full square. The face poset of $R$ is L × L with coordinatewise incidence. In a convex realization, place the two squares in skew affine planes and take their convex hull. Each pair of faces in the two factors gives one face of the join. The join itself is an established five-dimensional polytope. [McMullen and Shephard, *Polytopes with an Axis of Symmetry*](https://doi.org/10.4153/CJM-1970-035-5).

The Lean proof constructs the poset directly. Shift a square face's rank up by one so that the empty face, vertices, edges, and full square have ranks 0, 1, 2, and 3, respectively. Adding the two ranks gives a rank function on $R$ with values $0$ through $6$. The all-empty and all-full pairs are its bounds. Every proper interval permits a one-rank step above its lower endpoint. Thus, if two consecutive faces of a maximal chain skipped a rank, the intervening face from that step would enlarge the chain. Each maximal chain also contains both bounds, so every maximal chain has one face per rank.

For an interval of rank gap two, all of the gap can occur in one factor, where the square's diamond rule applies. If each coordinate contributes one, the two middle faces are obtained by advancing exactly one coordinate. For an interval of rank gap at least three, a fixed factor reduces connectivity to the square's boundary cycle. If both factors change, every interior face can reach one of the two opposite mixed corners by moving along comparable faces. At least one factor has an intermediate face. Holding that intermediate coordinate fixed, one can move from the bottom value to the top value of the other coordinate, which connects the two corners through interior faces.

## Amalgamation and the two vertex figures

A facet has shifted rank $5$, so it is either (square, edge) or (edge, square). Rotating the square factors and exchanging them sends any facet to any other facet. A vertex has shifted rank $1$, so it is either (vertex, empty) or (empty, vertex). The same automorphisms act transitively on vertices. Thus every facet is isomorphic to $P$ and every vertex figure to $Q$.

Choose the facet $F=(S,E)$, a vertex $v=(s,∅)$ with $s$ in $S$, and a vertex $w=(∅,e)$ with $e$ an endpoint of $E$. Their vertex figures in $P$ are the closed intervals $[v,F]$ and $[w,F]$. The first factors into $[s,S]$ and $[∅,E]$, each with four faces. The second factors into the ten-face square lattice and the two-face interval $[e,E]$. The counts 16 and 20 preclude a poset isomorphism. The two figures have four and five vertices, respectively.

## Reproduction

- `Solution.lean` proves `SquareJoin.amalgamation_problem15` in Lean 4.36.0. The theorem checks the shifted-rank axioms for $R$, $P$, and $Q$, gives rank-preserving isomorphisms for every facet and vertex figure of $R$, and proves non-isomorphism for the two vertex figures of $P$.
- `verify.py` independently enumerates the face pairs as subsets of an eight-vertex set. It checks the interval axioms, the two transitive actions, and both vertex-figure counts.
