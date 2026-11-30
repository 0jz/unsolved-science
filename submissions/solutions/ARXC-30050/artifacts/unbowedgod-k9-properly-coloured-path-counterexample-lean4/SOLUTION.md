# A counterexample to Conjecture 5.4 on properly coloured paths

Contributor **unbowedgod**

Conjecture 5.4 of Gutin and Kim asserts that a simple graph of order $n$, edge-coloured with $c$ colours and of minimum monochromatic degree $d\ge 1$, has a properly coloured path of at least $\min\{n-1,2cd\}$ edges. The same bound appears as Conjecture 3.3 in the manuscript by Abouelaoualim et al. The minimum monochromatic degree is the minimum over all vertices and all colours. [Gutin and Kim, arXiv:0805.3901v3](https://arxiv.org/pdf/0805.3901v3) · [Abouelaoualim et al., manuscript](https://citeseerx.ist.psu.edu/document?doi=d6ba7843541811d3e9d00c8d89f3ed1506189e15&repid=rep1&type=pdf)

Take $K_9$ and partition its vertices into three triples $A,B,C$. Colour an edge blue if its endpoints belong to the same triple and red otherwise. At every vertex the blue degree is 2 and the red degree is 6, so $d=2$. The conjectured bound is $\min\{9-1,2\cdot2\cdot2\}=8$.

A properly coloured path in two colours alternates. If it has eight edges, then four are blue. Those four edges are pairwise vertex-disjoint because a path has distinct vertices. The blue graph consists of three disjoint triangles. Each triangle can contain at most one edge from a matching, so the four blue edges cannot exist. Since a path in $K_9$ has at most eight edges, this disproves the conjecture.

The bound of seven edges is attained by $A_3,B_1,B_2,C_1,C_2,A_1,A_2,B_3$. Its edge colours are red, blue, red, blue, red, blue, red.

The Lean proof encodes the vertices by the product of two three-element types. It verifies the degrees and uses the matching argument above to rule out every injective path at or above the conjectured length. The Python verifier independently exhausts properly coloured simple paths and computes their maximum length.
