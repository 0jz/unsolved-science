# The two middle layers in the Property B problem

Write m(n,v) for the fewest edges in an n-uniform hypergraph on a specified set of v vertices for which every red–blue coloring has a monochromatic edge. The catalog asks for the unrestricted minimum m(n). Grill and Linzmayer distinguish the fixed-vertex quantity and give a balanced-coloring lower bound in equation (4). We specialize to v ≤ 2n, characterize all equality families at v = 2n, and build an example using every vertex. [Grill and Linzmayer, §1](https://arxiv.org/html/2403.05674v1)

**Boundary values.** For v ≤ 2n−2 one can give each color at most n−1 vertices, so every hypergraph has Property B. For v = 2n−1, color any prescribed n-set red and its complement blue. Only that n-set can be a monochromatic edge. Hence failure of Property B requires all n-sets, and the complete family suffices.

For v = 2n let V denote the vertex set. A family fails Property B exactly when both of these conditions hold.

1. Each complementary pair of n-sets contains at least one edge.
2. Each (n+1)-set contains an edge.

Necessity follows by coloring the two sides of each indicated partition in opposite colors. For sufficiency, a coloring either splits into two n-sets or has a color class containing an (n+1)-set. There are binom(2n,n)/2 complementary pairs. Choosing all n-sets that avoid one designated vertex attains that lower bound. Hence m(n,2n) = binom(2n−1,n), also the value at 2n−1. At equality condition 1 requires *exactly one* edge per pair. Applying condition 2 to such a choice gives a necessary and sufficient characterization of every optimizer.

**An optimizer with no isolated vertex.** For n ≥ 3, begin with all n-sets on a (2n−1)-set W, and let v be one additional vertex. Choose two n-sets A and C with A ∪ C = W and |A ∩ C| = 1. Replace A and C with their respective complements in V. Each complementary pair still supplies one edge. An (n+1)-set in W contains n+1 possible edges, of which at most two were removed. An (n+1)-set containing v has the form {v} ∪ S for an n-set S in W. If S is A, this set contains V ∖ C, and if S is C it contains V ∖ A. Otherwise S itself survives. Thus condition 2 still holds. Every vertex of W originally belonged to binom(2n−2,n−1)>2 edges, and v lies in the new edges. This attains the bound even if all vertices must occur.

For n = 5 this gives a full-support, 126-edge obstruction on 10 vertices. The argument is specific to the support bound and makes no claim of optimality over all vertex counts. The balanced-coloring bound itself is established in the literature.

Run `python check.py`. It checks the full-support families for n = 3,…,8 against every coloring, and compares the two-condition characterization with direct coloring for every complementary-pair orientation on six vertices.
