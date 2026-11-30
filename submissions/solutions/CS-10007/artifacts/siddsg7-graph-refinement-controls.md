# CS-10007 · Exact controls for graph-isomorphism benchmarks

The 4 × 4 rook graph and the Shrikhande graph are a classical pair that two-dimensional Weisfeiler–Leman refinement (2-WL) cannot distinguish. This artifact grows the pair into two families of connected graphs with exact ground truth and provides an executable control. The Cartesian products have bounded degree and no identical open neighborhoods, so their ambiguous refinements persist beyond straightforward duplicate-vertex removal. [Fürer on 2-WL and clique counts](https://arxiv.org/abs/1704.01023) · [Cartesian products and coherent configurations](https://arxiv.org/abs/2411.02689)

## Construction and proof

The base graphs each have 16 vertices of degree 6 and exactly 2 common neighbors for every pair of distinct vertices. For either adjacency matrix A, this yields A² = 4I + 2J and AJ = JA = 6J, where J is all ones. Thus the three ordered-pair relations (equality, adjacency, distinct nonadjacency) have identical intersection-count tables in both graphs. The base rook graph has eight 4-cliques and the Shrikhande graph has none. The script verifies both counts using the explicit adjacency rules on pairs of coordinates modulo four.

In the independent-set blow-up, replace each vertex by t nonadjacent clones and each edge by a complete bipartite graph between the corresponding groups. Use equality, distinct clones of the same vertex, and the two relations between different base vertices as four pair colors. The number of vertices with each two-color incidence to any ordered pair is determined by its base intersection counts and t, with exclusions for equality. Hence the four-color partition has the same intersection tables in both graphs. Because the initial pair coloring is a common coarsening, the uncolored 2-WL refinement cannot distinguish them. A 4-clique contains at most one member of each clone group, so the clique counts are exactly 8t⁴ and zero.

For every cycle length k ≥ 5, take the Cartesian product of each base graph with the cycle of length k. Label an ordered pair in a product by the base pair type and the directed cycle-coordinate difference modulo k. The joint incidence counts factor into base intersection counts and the deterministic addition rule for cycle differences. Thus this pair partition again has matching intersection tables and both ordinary initial 2-WL colorings are the same coarsening. The result holds at every refinement round. A clique of size four in a Cartesian product must lie wholly in a fiber of one factor, since moving in different coordinates makes two of its vertices nonadjacent. The cycle has no 4-cliques, so the counts are 8k and zero. The products are cospectral as well, since their adjacency eigenvalues are sums of those of the two factors. The two base spectra agree by A² = 4I + 2J and the zero trace.

## Exact executable checks

| Product cycle length | Vertices per graph | Degree | Rook vs. Shrikhande 4-cliques | 2-WL distinguishes? |
| ---: | ---: | ---: | ---: | --- |
| 5 | 80 | 8 | 40 vs. 0 | No |
| 8 | 128 | 8 | 64 vs. 0 | No |
| 12 | 192 | 8 | 96 vs. 0 | No |

The checker counts 4-cliques directly, compares stable color histograms under a shared palette of exact refinement signatures and verifies the graph inputs are simple, connected and regular. It also checks isomorphic pairs under vertex relabeling and nonisomorphic pairs with different degrees. The checker verifies independent-set blow-ups at 16, 32, 64 and 128 vertices and confirms distinct open neighborhoods throughout the three Cartesian product examples.

## Benchmark use

Include both isomorphic relabelings and nonisomorphic pairs with matching 2-WL and spectral invariants in a correctness suite, and report outcomes by family. A method that returns “isomorphic” on equal invariants fails these pairs. A method using equal invariants as an inconclusive result remains sound. These deliberately structured examples are regression controls for correctness. Their scaling supplies neither a worst-case runtime lower bound nor a proof of Babai’s result. [Babai’s quasipolynomial algorithm](https://arxiv.org/abs/1512.03547) · [Existing milestone audit](https://github.com/Okidoki9903/unsolved-science/pull/643)

## Reproduce

```bash
python3 siddsg7-graph-refinement-controls.py > graph-replayed.json
diff -u siddsg7-graph-refinement-controls-results.json graph-replayed.json
```
