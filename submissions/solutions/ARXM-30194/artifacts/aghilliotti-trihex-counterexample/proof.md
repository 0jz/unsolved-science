# A counterexample to Propp’s stones-and-bones flip conjecture

Problem 19 asks whether two stones-and-bones tilings of any finite simply connected region of the hexagonal grid can always be joined by a sequence of two-tile moves. The answer is no. The accompanying 36-cell region admits two tilings, each isolated under every move that replaces two tiles by another pair covering the same cells. The previous calculation in PR #550 verified connectivity for regions through 15 cells. [Propp, Problem 19](https://arxiv.org/abs/2206.06472v4) · [PR #550](https://github.com/Okidoki9903/unsolved-science/pull/550)

## Coordinates and region

Take the triangular lattice of cell centers in axial integer coordinates. The six cyclic neighbor steps are
`(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)`.
A stone consists of three pairwise neighboring cells. A bone consists of a cell and its two opposite neighbors along any of the three axes. These tests implement exactly the two stone orientations and the three bone orientations in the source.

In [witness.json](witness.json), each of `A` and `B` has twelve disjoint legal tiles. Both unions equal the 36-cell set listed in `shelling`, and the two tilings have no tile in common.

The shelling begins with one hexagon. Every successive hexagon has between one and five earlier neighbors, occurring in a single consecutive block of the six cyclic steps. The check counts exactly two changes in the cyclic list of occupied neighbor locations. Thus every new hexagon meets the existing union along a nonempty proper chain of consecutive edges. At a tessellation vertex just three hexagons meet and each pair shares an edge, so there can be no additional point intersection away from that chain. Gluing a disk along a proper boundary arc to another disk leaves a disk. This proves simple connectivity by induction. Independently, the exact verifier finds one simple 48-edge boundary and confirms that the complementary cells reach the exterior.

## Two-tile moves

A move from a given tiling must select one of its 66 unordered pairs of tiles. The union of the pair comprises six distinct cells. Each possible replacement is an unordered bipartition of the six cells into triples, and both triples must be legal tiles. Testing every bipartition of every pair shows that the only legal replacement of a pair in either tiling is the pair itself. Any first step in a nonconstant sequence is therefore impossible. Since the two tilings differ, this is enough to disprove the conjecture.

The Python verifier also constructs every legal triple in the region using the adjacency and midpoint tests. It finds 112 placements. For the remaining uncovered cells it chooses a cell with the fewest available placements and branches over every placement covering that cell. Any extension must choose exactly one such placement, so by induction this exhausts all tilings. It finds exactly the two listed tilings. The full flip graph has two components of size one.

## Reproduction

Run `python3 verify.py` from this directory. It uses the Python standard library and exact integer operations. The expected output is

```
36 cells, 48 boundary edges, 112 placements
2 tilings, components [1, 1], 12 tiles differ in each
```

Run `lean Counterexample.lean` with Lean 4.36 to check the finite predicates in the Lean kernel. The Lean file verifies the shelling, equal coverage by distinct legal tilings, and absence of all nontrivial two-tile moves from both. The geometric interpretation of the shelling is the argument above. The separate exact-cover count is in the Python verifier.

The original witness was found by encoding two coverings of an unknown common region on a finite lattice into SAT. Retaining a designated set of tiles in the first covering prohibited any move that could remove one of them. Hole-producing models were excluded by adding a clause that either fills a cell of an enclosed component or opens a neighboring occupied cell. The first useful region had 45 cells. Removing three common boundary tiles preserved a simply connected region and yielded the 36-cell witness. The proof and verification use only the released witness coordinates.
