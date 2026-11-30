# Rational and integer disk representations

The “Kissing Circle Representation” entry on page 1 of *Open Problems from CCCG 2002* asks whether a planar graph can be represented by intersecting disks with rational centers once the tangency requirement is dropped. The answer is yes. Every finite graph with a real disk representation has one with rational centers and positive rational radii, and a common dilation gives integer centers and positive integer radii. The circle-packing theorem cited in the problem provides the starting real representation for a finite planar graph. [CCCG 2002 problem statement](https://arxiv.org/pdf/cs/0212050v2#page=1)

This is a Lean 4.36.0 formalization of a known result. *Integer realizations of disk and segment graphs* gives integer realizations in §7 and explicitly identifies finite planar graphs as disk graphs in Theorem 5.1. The present proof starts with closed disks so it also handles a realization whose edges are tangencies. Its rational realization has strict overlap on every edge. The neighboring CCCG questions about computation time and a polynomial coordinate bound for planar graphs are outside the theorem's scope. [Prior proof and planar-graph result](https://arxiv.org/pdf/1111.2931v3)

## Proof

Let the original closed disks have centers cᵥ and positive radii rᵥ. For distinct u and v the disks intersect exactly when dist(cᵤ, cᵥ) ≤ rᵤ + rᵥ. Each nonedge therefore has a positive gap between its center distance and its radius sum. Finiteness lets us choose ε > 0 so that every such gap is larger than 8ε. This choice also exists when there are no nonedges.

Move each center by less than ε to a point of ℚ² and choose each new radius in (rᵥ + 2ε, rᵥ + 3ε) ∩ ℚ. The triangle inequality bounds the absolute change in a center distance by less than 2ε. Each radius sum increases by more than 4ε and less than 6ε. Thus every edge has center distance strictly below its new radius sum, and every nonedge keeps its center distance strictly above its new radius sum.

Multiply all coordinates and radii by a common positive integer divisible by their denominators. The Euclidean distances and radius sums scale by the same factor, preserving the intersection graph.

## Formal statements

- `CCCG2002.rational_disk_representation` constructs rational coordinates and radii in the plane for every finite `SimpleGraph` supplied with a real closed-disk representation. Its conclusion includes the strict distance criterion for edges.
- `CCCG2002.integer_disk_representation` constructs integer coordinates and radii for the same graph.
- `CCCG2002.Represents` requires positive radii and uses nonempty intersections of actual Euclidean closed balls at every distinct pair of vertices. The finite planar corollary uses the circle-packing theorem cited above as a separate mathematical input.

Run from the repository root after placing the artifact at its submission path.

```sh
python3 tools/lean_check.py --require-compile submissions/solutions/ARXC-30004/artifacts/rational-disk-realization/Solution.lean
```
