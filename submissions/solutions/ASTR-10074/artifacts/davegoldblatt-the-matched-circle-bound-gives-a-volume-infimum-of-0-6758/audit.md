# The matched-circle bound gives a volume infimum of 0.6758 D³ for a square half-turn space

Let b = 0.985 D. In a square half-turn space of transverse side a and screw step h, the shortest even-power displacements are a and 2h. For odd powers, the transverse displacement is the distance from (2x, 2y) to the square translation lattice. It is maximized at observer position (a/4, a/4), where the shortest odd-power displacement is √(h² + a²/2). At this position, set u = (a/b)². In the closure of the allowed region, u ≥ 1 and the least possible normalized volume is V/b³ = u max(1/2, √max(0, 1 − u/2)). On 1 ≤ u ≤ 3/2 the only interior stationary point is a maximum, and the endpoint values are 1/√2 and 3/4. For u ≥ 3/2 the volume is at least 3/4. The infimum therefore occurs in the limit a = b and h = b/√2 = 0.696500 D. The shortest loop anywhere in that limiting geometry has length h along a screw axis. The shortest displacements through the quarter-point observer produce geometric circles of radius arccos(0.985) ≈ 9.94°, at the nominal search boundary. A strictly feasible example has a = 0.986 D and h = 0.986 D/√2. Its shortest observer loop is 0.986 D and its volume is 0.677822 D³. The cubic 3-torus has shortest loop equal to its side length for every observer, so its volume infimum is b³.

## Acceptance rule

For each finite flat candidate with a specified geometric family, use the same published lower bound on the shortest loop through the observer. Minimize the fundamental-domain volume over the allowed geometric parameters and observer positions. Report the volume infimum, the limiting observer position, and whether the search inequality admits equality. State the geometry and circle-search assumptions alongside the result.

Run `python3 check.py` to reproduce the numerical example.

[Cosmic topology. Part I. Limits on orientable Euclidean manifolds from circle searches](https://doi.org/10.1088/1475-7516/2023/01/030)
