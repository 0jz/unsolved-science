# The two-color symmetry number of the regular tetrahedron

ARXM-30065 indexes the survey by Taras Banakh and Igor Protasov. This
submission answers the specific request in Problem 7.4 to compute
`ms(T, 2)` for a solid regular tetrahedron with normalized volume.

**Theorem.** Every measurable two-coloring of the solid regular tetrahedron
has a monochromatic measurable set of relative volume at least 1/6
invariant under some nonidentity tetrahedral isometry. There exists a
measurable two-coloring for which every such set has relative volume at
most 1/6. Thus `ms(T, 2) = 1/6`.

## Reduction to the group action

The vertex permutations give precisely the isometry group S4. The closed
chambers determined by the ordering of the four barycentric coordinates
have equal volume. Outside the hyperplanes where coordinates tie, each
point belongs to exactly one of the 24 chambers. If D is the chamber
where the coordinates are strictly increasing in vertex order, the
open-in-T chambers are gD for g in S4. With normalized volume, this
identifies the full-measure part of T with S4 × D, using uniform measure
on S4 and the probability measure on D obtained by rescaling volume.
An isometry s acts by left multiplication on the first coordinate.
The omitted locus is invariant and has volume zero. This is also the
setting of Theorem 7.1(2) in the survey.

For a coloring and a fixed pair (s, c), a largest measurable subset of
color c invariant under s is the union of all complete s-orbits of color
c. Membership is a finite conjunction of measurable color conditions,
so this union is measurable even when it has infinitely many orbits.

## Lower bound

Take the Klein four subgroup V consisting of the identity and the three
double transpositions. At each chamber coordinate, each left V-orbit
is a regular four-point orbit. Every distinct pair of its points is
swapped by exactly one nonidentity member of V. If k points have color
0, the number of equal-color unordered pairs is

    binom(k, 2) + binom(4 - k, 2) >= 2.

Each pair contributes two points to the sum of the sizes of the largest
invariant color classes over the six choices of a nonidentity member of
V and a color. Thus the sum of their relative sizes is at least 4/4 = 1
on each orbit. Integrating the sum over the chamber coordinate and
averaging over the six left V-orbits gives the same lower bound of 1.
One of the six fixed symmetry and color pairs therefore has volume at
least 1/6. This is the Klein-four case of the survey's Theorem 7.2.

## Sharp coloring

Partition D measurably into six equal-volume pieces, indexed by the
two-element subsets P of the vertex labels. Such a partition exists
because sweeping a coordinate hyperplane through D varies the enclosed
volume continuously from zero to full volume. On the fiber indexed by
P, give g the color

    parity(g) XOR [g(0) is in P].

Extend the coloring measurably to the coordinate ties. For a fixed
isometry s and color c, the volume of its largest invariant color
class is the number of pairs (P, g) whose entire s-orbit has color c,
divided by 6 × 24. The verifier exhaustively counts these pairs for every
nonidentity s and both colors. The largest count is 24, so the largest
possible relative volume for this coloring is exactly 1/6.

## Theorem-to-verifier map

Run `python3.12 verify.py` in this directory. The verifier checks closure
and involutions in V and exhausts all 16 two-colorings of a four-point
orbit. It then checks all 46 nonidentity symmetry and color pairs,
counting all 144 choices of (P, g) for each pair, using exact arithmetic.
The chamber decomposition and the integration argument above transfer
these finite identities to normalized volume and arbitrary measurable
colorings. The two-coloring is a construction on the full-measure part
of the solid tetrahedron.

## Sources

- Banakh and Protasov, *Symmetry and colorings: Some results and open
  problems*, Theorems 7.1–7.2 and Problem 7.4.
  https://arxiv.org/abs/0901.3356v2
- Banakh, *Symmetry and colorings: some results and open problems, II*,
  Problem 5.4 restates the tetrahedron question.
  https://arxiv.org/abs/1111.1015
