# ARXM-30157 · A test for local matching substitutions

Contributor **Jakeybakeypants**

Verification **Lean 4.36.0 and Std**

## Source and scope

Propp's Problem 17 asks which local substitutions predictably change the
weighted sum of perfect matchings. He introduces the problem by describing
replacements that preserve the sum or multiply it by a factor. The criterion
here applies when the two finite gadgets have the same labelled boundary and
the replacement factor is independent of the exterior. It characterizes
this equality for every finite exterior. [Original Problem 17](https://arxiv.org/pdf/math/9801060#page=22) · [Progress report](https://arxiv.org/pdf/math/9801061) · [Propp's consolidated account](https://library.slmath.org/books/Book38/files/propp.pdf)

Boundary signatures are standard in matchgate theory. Cai and Gorenstein
define signature entries by deleting boundary vertices and taking weighted
perfect matching sums. This contribution formalizes the finite signature
criterion for Propp's substitution question, including a test exterior for
each entry. [Cai and Gorenstein, §2](https://doi.org/10.4086/toc.2014.v010a007)

## Statement

Let B be a finite set of terminal labels. The gadgets H and H' have
terminal set B. An exterior E is any finite graph meeting the gadget
only at B, with disjoint interior vertices and separate edges. Gluing
identifies terminal labels and retains individual edges. For any graph
J, let Z(J) be the sum over its perfect matchings of the products of
their edge weights. The empty graph has matching sum one.

Write F_H(S) = Z(H − (B ∖ S)) for S ⊆ B. Thus S lists the boundary
vertices covered by the gadget rather than by the exterior. For a
given scalar c,

    Z(H glued to E) = c Z(H' glued to E) for every E

holds if and only if F_H(S) = c F_H'(S) for all S ⊆ B. Consequently
the comparison needs at most 2^|B| vertex-deleted matching sums per
gadget. If the proposed multiplier is unspecified and the signature
of H' is nonzero, any nonzero coordinate of F_H' determines the only
possible value of c. If both signatures vanish, every c works. If
F_H' vanishes and F_H does not, no c works.

## Proof

A perfect matching in the glued graph has a unique restriction to
each side because edges retain their side of origin. Every interior
vertex is covered once on its own side. Each terminal is covered
exactly once, so its two local incidence counts are (1,0) or (0,1).
Conversely, any such pair of restrictions combines to a perfect
matching. The set S of terminals covered by H is determined by its
restriction, and the product of the two restriction weights equals
the global matching weight. Therefore

    Z(H glued to E) = Σ_{S ⊆ B} F_H(S) F_E(B ∖ S).

This establishes sufficiency entry by entry.

For necessity, fix S and construct an exterior with one weight-one
pendant edge at each terminal in B ∖ S. Leave the remaining terminals
isolated and add no other edges. Every new leaf must be covered by
its pendant edge. The exterior therefore has a single feasible
terminal pattern, B ∖ S, and weight one on that pattern. It follows
that the glued matching sums for this exterior are F_H(S) and
F_H'(S). Applying universal substitution to this exterior gives
the required equality for S. This diagnostic exterior can also be
drawn outside a disk when the gadgets are planar with the same
terminal order.

The proof uses finite sums and products and applies to real weights.
The Lean file checks the signature criterion over any semiring, the
incidence partition over natural degrees, and product-weight grouping
over exact rational weights.
The graph interpretation above explains why the matching choices
are exactly the pairs used by the formal grouping.

## Theorem-to-Lean map

| Claim | Declaration in `BoundarySubstitution.lean` |
| --- | --- |
| Glued perfect coverage partitions the terminals | `MatchingGluing.coverage_iff_boundary_partition` |
| Each restriction determines a unique terminal pattern | `MatchingGluing.left_boundary_determines_pattern` |
| Sum of weights over paired choices factors per state | `MatchingGluing.grouped_weights_sum` |
| A complementary terminal probe extracts one coordinate | `BoundarySignature.contract_probe` |
| All exterior contractions agree up to the scalar exactly when the entries agree | `BoundarySignature.universalSubstitution_iff` |
| The criterion holds for realizable exteriors containing the pendant probes | `BoundarySignature.realizableSubstitution_iff` |

A boundary of size b is encoded by the b-bit masks in `Fin (2^b)`.
The complementary mask is `Fin.rev`, which sends the integer s
to 2^b − 1 − s.

## Reproduction

From the repository root, run:

```sh
python3.12 tools/lean_check.py --require-compile submissions/solutions/ARXM-30157/artifacts/jakeybakeypants-boundary-substitution/BoundarySubstitution.lean
```

The file prints the axiom dependencies for the main declarations.
