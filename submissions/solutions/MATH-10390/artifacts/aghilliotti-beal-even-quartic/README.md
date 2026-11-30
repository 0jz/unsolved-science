# Beal milestone MATH-10390.M2 — Even and quartic exponents

Let `A`, `B`, and `C` be nonzero integers, and let `x`, `y`, and `z` be integers greater than two. The equation `A^x + B^y = C^z` has no solution if `z` is divisible by four and one summand exponent is even while the other is divisible by four. The exponents can vary independently. This covers every primitive triple in that family because the result holds for all nonzero bases.

For the first orientation, write `x = 2p`, `y = 4q`, and `z = 4r`. With `a = A^p`, `b = B^q`, and `c = C^r`, a solution would give `c^4 - b^4 = a^2`. The three positive lengths `c^4 - b^4`, `2c^2b^2`, and `c^4 + b^4` form a right triangle. Its area is `a^2 b^2 c^2`, a nonzero square. Fermat’s right-triangle theorem excludes a right triangle with positive integer sides and square area. Exchanging the summands gives the other orientation.

## Relationship to the earlier M2 submission

PR #637 covers exponent triples with all three exponents divisible by three, or with both summand exponents divisible by four and even result exponent. The present proof covers `(6, 4, 4)`, which lies outside both families. It also checks that the entire three-parameter family `(12p + 10, 4q + 4, 4r + 4)` for natural numbers `p`, `q`, and `r` has exponents greater than two, falls outside both earlier families, and admits no solutions. [Earlier M2 submission](https://github.com/Okidoki9903/unsolved-science/pull/637)

The two new orientations give 52 additional ordered residue triples modulo 12. In either orientation, the even summand exponent must be `2` modulo `4` to escape the prior fourth-power-sum case, giving three residue choices per exponent and 27 triples in that orientation. One of the 27 has all exponents divisible by three. The two orientations are disjoint after requiring the even summand to be `2` modulo `4`. Combining the prior and new proofs therefore covers 168 of 1,728 residue triples, up from 116. This is a restricted exponent-family result.

## Verification and provenance

`BealEvenQuartic.no_solution` proves the divisibility statement, and `BealEvenQuartic.mixed_residue_family` checks the disjoint infinite subfamily. Run the catalog’s axiom audit from its repository root after installing the pinned Lean 4.36.0 toolchain and Mathlib cache.

```bash
python tools/lean_check.py --require-compile \
  submissions/solutions/MATH-10390/artifacts/aghilliotti-beal-even-quartic/BealEvenQuartic.lean
python tools/unsolved.py check submissions/solutions/MATH-10390/aghilliotti-beal-even-quartic.json
```

The `FermatTriangle` namespace adapts yachi’s Apache-2.0 Lean formalization of Fermat’s classical descent. The triangle construction in `BealEvenQuartic.square_add_fourth_ne_fourth` follows the same author’s `fermat_sub` corollary. The new exponent-family statements prove both orientations and check disjointness for a specific infinite subfamily. [Lean descent source](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/FermatTriangle.lean) · [Lean corollary source](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/LeechEdge.lean#L65) · [Classical descent reference](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descent.pdf) · [Apache-2.0 license](LICENSE)
