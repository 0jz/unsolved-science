# Scalars in the Casas–Alvero statement

Over a characteristic-zero field K, the catalog asks whether its common-factor condition makes f an exact d-th power in K[X]. Take K = ℚ and f = −X². Its derivative is −2X, so X is a nonconstant common factor. If f = g² in ℚ[X], evaluating at 1 gives −1 = g(1)², which is impossible. This already defeats the literal statement in degree two. Both the nonconstant-factor condition and normalization matter.

The standard statement takes f monic, or concludes f = c(X−r)ᵈ with c ≠ 0. State explicitly that for each derivative order the corresponding gcd has positive degree. These factors can depend on the order. In characteristic zero c is the leading coefficient; for a single-root polynomial the coefficient of X^(d−1) determines r in K. For general characteristic use Hasse derivatives and specify the ground field. [Draisma and de Jong, On the Casas–Alvero conjecture](https://math.univ-angers.fr/~tanlei/papers/english-reading/Casa-conj-pages29-33.pdf) [Graf von Bothmer et al.](https://arxiv.org/abs/math/0605090)

## Degree-four regression cases

Over an algebraically closed field the exceptions to the normalized degree-four statement using Hasse derivatives are exactly the characteristics 3, 5 and 7. Use the published calculation together with the authors’ correction. The correction explicitly adds the prime 5 when the centered quartic has zero linear coefficient. [Draisma and de Jong, erratum to Theorem 7](https://math-unibe.ch/jdraisma/publications/erratumcasasalvero.pdf) Here is an independent short elimination useful for validating the normalization.

When the characteristic is not 2, translate the common root of the monic quartic and its third Hasse derivative to zero. The latter has leading coefficient 4, so the translated cubic coefficient and constant term vanish. Write f = X⁴+aX²+bX. The two other Hasse derivatives are 4X³+2aX+b and 6X²+a.

If b = 0 and a ≠ 0, a common root t for f and its second Hasse derivative must be nonzero. Thus t² = −a and 6t²+a = 0, forcing 5a = 0. If b ≠ 0, a common root r of f and its first derivative is nonzero. Eliminating b gives a = −3r² and b = 2r³, so f = X(X−r)²(X+2r). At the three possible roots 0, r, −2r the second Hasse derivative takes values −3r², 3r², 21r². Its vanishing requires characteristic 3 or 7. In characteristic 2 the third Hasse derivative first forces the cubic coefficient to vanish, then the second forces the quadratic coefficient to vanish, and the first forces the linear coefficient to vanish. The remaining X⁴+c has one root over the algebraic closure.

The exception witnesses below all have at least two distinct roots. Columns give a root shared with the first, second, and third Hasse derivative, respectively.

| Characteristic | Quartic | H₁ | H₂ | H₃ |
|---|---|---:|---:|---:|
| 3 | X⁴−X | 1 | 0 | 0 |
| 5 | X⁴−X² | 0 | 1 | 0 |
| 7 | X⁴−3X²+2X | 1 | −2 | 0 |

`Quartic.lean` verifies the literal rational counterexample and the centered quartic conclusion in characteristic zero from the two common-root hypotheses. `python check.py` independently computes gcds over every prime field through 97 and checks all three witness rows. The common-root proof above applies over algebraic closures of every characteristic; the finite check provides regression cases.
