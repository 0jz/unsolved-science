# FORM-21989: arithmetic target and finite-data specification audit

**Contribution:** spec audit by CubeJerry. This is not a solution or a counterexample to an Iwasawa main conjecture. The algebra below supports a specification defect; no new Iwasawa-theoretic result is claimed.

## Finding

At catalogue commit ddb3ff72c940125ad88566730a1f688c430ef4ba, FORM-21989 supplies a paper title and a generic literature description. It does not choose a conjecture, an arithmetic input, a quantified family, or an acceptance predicate. Its adapter is named exact_numeric_verifier, but the advertised path verifiers/pending/form-21989 is absent and the CLI has no registered verifier for this problem. No milestones are defined.

These facts do not show that all generalizations of the source paper are solved. They show that the current entry cannot distinguish a new arithmetic result, a formalization of a known theorem, and an unrelated exact calculation. The brief itself correctly says that submissions need maintainer review.

## Source and frontier check

The cited [Skinner–Urban paper](https://doi.org/10.1007/s00222-013-0448-1) proves major cases. The accessible [author version](https://www.math.columbia.edu/~urban/eurp/MC.pdf) also formulates broader conjectures. Its 226-page pagination and theorem numbering differ from the 277-page journal article.

| Primary source | Precise scope relevant to this audit |
| --- | --- |
| Skinner–Urban, author-version Introduction Theorem 1 (= 3.6.4) | For an ordinary newform at an odd prime, with trivial character, weight congruent to 2 modulo p−1, irreducible residual representation, p not dividing the level, and a residually ramified prime dividing the level exactly once, proves cyclotomic equality after inverting p. An additional large-image hypothesis gives integral equality. |
| [Burungale–Castella–Skinner, Theorem 1.1.2 and Remark 1.1.3](https://arxiv.org/html/2405.00270v2), IMRN 2025 | For an elliptic curve with good ordinary reduction at p > 3 and irreducible E[p], proves cyclotomic equality after inverting p without the old auxiliary ramification hypothesis. Integral equality adds a rank-one quotient condition on the Tate module. The remark identifies residually dihedral primes as an essential exclusion of the integral conclusion, not a certificate of present-day openness. |
| [Yan–Zhu, Section 5.1, Theorem 5.2, final v4](https://arxiv.org/html/2412.20078v4), Journal of Algebra 2026 | Under good ordinary reduction at p > 2 and irreducible E[p], states cyclotomic equality over the localized Iwasawa algebra. Integral equality additionally uses condition (Im). Thus choosing p = 3, or merely failing an old ramification hypothesis, does not establish a new case. |

In the last two rows the additional condition is the existence of an element σ in the absolute Galois group of Q(μ_{p∞}) such that

\[
T_pE/(\sigma-1)T_pE \simeq \mathbb Z_p.
\]

The source's author-version Conjecture 3.5.5 concerns ordinary eigenforms and a specified finite set of removed Euler factors. Conjecture 3.5.3 concerns a different, three-variable construction. These targets must not be interchanged. No tractable case outside the verified literature was established in this attempt.

## Exact obstruction to an insufficient numerical rule

For a prime p and an integer m ≥ 2, let

\[
\Lambda=\mathbb Z_p[[T]],\qquad f(T)=T-p,\qquad
g(T)=T-p+T^m.
\]

Then:

1. The coefficients of f and g agree exactly in degrees 0 through m−1. Therefore they have the same image in Λ/(T^m), and in Λ/(p^a,T^m) for every a ≥ 1.
2. Both have μ = 0 and λ = 1. For either series, a coefficient is a p-adic unit, and the first such coefficient is the coefficient of T.
3. Their principal ideals in Λ are different.

For the last assertion, substitution T ↦ p defines a ring homomorphism

\[
\operatorname{ev}_p:\mathbb Z_p[[T]]\longrightarrow\mathbb Z_p,\qquad
\sum_{i\ge0}a_iT^i\longmapsto\sum_{i\ge0}a_i p^i .
\]

The sum converges because a_i is integral and the valuation of a_i p^i is at least i. Reduce modulo p^r: only finitely many coefficients contribute, so substitution respects addition and multiplication. Passing to the inverse limit proves that ev_p is a ring homomorphism on all of Λ. It sends f to zero and g to p^m ≠ 0. Every multiple of f maps to zero, so g is not in (f).

Since Λ is a regular local domain, the nonzero elements f and g define finitely generated cyclic torsion modules Λ/(f) and Λ/(g), with characteristic ideals (f) and (g). At each height-one prime the localized module length equals the valuation of its defining element. Thus the obstruction applies to unrestricted characteristic ideals, rather than merely to equality of chosen polynomial expressions.

For example, p = 3 and m = 4 give

\[
f=T-3,\quad g=T-3+T^4,\quad f(3)=0,\quad g(3)=81.
\]

These are exact integer equalities.

### Adding finitely many character values does not resolve the ambiguity

For any n ≥ 0, put

\[
\omega_n(T)=(1+T)^{p^n}-1,\qquad
h(T)=f(T)+T^m\omega_n(T).
\]

The series f and h have the same exact coefficients below degree m and the same invariants μ = 0, λ = 1. Moreover,

\[
h(\zeta-1)=f(\zeta-1)\quad\text{whenever }\zeta^{p^n}=1.
\]

This follows from the exact polynomial divisibility of h−f by ω_n. No root of unity needs numerical approximation. Every finite collection of finite-order characters of the cyclotomic Z_p-extension is covered by some n.

Nevertheless,

\[
h(p)=p^m\big((1+p)^{p^n}-1\big)\ne0,
\]

so h is not in (f). The same argument with Λ/(h) gives distinct characteristic ideals. For p = 3, m = 4, n = 2, the nonzero evaluation is 21,233,583.

**Scope.** These polynomials are not asserted to be the Selmer characteristic elements and p-adic L-functions of modular forms. They are not counterexamples to an Iwasawa main conjecture. They show that finite coefficient agreement, matching μ and λ, and finitely many finite-order character values do not suffice as an unrestricted acceptance rule. The claim does not concern all characters or arbitrary additional arithmetic data.

A finite verification can be valid when a proved reduction theorem supplies the missing structure. For example, an established ideal divisibility together with adequate invariant information is much stronger than an arbitrary comparison of two series. This audit does not rule out such methods.

## A concrete arithmetic statement to distinguish from the witnesses

One possible target is the cyclotomic ordinary conjecture for elliptic curves. Fix an elliptic curve E/Q by an exact Weierstrass equation and an odd prime p of good ordinary reduction, with E[p] irreducible. Let Q_n be the degree p^n layer of the cyclotomic Z_p-extension Q_∞/Q, and set

\[
\Lambda=\mathbb Z_p[[\operatorname{Gal}(\mathbb Q_\infty/\mathbb Q)]],
\quad
\operatorname{Sel}_{p^\infty}(E/\mathbb Q_n)
=
\ker\!\left(
H^1(\mathbb Q_n,E[p^\infty])
\longrightarrow
\prod_v H^1(\mathbb Q_{n,v},E)[p^\infty]
\right).
\]

The maps are localization followed by the quotient by the Kummer image; v runs over all places. Define the Selmer group over Q_∞ as the direct limit under restriction, and X as its continuous Pontryagin dual into Q_p/Z_p. Use the primitive Mazur–Swinnerton-Dyer p-adic L-function L_p(E), with Néron-period and reciprocity conventions fixed as in the chosen source. The full claim is

\[
X\text{ is a finitely generated torsion }\Lambda\text{-module},
\qquad
\operatorname{char}_\Lambda X=(L_p(E)).
\]

This is a specification candidate, not a newly solved problem or an assertion that every instance is open. A catalogue repair must either choose an exact pair (E,p) or quantify a stated family, and explain why the selected target is not already covered. A formalization of a known case should be identified as such.

For higher-weight forms, Hida families, or imaginary quadratic fields, the repair must instead give the corresponding representation, lattice, local Selmer conditions, coefficient ring, extension and interpolation formula. Replacing those data by abstract objects assumed to satisfy the conclusion would not formalize the arithmetic problem.

## Proposed acceptance requirements

1. **Fix the target.** Give a theorem/conjecture number and version; the exact input or quantified family; and every hypothesis. Identify the one-, two-, or three-variable setting.
2. **Fix both arithmetic objects.** Specify the stable lattice, base field and tower, local conditions, primitive/imprimitive convention, periods, twists, Euler factors, and reciprocity convention.
3. **Fix the ring and conclusion.** Distinguish equality of ideals from equality of chosen generators, and equality in Λ from equality in Λ[1/p]. The latter is not equality in Q_p[[T]]; extending to that larger ring can lose additional information.
4. **Establish novelty or label formalization.** Compare the exact hypotheses against current literature. Failure of a hypothesis in one old paper is insufficient.
5. **Connect finite data to the theorem.** An exact numerical certificate needs a proved soundness/reduction theorem that identifies the computed objects with the arithmetic ones and controls what truncation, finite level or localization omits. Include effective bounds and error certificates when applicable.
6. **Check formal fidelity.** A Lean/Coq theorem must express this arithmetic claim. Compilation and an axiom audit do not establish that fidelity. Do not claim a Lean proof from a static-only check.
7. **Keep current status honest.** Until a faithful verifier exists, display the adapter as pending and require expert mathematical review. This PR changes no verifier or catalogue infrastructure.

## Reproduction

From the repository root:

~~~sh
python submissions/solutions/FORM-21989/artifacts/cubejerry-iwasawa-statement-and-finite-data-audit/exact_certificate.py --sweep
python tools/unsolved.py check submissions/solutions/FORM-21989/cubejerry-iwasawa-statement-and-finite-data-audit.json
~~~

The script uses exact Python integers and the standard library. The committed report records the default instance and a finite parameter sweep. Three controls reject a changed constant coefficient, reject a false equality modulo ω_n, and recognize that the associate f(1+T^m) has zero evaluation and remainder modulo f. A high-degree perturbation alone is not mistaken for distinct ideals.

The calculations check concrete certificates; the universal statements follow from the proof above. A schema PASS is not an arithmetic proof. No Lean compilation is claimed.

The submission uses the supported submit-init path because this checkout's submit --type spec_audit branch does not populate the required spec_issue object. No protected infrastructure is modified.
