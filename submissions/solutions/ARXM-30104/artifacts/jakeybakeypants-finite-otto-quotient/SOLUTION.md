# ARXM-30104: no finite semigroup answers Problem 6.16 (Otto conjugacy)

Contributor: **Jakeybakeypants**  
Formalization: **Lean 4.33.1**, **Mathlib v4.33.1**  
Assistance: **Claude Opus 5.5** (Antigravity)

## The open problem

The catalogue entry is T. Jack, *Answering Five Open Problems Involving
Semigroup Conjugacy* (arXiv:2411.16284). For a semigroup `S`, Otto's conjugacy is

    a ∼o b  ⟺  a g = g b  and  b h = h a  for some g, h ∈ S.

Problem 6.16 of Araújo, Kinyon, Konieczny and Malheiro (*Four notions of
conjugacy for abstract semigroups*, Proc. Roy. Soc. Edinburgh A 147 (2017),
arXiv:1503.00915) asks for a semigroup in which `∼o` is a congruence but
`S/∼o` is not cancellative. Section 4 of arXiv:2411.16284 gives an **infinite**
example. It then leaves the finite case open; this is the fourth problem in its
closing list:

> Is there a finite semigroup for which `∼o` is a congruence and `S/∼o` is not
> cancelative?

## Result

**Answer: no.** The Lean file proves something stronger:

> **Theorem.** Let `S` be a periodic semigroup, i.e. every element has an
> idempotent power. Every finite semigroup is periodic. If `∼o` is a congruence
> on `S`, then `S/∼o` is left and right cancellative. If `S` is nonempty,
> `S/∼o` is in fact a group.

The proof is short and elementary. It rests on two observations.

1. **Any two idempotents are `∼o`-conjugate.** If `e² = e` and `f² = f`, then
   `e·(ef) = (ef)·f` and `f·(fe) = (fe)·e`.
2. **Every element is conjugate to its group part.** Let `e = a^N` be an
   idempotent power of `a`. Then `e` commutes with `a`, and `a ∼o ea` with
   witnesses `g = h = e`: `a·e = e·(ea)` and `(ea)·e = e·a`.

Now assume `∼o` is a congruence. For any idempotent `e` and any `y`, take an
idempotent power `f` of `y`. Then `y ∼o fy ∼o ey` and `y ∼o yf ∼o ye`, using (2),
then (1) and compatibility. So the single class of idempotents is a two-sided
identity of `S/∼o`. If `a' = a^{M-1}` with `a^M = e` idempotent, then
`a'a = aa' = e`. This gives inverses, so `S/∼o` is a group and hence
cancellative.

If `xy ∼o xz`, multiplying on the left by `x'` gives `ex·y ∼o ex·z`, where `ex`
is an idempotent power of `x`. Then `y ∼o ex·y ∼o ex·z ∼o z`. Right
cancellation is symmetric.

## Theorem-to-Lean map

| Statement | Lean |
|---|---|
| Otto conjugacy `∼o` (witnesses in `S`) | `OttoConj.otto` |
| `∼o` is an equivalence | `otto_refl`, `otto_symm`, `otto_trans` |
| "`∼o` is a congruence" | `OttoConj.OttoIsCongruence` |
| "`S/∼o` is cancellative" (on representatives) | `OttoConj.QuotientCancellative` |
| idempotents are conjugate | `OttoConj.otto_of_idem` |
| `a ∼o e a` for a commuting idempotent `e` | `OttoConj.otto_mul_idem` |
| finite ⟹ periodic (pigeonhole on `a, a², a³, …`) | `OttoConj.isPeriodic_of_finite` |
| main theorem (periodic semigroups) | `OttoConj.periodic_quotient_cancellative` |
| finite case | `OttoConj.finite_quotient_cancellative` |
| `∼o` as a Mathlib congruence `Con S` | `OttoConj.ottoCon` |
| cancellation in the genuine quotient semigroup `(ottoCon hc).Quotient` | `ottoQuotient_left_cancel`, `ottoQuotient_right_cancel`, `finite_ottoQuotient_cancel` |
| `S/∼o` is a group (identity and two-sided inverses) | `OttoConj.ottoQuotient_isGroup` |
| **answer:** no finite semigroup with `∼o` a congruence and `S/∼o` not cancellative | `OttoConj.no_finite_counterexample` |

`no_finite_counterexample` states literally

```lean
¬ ∃ (S : Type) (_ : Semigroup S), Finite S ∧ OttoIsCongruence S ∧ ¬ QuotientCancellative S
```

`finite_ottoQuotient_cancel` states the same thing for the quotient semigroup
built with Mathlib's `Con.Quotient`, so the encoding of cancellativity on
representatives does not hide anything.

## Remarks on scope and definitions

* AKKM define `∼o` with witnesses in `S¹`. Allowing `g = 1` only adds pairs
  `a = b`, which are already related (take `g = h = a`). So that relation is
  the same as the one formalized here. Our witnesses are always in `S`.
* The theorem covers all periodic semigroups, so it also covers every
  infinite periodic semigroup. The infinite example of arXiv:2411.16284 is
  necessarily non-periodic, and indeed its element `b` generates a free cyclic
  subsemigroup.
* Nothing about Problem 6.16 itself (the infinite case) is claimed beyond what
  is cited; only the finite question from arXiv:2411.16284 is answered.

## Prior work and contribution classification

To my knowledge this negative answer to the finite question is **new**. It was
stated as open in arXiv:2411.16284 (November 2024). I found no later resolution
in a literature search. The proof uses only standard facts: idempotent powers
in finite semigroups, and explicit `∼o`-witnesses built from idempotents. If
the maintainer or the authors know an earlier source, the attribution should be
updated. No matching formalization was found in the checked Mathlib and
formal-conjectures checkouts.

## Reproduce

```bash
cd formal
lake exe cache get
cd ..
python tools/lean_check.py --require-compile submissions/solutions/ARXM-30104/artifacts/jakeybakeypants-finite-otto-quotient/OttoConjugacy.lean
python tools/unsolved.py check submissions/solutions/ARXM-30104/jakeybakeypants-finite-otto-quotient.json
```

The file ends with `#print axioms` for the main theorems. They depend at most on
`propext`, `Classical.choice` and `Quot.sound`, and the core theorem
`periodic_quotient_cancellative` depends on no axioms at all.

## References

- Catalogue source: T. Jack, *Answering Five Open Problems Involving Semigroup Conjugacy*, <https://arxiv.org/abs/2411.16284>
- J. Araújo, M. Kinyon, J. Konieczny, A. Malheiro, *Four notions of conjugacy for abstract semigroups*, Proc. Roy. Soc. Edinburgh Sect. A 147 (2017), <https://arxiv.org/abs/1503.00915>
- Catalogue: <https://unsolvedscience.org/data/shards/formal-sciences.json>
