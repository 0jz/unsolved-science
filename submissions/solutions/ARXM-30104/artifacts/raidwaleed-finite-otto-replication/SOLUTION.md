# ARXM-30104: independent replication, no finite semigroup has a non-cancellative `S/∼o`

Contributor: **raidwaleed**  
Formalization: **Lean 4.33.1**, **Mathlib v4.33.1** (developed and compiled locally; this repository's CI is the authority for its own toolchain)  
Assistance: **Claude Opus 5.5** and **Claude Fable 5.2** (Claude Code)

## What this is

A second, separately written Lean 4 proof of the result already merged as
`ARXM-30104/jakeybakeypants-finite-otto-quotient`. It is submitted as a **replication**
(`replication_of`), not as a competing claim. It was written without access to the first solution:
our Lean file was written between about 04:14 and 04:49 UTC on 2026-11-30, after the first solution
had been merged (04:12 UTC), which we only learned afterwards. Comparing the two files afterwards,
they have no declaration in common and no proof text in common beyond three generic lines.

## The problem

T. Jack, *Answering Five Open Problems Involving Semigroup Conjugacy* (arXiv:2411.16284),
Section 9, fourth problem, verbatim:

> Is there a finite semigroup for which `∼o` is a congruence and `S/∼o` is not cancelative?

Otto's conjugacy is `a ∼o b ⟺ a g = g b and b h = h a for some g, h ∈ S`. The question goes
back to Problem 6.16 of Araújo, Kinyon, Konieczny and Malheiro, *Four notions of conjugacy for
abstract semigroups* (arXiv:1503.00915).

## Result

**No.** If `S` is finite and `∼o` is a congruence, then `S/∼o` is cancellative.

The proof uses three facts about a finite semigroup:

1. every element has an idempotent power (`exists_idem_power`);
2. any two idempotents `e`, `f` are `∼o`-related, with witnesses `ef` and `fe`
   (`oConj_idem`: `e(ef) = (ef)f`, `f(fe) = (fe)e`);
3. `x ∼o e x` whenever `e` is an idempotent that commutes with `x`, in particular an idempotent
   power of `x` (`oConj_mul_idem`).

If `a c ∼ a d`, multiply on the left by a power `u` of `a` with `u a = e` idempotent to get
`e c ∼ e d`; then `c ∼ e' c ∼ e c ∼ e d ∼ e'' d ∼ d`, where `e'`, `e''` are idempotent powers of
`c`, `d`. The right-hand case is symmetric (`cancel_of_congruence`, stated for any congruence that
contains `∼o`).

## What the Lean file proves

File: `OttoConjugacyFinite.lean`, namespace `ARXM30104`.

- `no_finite_example`: there is no finite semigroup `S` for which `∼o` is compatible with
  multiplication and Mathlib's quotient `Con.Quotient` is not cancellative (`IsCancelMul`).
- `finite_quotient_cancel`: the positive form, for semigroups in any universe.
- `no_finite_example_withOne`: the same answer for the reading of `∼o` with `g, h ∈ S¹`
  (the convention of Araújo–Kinyon–Konieczny–Malheiro), using `WithOne S`.

"Congruence" is formalized as in arXiv:2411.16284: `a ∼ b` and `c ∼ d` imply `ac ∼ bd`
(`∼o` is always an equivalence relation: `oConj_equivalence`).

## How to check

    python tools/lean_check.py submissions/solutions/ARXM-30104/artifacts/raidwaleed-finite-otto-replication/OttoConjugacyFinite.lean

Locally (Lean 4.33.1, Mathlib v4.33.1) the file compiles with exit code 0 and no `sorry`, and
the three main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
