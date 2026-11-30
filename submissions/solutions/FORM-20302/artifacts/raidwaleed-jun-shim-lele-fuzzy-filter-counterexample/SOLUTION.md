# FORM-20302: Lean 4 formalization of the published negative answer to the Jun-Shim-Lele problem on fuzzy filters

**This is a formalization of a published result, not a new one.** All mathematical credit belongs
to Yong Lin Liu, San Yang Liu and Yang Xu.

## Problem

The problem was posed by Y. B. Jun, W. H. Shim and C. Lele (*Fuzzy filters/ideals in BCI-algebras*,
J. Fuzzy Math. 10(2) (2002), 469-474). We state it as Liu, Liu and Xu restate it on p. 326 of [LLX].
For a fuzzy filter µ of a BCI-algebra X, it asks: "does each level subset of µ contain the p-radical
of X?"

Definitions, from [LLX, pp. 325-326]:

- A **BCI-algebra** is `(X, *, 0)` with
  - (1) `((x*y)*(x*z))*(z*y) = 0`,
  - (2) `(x*(x*y))*y = 0`,
  - (3) `x*x = 0`,
  - (4) `x*y = 0` and `y*x = 0` imply `x = y`.
- It is a **BCK-algebra** if also (5) `0*x = 0`.
- Order and meet: `x ≤ y` iff `x*y = 0`, and `x∧y = y*(y*x)`.
- The **p-radical** is `X₊ = {x | 0 ≤ x}`.
- A **fuzzy subset** is a map `µ : X → [0,1]`. Its **level subsets** are `µ_t = {x | µ(x) ≥ t}`
  for `t ∈ [0,1]`.
- A **fuzzy filter** is a fuzzy subset with
  - (F4) `min{µ(x∧y), µ(y∧x)} ≥ min{µ(x), µ(y)}`,
  - (F5) `x ≤ y ⇒ µ(x) ≤ µ(y)`.

## Answer: no (published)

[LLX] Yong Lin Liu, San Yang Liu and Yang Xu, *An answer to the Jun-Shim-Lele's open problem on the
fuzzy filters*, J. Appl. Math. & Computing 21 (2006), no. 1-2, 325-329,
https://doi.org/10.1007/BF02896410.

Their Example 1 (p. 326) takes `X = {0,1,2}` with the table below (row `x`, column `y`, entry `x*y`).

| `*` | 0 | 1 | 2 |
|-----|---|---|---|
| 0   | 0 | 0 | 0 |
| 1   | 1 | 0 | 0 |
| 2   | 2 | 1 | 0 |

With `µ(0) = t0 < t1 = µ(1) = µ(2)` and `t0, t1 ∈ [0,1]`, `µ` is a fuzzy filter and `µ_{t1} = {1,2}`.
But `X₊ = {0,1,2}`, so `µ_{t1}` misses `0 ∈ X₊`.

## What `JunShimLeleFuzzyFilter.lean` proves (namespace `FORM20302`)

- **`ex1`**: the table (`ex1Op : Fin 3 → Fin 3 → Fin 3`) with constant `0` satisfies (1)-(4).
- **`ex1_isBCK`**: it also satisfies (5).
- **`ex1_isFuzzyFilter`**: for all `t0, t1 ∈ [0,1]` with `t0 < t1`, `ex1Mu t0 t1` is a fuzzy subset
  satisfying (F4) and (F5). Here `ex1Mu t0 t1` is the `µ` above; `ex1Mu_values` confirms it.
- **`ex1_level`**: `µ_{t1} = {1, 2}`.
- **`ex1_pRadical`**: `X₊ = {0, 1, 2}`. **`ex1_pRadical_eq_univ`** gives the same as
  `X₊ = Set.univ`.
- **`ex1_not_subset`**: `X₊ ⊄ µ_{t1}`.
- **`example1`**: all of the above together. This is Example 1 as the paper states it.
- **`exists_counterexample`**: there are a BCK-algebra, a fuzzy filter `µ` of it and a
  `t ∈ [0,1]` such that `µ_t` is nonempty and `X₊ ⊄ µ_t`.
- **`answer : ¬ JunShimLelePositive`**: it is false that every nonempty level subset `µ_t`
  (`t ∈ [0,1]`) of every fuzzy filter of every BCI-algebra contains the p-radical.
- **`answer_literal : ¬ JunShimLelePositiveLiteral`**: the same statement without the word
  "nonempty".

The finite facts about the table are proved by `decide` on `Fin 3`. The real-valued part is proved
by a case split on `x = 0`, `le_min`, `min_le_left` and `min_le_right`, and `linarith`. The only
axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Not formalized

[LLX] also gives three more results, all on pp. 327-329:

- a second counterexample;
- a necessary and sufficient condition for a positive answer;
- two properties of fuzzy filters that generalize results of Jun, Shim and Lele.

We did not have those pages. The article is paywalled, and we read only pp. 325-326, in the
publisher's free preview. So nothing from them is stated or claimed here. We did not read Jun-Shim-Lele
(2002) either. The problem is used as [LLX] restates it.

The ideal notions of [LLX] (fuzzy ideals and (F1)-(F3)) are not needed and are not defined.

## Reading choices

1. A fuzzy subset is encoded as a real function with values in `[0,1]` (`IsFuzzySubset`).
2. Level subsets are taken only for `t ∈ [0,1]`, as in [LLX].
3. The main theorem asks only that nonempty level subsets contain `X₊`. Read literally, the question
   is also refuted by any empty level subset, because `0 ∈ X₊` always: for example, the one-element
   algebra with `µ ≡ 1/2` and `t = 1`. The paper's example is not of that kind, since
   `µ_{t1} = {1,2}`. The nonempty reading therefore gives the stronger negative statement, and
   `answer_literal` covers the literal one.
4. The table is read as row `x`, column `y`. This is the only reading under which X is a BCK-algebra,
   as the paper says it is. In the transposed reading, `0*1 = 1`.
5. The problem is stated for BCI-algebras (`BCIAlgebra`, conditions (1)-(4)). The counterexample is
   moreover a BCK-algebra.

## Limits

- The file was checked with Lean 4.33.1 and Mathlib v4.33.1, not with the site's 4.36.0. It uses
  only `decide` on `Fin 3`, `if_pos`/`if_neg`, basic `min` lemmas and `linarith`.
- Only Example 1 and the negative answer it gives are formalized.
