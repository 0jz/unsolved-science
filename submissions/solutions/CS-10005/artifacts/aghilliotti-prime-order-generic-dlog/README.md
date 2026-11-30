# CS-10005.M2 — A prime-order generic-group lower bound

`GenericDLog.lean` verifies the restricted classical-model lower-bound option of CS-10005.M2. It gives a query lower bound in the equality-only generic-group model for discrete logarithms in prime-order cyclic groups.

## Model

A cyclic group of prime order `p` with fixed generator `g` can be represented by exponents in `ZMod p`. The algorithm receives opaque handles for `g` and `g^x`. It can multiply or divide two held group elements, retain the answer, and test held handles for equality. Only group queries count toward the budget. `Program` is a finite adaptive decision tree, and its leaves return elements of `ZMod p`. Randomization chooses a tree using a uniform seed from a nonempty finite set, with the group-query budget holding for every seed and path.

## Checked results

- `GenericDLog.success_card_le` bounds the number of exponents for which a deterministic tree can succeed by `(q + 2)^2 + 1`, where `q` is its maximum group-query budget.
- `GenericDLog.finite_coin_success_bound` sums the deterministic bound over seed–exponent pairs for a common budget `q`.
- `GenericDLog.prime_half_success` and `GenericDLog.prime_randomized_half_success` show that success probability at least one half under a uniform exponent requires `p ≤ 2 * ((q + 2)^2 + 1)`, giving a square-root query barrier.

The symbolic run represents each register as an affine form in `x`, starting with the forms `1` and `x`. Each group query preserves this representation. In the symbolic history, every pair of distinct forms agrees at at most one exponent. For any exponent outside the union of those collision sets, the real run follows the symbolic branches and returns one fixed guess. Since all held handles are retained, the symbolic history contains at most `q + 2` forms. Counting ordered pairs gives the displayed bound.

This is a Lean formalization of the prime-order equality-only case of a classical generic-group lower bound. The square-root order matches the generic group-query upper bound of baby-step giant-step. The artifact proves the lower bound for the stated interface and cost model. See Victor Shoup, [Lower Bounds for Discrete Logarithms and Related Problems](https://www.shoup.net/papers/dlbounds1.pdf), EUROCRYPT 1997, and [A Computational Introduction to Number Theory and Algebra](https://www.shoup.net/ntb/ntb-v2_5.pdf), §11.2 for baby-step giant-step.

## Reproduce the check

Run the repository's proof checker with its pinned Lean and Mathlib setup.

```bash
python tools/lean_check.py --require-compile path/to/GenericDLog.lean
```
