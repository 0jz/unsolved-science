# A nonpure Möbius subcomplex of the permutation pattern poset

**ARXM-30043 · unbowedgod**

Take `σ = 1` and `π = 2351674` in the classical permutation pattern poset. The order complex of the open interval `(1, π)`, induced on the vertices `τ` with `μ(1, τ) ≠ 0`, has facets of dimensions 3 and 4. This answers the purity question in §5.2 of [*Some open problems on permutation patterns*](https://arxiv.org/html/1210.7320v2#S5.SS2).

## Counterexample

The two facets are the following chains, with the endpoints of the interval omitted.

| Dimension | Chain | Möbius values in chain order |
|---|---|---|
| 3 | `12 < 132 < 1342 < 231564` | `−1, 1, −1, 1` |
| 4 | `12 < 132 < 1342 < 31452 < 241563` | `−1, 1, −1, 1, −1` |

To compute the values, standardize every nonempty subsequence by replacing each letter with one plus the number of smaller letters. This yields the classical patterns of the permutation. Starting at `μ(1, 1) = 1`, the value at each subsequent permutation is minus the sum of the values at its distinct proper nonempty patterns. For the 33 elements of the closed interval, this gives the following values.

| Length | Permutation and principal Möbius value |
|---|---|
| 1 | `1: 1` |
| 2 | `12: −1, 21: −1` |
| 3 | `123: 0, 132: 1, 213: 1, 231: 1, 312: 1` |
| 4 | `1234: 0, 1243: 0, 1342: −1, 2134: 0, 2143: −1, 2314: −1, 2341: 0, 2413: −3, 3142: −3` |
| 5 | `12345: 0, 12453: 0, 13452: 0, 21453: 0, 23145: 0, 23154: 0, 23415: 0, 23514: 1, 24153: 6, 31452: 1` |
| 6 | `124563: 0, 231564: 1, 234156: 0, 235164: −1, 241563: −1` |
| 7 | `2351674: −1` |

Every consecutive pair in the longer chain, including the steps from the bottom and to the top, has lengths differing by one. Strict containment increases length, so this chain is maximal. In the shorter chain the only gap of more than one rank lies between `1342` and `231564`. Deleting one entry from `231564` and standardizing yields exactly `12453`, `21453`, `23145`, and `23154`. Only `12453` and `21453` contain `1342`, and both have Möbius value zero. Thus the shorter chain is also maximal in the induced complex. Their different dimensions establish nonpurity.

## Earlier formulation

The earlier paper uses the literal condition `μ(σ, τ) = 0` in its purity question. The same interval also answers that formulation negatively. The zero-value vertices include the maximal chains `123 < 1243 < 23154` and `123 < 1234 < 12345 < 124563`, of dimensions 2 and 3. The only possible extensions of the shorter chain would have length 2 or 6. Both length-2 patterns have nonzero Möbius value, and among the length-6 zero-value patterns, neither `124563` nor `234156` contains `23154`. The longer chain already uses every possible vertex length from 3 through 6. [Earlier paper, §5](https://arxiv.org/html/1102.1611#S5)

A targeted literature search for this purity question and the witness `2351674` located the two source formulations and later work on permutation-poset topology and Möbius values. The search did not locate an earlier resolution of this purity question. [Shellability for fixed descent count](https://arxiv.org/abs/1405.2560) · [Zeros of the permutation Möbius function](https://arxiv.org/abs/1810.05449)

## Verification

`Solution.lean` proves that its strict pattern relation is exactly standardization of a nonempty proper sublist. It proves the Möbius recurrence from the bounded recursive implementation and checks maximality against every vertex of each induced complex using Lean's kernel-checked `decide`. Theorems `nonpure_2351674` and `zero_complex_also_nonpure_2351674` give the two pairs of facets.

`verify.py` independently enumerates subsequences with Python's standard library, computes Möbius values in increasing length order, and enumerates every maximal chain. Run these commands from the workspace that contains `unsolved-science/` and `work/`.

```sh
python3.14 unsolved-science/tools/lean_check.py work/ARXM-30043/Solution.lean
python3.14 work/ARXM-30043/verify.py
```
