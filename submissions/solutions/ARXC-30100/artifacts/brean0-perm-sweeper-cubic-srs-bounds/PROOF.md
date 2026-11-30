# Tight Cubic Bounds for Permutation-Sweeper Length-Preserving SRSs (`ARXC-30100`, Open Problem 43)

**Source:** Assaf Kfoury, *String Rewriting Systems: Brief Introduction and Sample of Open Problems*, Section 5.14 (**Open Problem 43**), `arXiv:2608.19397v2`.

> **Scope notice:** This submission solves Open Problem 43 (§5.14) for the non-disjoint-alphabet multi-rule length-preserving subclass $\mathrm{PermSweeperSRS}(k, S, \pi)$ and its **Flip-and-Sort** specialization $T_k$ ($k \ge 2$). Arbitrary unrelated multi-rule length-preserving SRSs and Open Problems 8–42 of `arXiv:2608.19397v2` remain open and are not claimed.

---

## System Definition (`PermSweeperSRS` and $T_k$)

Over the alphabet $\Sigma = \mathrm{data}(\mathrm{Fin}\ k) \sqcup \mathrm{sweeper}(S)$ (with $k \ge 2$ and nonempty list `sweepers : List S`, each $s \in S$ equipped with a bijection $\pi(s) : \mathrm{Fin}\ k \to \mathrm{Fin}\ k$), $\mathrm{PermSweeperSRS}(k, S, \pi)$ consists of all length-2 length-preserving rules:
1. $j\, i \to i\, j$ for all $0 \le i < j < k$,
2. $s\, i \to \pi(s)(i)\, s$ for all $s \in \mathrm{sweepers}$ and $i \in \mathrm{Fin}\ k$.

Setting $S = \mathrm{Unit}$, $\mathrm{sweepers} = [()]$, and $\pi()(i) = k - 1 - i$ yields the $k$-letter Flip-and-Sort system **$T_k$** (which has $k(k-1)/2 + k \ge 3$ pairwise distinct rules). At $k = 2$, $T_2$ is the 3-rule cubic system $\{10 \to 01,\ R0 \to 1R,\ R1 \to 0R\}$ over $\{0, 1, R\}$. We also strengthen `IsMultiRule R` to require `2 ≤ R.length ∧ ∃ r₁ r₂, r₁ ∈ R ∧ r₂ ∈ R ∧ r₁ ≠ r₂`.

---

## Main Theorems

1. **Exact Prefix-Compensated Potential & Turán Upper Bound (`permSweeper_deriv_upper_bound`, `permSweeper_cubic_upper_bound`):**
   Every derivation of length $d$ from a word $u$ having $m$ sweepers and $L$ data letters ($n = m + L$) satisfies
   $$d \le (m + 1)\, M(L, k) + m\, L,$$
   where $M(L, k) = \frac{k(k-1)}{2} q^2 + (k-1) q r + \frac{r(r-1)}{2}$ ($q = \lfloor L / k \rfloor, r = L \bmod k$) is the maximum number of inversions of an $L$-letter word over $\mathrm{Fin}\ k$. In terms of $n = m + L$, this yields the uniform cubic bound
   $$54 k(k+1)\, d \le 4(k^2 - 1) n^3 + 27 k^2 n^2.$$
2. **Global Termination, Unique Normal Forms, and Confluence (`permSweeper_terminating`, `permSweeper_unique_normal_form`, `permSweeper_confluent`):**
   Every word with valid sweepers terminates (`Acc`) and reduces to a unique normal form.
3. **Matching Cubic Tightness Witness Family (`T_k_witness`, `T_k_cubic_scaling`):**
   For every $k \ge 2$ and all $m, L \ge 0$, there exist $w, \mathrm{nf}$ with $|w| = m + L$, `countSweepers w = m`, `countData w = L`, a $T_k$-derivation $w \to^d \mathrm{nf}$ of exact length $d = (m + 1) M(L, k) + m L$, and $\mathrm{IsNormalForm}(T_k, \mathrm{nf})$. At $n = 3kt$ ($m = kt, L = 2kt$),
   $$27 k\, d = 2(k - 1) n^3 + 6(2k - 1) n^2,$$
   achieving exact cubic growth $\frac{2(k-1)}{27k} n^3 + \Theta(n^2)$ and strictly exceeding Bertrand's single-rule $n^2 / 4$ bound.
4. **Exact Worst-Case Closed Form for $T_2$ (`T2_exact_upper_bound`, `T2_exact_witness`, `D2_cubic_bound`, `D2_cubic_tight_mod3`):**
   For every $n \in \mathbb{N}$, the exact maximum derivation length in $T_2$ is
   $$D_2(n) = \begin{cases} q^3 + 3q^2, & n = 3q, \\ q^3 + 4q^2 + 2q, & n = 3q+1, \\ q^3 + 5q^2 + 5q + 1, & n = 3q+2, \end{cases}$$
   with $27\, D_2(n) \le n^3 + 9n^2$ for all $n$ and exact equality iff $3 \mid n$.

---

## Formal & Computational Verification

- **Lean 4.36.0 (`Init`-only) formal proof:** `artifacts/brean0-perm-sweeper-cubic-srs-bounds/Solution.lean` (`860` declarations, standard axioms `{propext, Classical.choice, Quot.sound}` only):
  - `permSweeper_deriv_upper_bound`, `permSweeper_cubic_upper_bound`, `permSweeper_terminating`, `permSweeper_unique_normal_form`, `permSweeper_confluent`
  - `T_k_three_distinct_rules`, `T_k_isMultiRule`, `T_k_witness`, `T_k_cubic_scaling`
  - `T2_isMultiRule`, `D2_formula_eq`, `T2_exact_upper_bound`, `T2_exact_witness`, `D2_cubic_bound`, `D2_cubic_tight_mod3`
- **Python exact verifier:** `artifacts/brean0-perm-sweeper-cubic-srs-bounds/verify.py` (all 5 suites passing: exhaustive $T_2$ up to $n=8$ and $T_3$ up to $n=6$, general 2-sweeper 3-letter `PermSweeperSRS`, explicit witness traces $k=2..5$, exact algebraic/Fraction checks, and randomized large-word traces $n=25..40$).

```bash
python3 submissions/solutions/ARXC-30100/artifacts/brean0-perm-sweeper-cubic-srs-bounds/verify.py
python3 tools/lean_check.py --require-compile submissions/solutions/ARXC-30100/artifacts/brean0-perm-sweeper-cubic-srs-bounds/Solution.lean
```
