# ARXC-30165: Frobenius-Linear Reduction, Obstructions, and Infinite Optimal Families for Ding–Helleseth Open Problem 9

**Target:** `ARXC-30165` — *On the Ding and Helleseth's 9th open problem about optimal ternary cyclic codes* (Ding & Helleseth, *IEEE Trans. Inf. Theory* 59(9), 2013, Open Problem 9; Zheng, He, & Liao, `arXiv:2511.01306v1`, Nov 2025).

## Problem Statement

Let $e = e(m, h) = \frac{3^{m-1} - 1}{2} + 3^h + 1$, where $0 \le h \le m - 1$. Determine the conditions on $m$ and $h$ under which the ternary cyclic code $\mathcal{C}_{(1, e)}$ of length $n = 3^m - 1$ has optimal parameters $[3^m - 1, 3^m - 1 - 2m, 4]$.

## Main Results (Lean 4.36.0 + Mathlib v4.36.0 & Python Verification)

All core structural theorems below are formally proved in `DingHelleseth9Reduction.lean` (zero `sorry`, zero custom axioms) and independently verified computationally in `verify_dh9_reduction.py`.

1. **Even-$m$ Disqualification (`dh9Exponent_odd_of_even`, `weight2_codeword_of_odd_e`):**
   For every even $m \ge 2$ and every $0 \le h \le m - 1$, $e(m, h)$ is odd, so condition $Q_1$ fails and $\mathcal{C}_{(1, e)}$ contains the weight-2 codeword $1 + T^{(3^m - 1)/2}$. Thus $\mathcal{C}_{(1, e)}$ is never optimal for even $m$.

2. **Parity, Coset Exclusion, and Proof Repair of Lemma 3.1 (`dh9Exponent_even_of_odd`, `dh9Exponent_not_in_C1`, `dh9Exponent_coset_full_prime`):**
   For every odd $m \ge 1$ and every $h$, $e(m, h)$ is even and $e \notin C_1$. Moreover, for prime $m \ge 5$ and $0 \le h \le m - 1$, $|C_e| = m$ holds unconditionally. (Note: `arXiv:2511.01306v1` Lemma 3.1 claimed $2e \le 3^m - 1$, which fails at $h = m - 1$ since $2e = 3^m + 1$; our proof closes the gap directly from $0 < e < 3^m - 1$ and $\gcd(3^k - 1, 3^m - 1) = 2$.)

3. **Complete $h = m - 1$ Obstruction for All Odd $m \ge 3$ (`dh9Exponent_h_pred_m`, `jacobsthal_square_pair_count`, `h_pred_m_always_fails_Q3`):**
   Generalizing Examples 3.1 $(m=5, h=4)$ and 3.2 $(m=7, h=6)$ of `arXiv:2511.01306v1`: for every odd $m \ge 3$ and $h = m - 1$, $e = \frac{3^m + 1}{2}$, and by an exact Jacobsthal quadratic-character sum, the number of $x \in \mathbb{F}_{3^m} \setminus \{0, 1, -1\}$ with both $x$ and $x+1$ squares is exactly $\frac{3^m - 3}{4} \ge 6$. Every such $x$ satisfies $(x+1)^e - x^e - 1 = 0$, failing $Q_3$ and giving a weight-3 codeword in $\mathcal{C}_{(1, e)}$.

4. **Subfield Inheritance & Composite-$m$ Obstructions (`dh9Exponent_subfield_congr`, `subfield_lifting`, `subfield_h_mod_d_neg1_fails`):**
   For any odd $m \ge 3$, $d \mid m$ ($d \ge 3$), and $h \equiv h_0 \pmod{d}$, we have $e(m, h) \equiv e(d, h_0) \pmod{3^d - 1}$. Consequently, every subfield counterexample lifts to all odd multiples $k d$ with $h \equiv h_0 \pmod d$ — in particular, $d \mid m$ ($d \ge 3$) and $h \equiv d - 1 \pmod d$ never yield an optimal code, and $(m, h) = (9, 6)$ (which has 18 nonzero $Q_3$ roots in $\mathbb{F}_{3^9} \setminus \mathbb{F}_{27}$) lifts to all odd $9 \mid m$ with $h \equiv 6 \pmod 9$.

5. **Lossless Frobenius-Linear Reduction (`frobenius_linear_reduction`):**
   Over any finite field $K$ of cardinality $3^m$ ($m \ge 3$ odd), since $t \mapsto t^3$ is injective and $3e = \frac{3^m - 1}{2} + 3^{h+1} + 2$, non-trivial solutions $x \in K \setminus \{0, 1, -1\}$ to $Q_2$ or $Q_3$ are **equivalent** (`↔`) to four **linear-in-$y$** equations ($y = x^{3^{h+1}}$) indexed by $(\eta(x), \eta(x+1)) \in \{\pm 1\}^2$:
   - $y = x$,
   - $y(x^2 + x - 1) = x^2 - x - 1$,
   - $y(x - 1) = x^2 - x - 1$,
   - $y(x^2 + x - 1) = x^2 - x$.

6. **New Infinite Optimal Families (`h_zero_optimal_Q2_Q3`, `h_m_minus_2_optimal_Q2_Q3`):**
   Using the Frobenius-linear reduction, we formally prove in Lean 4 that for **all** odd $m \ge 3$ (prime or composite):
   - $h = 0$ satisfies $Q_2$ and $Q_3$ unconditionally;
   - $h = m - 2$ satisfies $Q_2$ and $Q_3$ unconditionally (via $x^{81} = x$ for the three quartic factors and $\gcd(80, 3^m - 1) = 2$ for odd $m$).
   In addition, `verify_dh9_reduction.py` checks the polynomial factorizations for $h \in \{1, 2, 3\}$ (all odd $m \ge 3$ or $m \ge 5$) and $h = m - 3$ (odd $m \ge 5$ with $9 \nmid m$).
