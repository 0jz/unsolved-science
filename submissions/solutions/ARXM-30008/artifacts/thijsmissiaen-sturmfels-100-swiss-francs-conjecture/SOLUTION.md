# Resolution of Sturmfels's 100 Swiss Francs Conjecture (`ARXM-30008`)

## Target Problem

- **Paper:** Bernd Sturmfels, *Open Problems in Algebraic Statistics*, arXiv:0707.4558v2 (2007), Section 3 ("Maximum Likelihood Estimation"), lines 577–601.
- **Conjecture (The 100 Swiss Francs Conjecture):** Consider the model $\mathcal{M}$ of all strictly positive $4 \times 4$ real matrices $P = (p_{ij})$ of rank at most $2$, and the likelihood function
  $$L(P) = \left(\prod_{i=1}^{4} p_{ii}\right)^{4} \cdot \left(\prod_{i \neq j} p_{ij}\right)^{2} \cdot \left(\sum_{i,j=1}^{4} p_{ij}\right)^{-40}.$$
  Then the rank-$2$ probability matrix
  $$\hat{P} = \frac{1}{40}\begin{pmatrix} 3 & 3 & 2 & 2 \\ 3 & 3 & 2 & 2 \\ 2 & 2 & 3 & 3 \\ 2 & 2 & 3 & 3 \end{pmatrix}$$
  is a global maximum of $L$ over $\mathcal{M}$ (with maximum value $L(\hat{P}) = 3^{24} \cdot 2^{16} / 40^{40}$).

## Literature Attribution

This conjecture was first proved affirmatively by Mingfu Zhu, Guangran Jiang, and Shuhong Gao (*Solving the 100 Swiss Francs Problem*, arXiv:0809.4627, published in *Mathematics in Computer Science* **5** (2011), 195–207) using Lagrange multipliers, symmetry reduction lemmas, and exact polynomial system solving.

In this submission, we present and formally verify in Lean 4 a **new, completely elementary, calculus-free, and Gröbner-basis-free algebraic proof** of the full conjecture (together with its extension to all nonnegative $4 \times 4$ matrices of rank at most $2$).

## Overview of the Elementary Proof

Since $L(P) = F(P)^2$ where
$$F(P) = \frac{\prod_{i=1}^{4}\left(p_{ii}\prod_{j=1}^{4} p_{ij}\right)}{\left(\sum_{i,j=1}^{4} p_{ij}\right)^{20}},$$
it suffices to prove $F(P) \le \frac{3^{12} \cdot 2^8}{40^{20}}$ for every positive $4 \times 4$ matrix $P$ with $\operatorname{rank}(P) \le 2$.

1. **Nonnegative rank-2 factorization (`rank_le_two_factorization`).**
   If all rows of $P$ are multiples of row $0$, then $p_{ij} = a_i c_j$ with $a_i, c_j > 0$, and applying 4-variable AM-GM to $a$ and $c$ immediately gives $F(P) \le 16^{-20} < 3^{12} 2^8 / 40^{20}$ (`rank_one_ineq`).
   Otherwise, pick a row $r_0$ not proportional to row $0$, let $q_j = p_{r_0, j} / p_{0, j}$, and choose $j_{\min}, j_{\max} \in \{0,1,2,3\}$ minimizing and maximizing $q_j$. Since $\operatorname{rank}(P) \le 2$, rows $0$ and $r_0$ span the row space of $P$, and the nonnegative extremal vectors
   $$c_j = q_{j_{\max}} p_{0,j} - p_{r_0,j} \ge 0, \qquad d_j = p_{r_0,j} - q_{j_{\min}} p_{0,j} \ge 0$$
   satisfy $c_{j_{\max}} = d_{j_{\min}} = 0$, $c_j + d_j > 0$, and $p_{ij} = a_i c_j + b_i d_j$ with $a_i, b_i > 0$ for all $i$.

2. **Balanced rescaling and decoupling (`factorized_ineq`).**
   Rescaling $a'_i = a_i / \sum_k a_k$, $b'_i = b_i / \sum_k b_k$, $c'_j = (\sum_k a_k) c_j$, $d'_j = (\sum_k b_k) d_j$, and setting $S = \sum_j (c'_j + d'_j) > 0$,
   $$r_i = \frac{a'_i + b'_i}{2} > 0, \quad u_i = \frac{a'_i - b'_i}{a'_i + b'_i} \in (-1, 1), \quad s_j = \frac{c'_j + d'_j}{S} > 0, \quad v_j = \frac{c'_j - d'_j}{c'_j + d'_j} \in [-1, 1],$$
   we obtain $\sum_i r_i = \sum_j s_j = 1$, $\sum_i r_i u_i = 0$, $\sum_{i,j} p_{ij} = S$, and
   $$p_{ij} = S \, r_i \, s_j \, (1 + u_i v_j).$$
   Let $\bar{v} = \frac{1}{4}\sum_j v_j \in [-1, 1]$. Then $1 + \bar{v} u_i > 0$ and $\sum_i r_i(1 + \bar{v} u_i) = 1$.
   Applying 4-variable AM-GM independently to $(s_j)$ and to $(r_i(1 + \bar{v} u_i))$ gives
   $$\left(\prod_j s_j\right)^5 \le 4^{-20}, \qquad \left(\prod_i r_i(1 + \bar{v} u_i)\right)^5 \le 4^{-20}.$$
   Setting $\delta_{0,j} = v_j - \bar{v}$ and $t_{0,i} = u_i / (1 + \bar{v} u_i)$ yields $\frac{1 + u_i v_j}{1 + \bar{v} u_i} = 1 + t_{0,i} \delta_{0,j} > 0$ and $\sum_j \delta_{0,j} = 0$. If $\delta_0 = 0$, the remaining product is $1 < (6/5)^{12}(4/5)^8$; otherwise rescale $\delta_j = \frac{2}{\sqrt{\sum_k \delta_{0,k}^2}} \delta_{0,j}$ and $t_i = t_{0,i} \frac{\sqrt{\sum_k \delta_{0,k}^2}}{2}$ so that $\sum_j \delta_j = 0$ and $\sum_j \delta_j^2 = 4$.

3. **Linear-weight 5-variable AM-GM (`core_delta_ineq`).**
   Define $c_{ij} = \delta_i^2 + 4 - \delta_i \delta_j$. Since $\delta_i^2 + \delta_j^2 \le 4$ for $i \neq j$ and $c_{ii} = 4$, we have $c_{ij} > 0$ for all $i, j$. Moreover, because $\sum_j \delta_j = 0$ and $\sum_j \delta_j^2 = 4$, the linear term in $t_i$ vanishes identically:
   $$c_{ii}(1 + t_i \delta_i) + \sum_{j=1}^4 c_{ij}(1 + t_i \delta_j) = 4(\delta_i^2 + 5).$$
   Applying 5-variable AM-GM (proved algebraically via Cauchy backward induction from 8-variable AM-GM) to each $i \in \{0,1,2,3\}$ and multiplying over $i$ eliminates all $t_i$ simultaneously, reducing the goal to the pure symmetric polynomial inequality
   $$4^8 \left(\prod_{i=1}^4 (\delta_i^2 + 5)\right)^5 \le 6^{12} \prod_{i=1}^4 \prod_{j=1}^4 (\delta_i^2 + 4 - \delta_i \delta_j).$$

4. **Symmetric polynomial reduction and exact termwise positivity (`prod_c_eq_resRed`, `bounds_from_delta`, `poly_ineq_qu`).**
   With $e_3 = \sum_{i<j<k} \delta_i \delta_j \delta_k$, $r = \delta_0 \delta_1 \delta_2 \delta_3$, $q = e_3^2$, and $u = 1 - r$:
   - Using $a = \delta_0 + \delta_1$, $b = \delta_0 + \delta_2$, $c = \delta_0 + \delta_3$, we have $a^2 + b^2 + c^2 = 4$, $e_3 = abc$, and $4u = a^2 b^2 + a^2 c^2 + b^2 c^2$, giving immediate sum-of-squares proofs of $0 \le u \le 4/3$ and $0 \le q \le \frac{16}{9} u \le 2u$.
   - $\prod_{i=1}^4 (\delta_i^2 + 5) = (36 - u)^2 + 5q$.
   - Reducing $\prod_j (\delta_i^2 + 4 - \delta_i \delta_j)$ modulo $\delta_i^4 - 2\delta_i^2 - e_3 \delta_i + r = 0$ gives the cubic $4\big((64 - 28r) + 28e_3 \delta_i + (112 - 4r)\delta_i^2 + 3e_3 \delta_i^3\big)$, whose product over $i=0,1,2,3$ equals $256 \, \operatorname{resRed}(q, r)$.
   - Dividing both sides by $4^8 = 65536$, the difference $8503056 \, \operatorname{resRed}(q, 1-u) - ((36-u)^2 + 5q)^5$ has leading term $152339935002624\,u$, 15 further nonnegative terms, and 19 negative terms whose worst-case sum on $0 \le u \le 4/3$, $0 \le q \le 2u$ is bounded by $\frac{2670291133150299136}{19683} u < 1.357 \times 10^{14} u$, leaving a strict surplus of over $1.667 \times 10^{13} u \ge 0$.

## Formal Verification

- **Lean file:** `Solution.lean` (Lean 4.36.0 + Mathlib v4.36.0)
- **Main theorems:**
  - `Sturmfels100CHF.sturmfels_100_swiss_francs_conjecture`: proves `P_hat` is strictly positive, sums to $1$, has `P_hat.rank = 2`, and maximizes `likelihood P` over all strictly positive $4 \times 4$ real matrices with `P.rank ≤ 2`.
  - `Sturmfels100CHF.sturmfels_100_swiss_francs_nonneg`: extends the global maximum inequality to all nonnegative $4 \times 4$ real matrices with `P.rank ≤ 2`.
- **Verification output:**
  ```text
  [PASS] Solution.lean
     - axiom audit passed on 92 declarations: only propext, Classical.choice, Quot.sound
  1/1 Lean file(s) passed.
  ```
- **Independent Python check:** `verify.py` verifies exact rational arithmetic for $L(\hat{P})$, the 19-term rational bound, and 2,000 random positive rank-$2$ test matrices.
