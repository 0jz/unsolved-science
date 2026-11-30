# Resolution of Open Problem 16 in `ARXM-30146` (arXiv:1407.2380v1)

## Problem Statement

In Gerhard Larcher, *"Discrepancy estimates for sequences: new results and open problems"* (arXiv:1407.2380v1, Section 4, Open Problem 16), the following open problem is posed:

> **Open Problem 16.** Let $c$ be maximal such that for every sequence $(x_n)_{n \ge 0}$ in $[0, 1)$ we have
> $$D_N^* \ge c \frac{\log N}{N}$$
> for infinitely many $N$.
> Improve the best until now known bounds $0.06015\ldots \le c \le 0.222\ldots$ for $c$.

Here $D_N^* = \sup_{\alpha \in [0, 1]} \left|\frac{A_N(\alpha)}{N} - \alpha\right|$ is the one-dimensional star discrepancy of the first $N$ terms of the sequence, where $A_N(\alpha) = \#\{0 \le n < N : x_n < \alpha\}$.

## Main Result

We prove that the one-dimensional star discrepancy constant $c^* = \sup\{c \in \mathbb{R} : \text{every sequence in } [0,1) \text{ satisfies } D_N^* \ge c \frac{\log N}{N} \text{ for infinitely many } N \ge 1\}$ satisfies:

$$c^* \ge \frac{187}{4200 \log 2} \approx 0.0642342792\ldots > 0.0642 > 0.06015\ldots$$

strictly improving Béjian's (1982) lower bound $0.06015\ldots$.

Moreover, using the base-$2$ van der Corput sequence, we prove that the set of valid universal lower-bound constants is bounded above (by $4$), establishing rigorously that $c^* = \sup\{\cdots\}$ is well-defined and satisfies the stated strict inequality.

## Attribution & Literature Context

The method builds on the work of P. Liardet (1979), R. Tijdeman & G. Wagner (1980), and G. Larcher's subsequent paper *"On the star discrepancy of sequences in the unit interval"* (arXiv:1407.2094 / *Journal of Complexity* 31(3), 2015, pp. 474–485; see also Larcher & Puchhammer, arXiv:1511.03869, 2015). Larcher introduced the slope-variation constraint ("Condition A") on the piecewise-linear functions
$$f(x) = \max_{n \in A_2} D_n(x) - \max_{n \in A_0} D_n(x), \qquad g(x) = \min_{n \in A_2} D_n(x) - \min_{n \in A_0} D_n(x)$$
to sharpen the Liardet–Tijdeman–Wagner lower bound.

### Direct Dual-Potential Proof (Zero Compactness, Exact Integer Base $a = 4$)

Rather than relying on compactness/existence of a variational minimizer $f^{**}$ (and noting that in the intermediate slope regime $\frac{5}{2}t \le h \le \frac{7}{2}t$ the optimal area function $\frac{th}{2} - \frac{t^2}{8}$ is concave in $t$, so equal-length symmetry does not hold unconditionally), we give a completely direct, elementary proof using exact integer base $a = 4$ (eliminating all rounding errors in $N = 4^t$) and an explicit piecewise-quadratic dual potential $\Psi : \mathbb{R} \to \mathbb{R}$ with Lagrange multiplier $\lambda = \frac{1}{5}$:

$$\Psi(y) = \begin{cases}
\dfrac{y^2}{4} - \dfrac{y}{10} & \text{if } 0 \le y \le \dfrac{1}{5}, \\[6pt]
\min\!\left(\dfrac{y^2}{6} - \dfrac{y}{15} - \dfrac{1}{300},\; \dfrac{y^2}{8} - \dfrac{y}{20} - \dfrac{1}{600}\right) & \text{if } y > \dfrac{1}{5}, \\[6pt]
-\dfrac{y^2}{6} - \dfrac{y}{15} & \text{if } -\dfrac{1}{5} \le y < 0, \\[6pt]
-\dfrac{y^2}{8} - \dfrac{y}{20} + \dfrac{1}{600} & \text{if } y < -\dfrac{1}{5}.
\end{cases}$$

## Proof Overview

1. **Oscillation Splitting (`oscillation_split`)**: For $A = [1, 4M]$, $A_0 = [1, M]$, and $A_2 = [3M+1, 4M]$,
   $$\max_A D_n - \min_A D_n \ge \frac{1}{2}(\max_{A_2} D_n - \min_{A_2} D_n) + \frac{1}{2}(\max_{A_0} D_n - \min_{A_0} D_n) + \frac{1}{2}|f| + \frac{1}{2}|g|.$$

2. **Bilipschitz Condition A (`max_sub_max_bilipschitz`, `min_sub_min_bilipschitz`)**: On any closed interval $[a, b]$ containing no sequence points $y_i$, each $D_k(x) = c_k - k x$ is affine. Partitioning $[a, b]$ at the finitely many pairwise intersections of lines from $A_0 \cup A_2$, the active indices $k_2(x) \in A_2$ and $k_0(x) \in A_0$ are both antitone in $x$. Consequently, the local slope magnitude $p(x) = k_2(x) - k_0(x) \in [2M, 4M]$ varies by at most $M$ across $[a, b]$, so there exists $q_0 \in [2M, 3M]$ with
   $$q_0(y - x) \le F(x) - F(y) \le (q_0 + M)(y - x) \qquad \forall a \le x \le y \le b.$$
   The identical bound for $G = \min_{A_2} - \min_{A_0}$ follows in 5 lines via $G(x) = -\widetilde{F}(-x)$.

3. **Per-Arc Integral Bound (`integral_bilipschitz_abs`)**: For any continuous $F$ on $[a, b]$ satisfying Bilipschitz Condition A with $q_0 \in [2M, 3M]$, splitting at $x^* = a + (h - q_0(b-a))/M$ (and at a zero $z \in [a, b]$ via IVT when $F(a) > 0 > F(b)$) and applying the exact sum-of-squares algebraic inequality `quad_bound_shift` yields
   $$M \int_a^b |F(x)|\,dx - \frac{1}{5} M (b - a) \ge \Psi(F(a)) + \Psi(-F(b)).$$

4. **Per-Vertex Coupling and Summing (`block_integral_lower_bound`)**: Partitioning $[0, 1]$ at $0 = t_0 < t_1 < \dots < t_K = 1$ (the sorted elements of $\{0, 1\} \cup \{y_0, \dots, y_{4M-1}\}$), summing the per-arc bound over $r = 0, \dots, K-1$, and cyclically reindexing $\sum_r (\Psi(u_r) + \Psi(-d_r)) = \sum_r (\Psi(u_r) + \Psi(-d_{r-1 \bmod K}))$, every vertex jump $u_r - d_{r-1 \bmod K} \ge m_1(t_r)$ satisfies
   $$\Psi(u_r) + \Psi(-d_{r-1 \bmod K}) \ge \frac{19}{2100} m_1(t_r) - \frac{1}{50} m_{02}(t_r)$$
   by `Psi_pair_ge_one`, `Psi_pair_nonneg`, and `Psi_zero` (handling coinciding points and $0 \notin \{y_i\}$ uniformly). Summing $\sum m_1 = 2M$ and $\sum m_{02} = 2M$ gives
   $$\int_0^1 |f(x)|\,dx \ge \frac{1}{5} + 2 \cdot \frac{19}{2100} - 2 \cdot \frac{1}{50} = \frac{187}{1050}, \qquad \int_0^1 |g(x)|\,dx \ge \frac{187}{1050}.$$

5. **Base-4 Recursion and Conclusion (`block_oscillation_lower_bound`, `star_discrepancy_lower_bound_exact`, `open_problem_16_resolved`)**: By shift invariance of $D_{s+k} - D_s$ and induction on $t$,
   $$\int_0^1 \left(\max_{1 \le n \le 4^t} D_n(\alpha) - \min_{1 \le n \le 4^t} D_n(\alpha)\right) d\alpha \ge \frac{187}{1050} t.$$
   Hence for every $t$ there exists $n \in [1, 4^t]$ with $n D_n^* \ge \frac{187}{2100} t \ge \frac{187}{4200 \log 2} \log n$. Choosing $t > \frac{2100}{187} M$ forces $n \ge M$ (since $k D_k^* \le k$), proving `isValidStarDiscrepancyLowerBound (187 / (4200 * Real.log 2))`.

6. **Well-Definedness of `starDiscrepancyConstant` (`bddAbove_validStarDiscrepancyLowerBounds`)**: For the base-2 van der Corput sequence `vdc`, splitting into even and odd indices yields $|D_N(\text{vdc}, \alpha)| \le \frac{k}{2} + 1$ for all $N \le 2^k$, implying $c \le 4$ for every valid lower-bound constant $c$.

## Formal Verification

The complete Lean 4 formalization in `Solution.lean` (Lean v4.36.0 + Mathlib v4.36.0) compiles cleanly and passes `tools/lean_check.py` with zero `sorry`, zero custom axioms, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Key formalized theorems in namespace `ARXM30146`:
- `star_discrepancy_lower_bound_exact : isValidStarDiscrepancyLowerBound (187 / (4200 * Real.log 2))`
- `star_discrepancy_lower_bound_numeric : isValidStarDiscrepancyLowerBound (642 / 10000)`
- `open_problem_16_resolved : (6015 / 100000 : ℝ) < (642 / 10000 : ℝ) ∧ (642 / 10000 : ℝ) < 187 / (4200 * Real.log 2) ∧ 187 / (4200 * Real.log 2) ≤ starDiscrepancyConstant`
