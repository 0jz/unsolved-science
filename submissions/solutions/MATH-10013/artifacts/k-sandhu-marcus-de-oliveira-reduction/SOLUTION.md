# MATH-10013: Exact `n = 2, 3` Proofs & General-`n` Minor-Birkhoff Reduction for the Marcus–de Oliveira Conjecture

**Target:** `MATH-10013` — *Determinantal conjecture on the determinant of the sum of two normal matrices* (Marcus 1973; de Oliveira 1982).

## Problem Statement

Let $A, B \in M_n(\mathbb{C})$ be normal matrices with eigenvalues $a_1, \dots, a_n$ and $b_1, \dots, b_n$. Define the $n!$ permutation products $z_\sigma := \prod_{i=1}^n (a_i + b_{\sigma(i)})$ for $\sigma \in S_n$. The Marcus–de Oliveira conjecture asserts:
$$\det(A + B) \in \operatorname{conv}_{\mathbb{R}}\{z_\sigma : \sigma \in S_n\} \subset \mathbb{C}.$$

## Formalized Results (`MarcusDeOliveiraReduction.lean`, Lean 4.36.0 + Mathlib v4.36.0)

1. **Normal Cartesian & Unitary Diagonalization Reduction (`normal_cartesian_decomposition`, `unitary_diag_sum_det_eq`):**
   Every normal matrix $A$ ($A A^H = A^H A$) decomposes into commuting Hermitian parts $A = H_1 + i H_2$, and for unitarily diagonalizable normal matrices $A = V_A D_a V_A^H$, $B = V_B D_b V_B^H$, setting $U = V_A^H V_B \in U(n)$ gives $\det(A + B) = \det(D_a + U D_b U^H)$.

2. **Complete `n = 2` Proof (`moc_n2_formula`, `moc_n2`):**
   For all $a, b : \mathrm{Fin}\,2 \to \mathbb{C}$ and all $U \in U(2)$, with $t = \|U_{00}\|^2 \in [0, 1]$, we prove the exact identity
   $$\det(D_a + U D_b U^H) = t \cdot z_{\mathrm{id}} + (1 - t) \cdot z_{(0\,1)} \in \operatorname{conv}_{\mathbb{R}}\{z_\sigma\}.$$

3. **Complete `n = 3` Proof via `3 × 3` Birkhoff–von Neumann & Complementary Minors (`birkhoff_three`, `moc_n3`):**
   - `birkhoff_three`: Proves every $3 \times 3$ doubly stochastic real matrix lies in the convex hull of the $6$ permutation matrices (via a 512-case `decide` Hall transversal theorem and strong induction on the support size).
   - `moc_n3`: Uses $U^{\mathrm{adj}} = (\det U) U^H$ and $|\det U| = 1$ for $U \in U(3)$ to equate the $2 \times 2$ principal minors of $B = U D_b U^H$ with the entries $M_{ij} = \|U_{ij}\|^2$ of the doubly stochastic matrix $M$, proving $\det(D_a + U D_b U^H) \in \operatorname{conv}_{\mathbb{R}}\{z_\sigma : \sigma \in S_3\}$ for all $U \in U(3)$.

4. **General-`n` Subset Determinant Expansion, Joint Minor-Polytope Reduction, and Half-Space Characterization (`det_diagonal_add`, `moc_of_minor_convex_weights`, `moc_supporting_halfspace`):**
   - Proves for every $n \in \mathbb{N}$:
     $$\det(\operatorname{diag}(a) + B) = \sum_{S \subseteq \mathrm{Fin}\,n} \Bigl(\prod_{i \notin S} a_i\Bigr) \det(B[S, S]).$$
   - Proves that any convex-hull representation of the minor-modulus-squared vector $(\|\det U[S, T]\|^2)_{|S|=|T|}$ over permutation minor matrices immediately yields $\det(D_a + U D_b U^H) \in \operatorname{conv}_{\mathbb{R}}\{z_\sigma\}$, and characterizes membership via supporting half-spaces $\operatorname{Re}(c \cdot z) \le \max_\sigma \operatorname{Re}(c \cdot z_\sigma)$.

## Independent Computational Verification (`verify_moc_reduction.py`)

Verifies the normal Cartesian decomposition, $n=2$ and $n=3$ exact identities, general-$n$ subset/Cauchy–Binet minor expansions and doubly stochasticity of $M_k(U)$ across $n = 2..5$, and containment for DFT and random $U(n)$ instances at $n = 4, 5$ (plus targeted optimization searches at $n = 5$ finding zero violations above numerical precision).
