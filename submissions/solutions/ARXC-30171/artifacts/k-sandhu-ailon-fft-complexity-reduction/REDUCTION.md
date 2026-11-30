# ARXC-30171 Reduction: Formalized Lower Bounds, Potential Barriers, and Factorization for Ailon's FFT Rotation Family $X_\alpha$

**Problem:** `ARXC-30171` — *Complexity of Computing the Fourier Transform and Group Theory* (Nir Ailon, `arXiv:1907.07471v1`, `low_bound_fft_help_wanted.tex`).  
**Contribution type:** `reduction` (formalized in standalone Lean 4.36.0 + Mathlib `v4.36.0` with zero `sorry`, `admit`, `axiom`, or `native_decide`; standard axioms only).  
**Lean proof artifact:** [`AilonFFTComplexityReduction.lean`](./AilonFFTComplexityReduction.lean)

---

## 1. Problem Context (`arXiv:1907.07471v1`)

For an $n \times n$ unitary matrix $F$ with flat entry magnitudes $|F_{ij}|^2 = 1/n$ (specifically the normalized Discrete Fourier Transform or Walsh–Hadamard matrix), Ailon defines the $2n \times 2n$ unitary matrices:
$$G = \begin{pmatrix} 0 & F \\ -F^* & 0 \end{pmatrix}, \qquad X_\alpha = (\cos\alpha) I_{2n} + (\sin\alpha) G,$$
and asks for lower bounds on the minimum number $m = m(X_\alpha)$ of **2-level unitary gates** $R_1, \dots, R_m$ (unitary matrices acting non-trivially on at most 2 coordinates) such that $X_\alpha = R_1 \cdots R_m$, particularly for small $\alpha$ (conjectured $\Omega\!\left(\frac{n \log n}{\log(1/\alpha)}\right)$ at $\alpha = 1/\log n$, and benchmark $\frac{1}{2\sqrt{2}} n \log_2 n$ at $\alpha = \pi/4$).

While Ailon's full asymptotic conjecture at $\alpha = 1/\log n$ remains open, this reduction formalizes five core structural theorems connecting $m(X_\alpha)$, the 1-parameter Lie subgroup $\{X_\alpha\}$, matrix entropy $\Phi(U) = -\sum_{i,j} |U_{ij}|^2 \log_2 |U_{ij}|^2$, entrywise potential barriers, and upper-bound circuit reductions to $F$.

---

## 2. Formalized Results in Lean 4.36.0

All results are proved in namespace `AilonFFTComplexity` inside [`AilonFFTComplexityReduction.lean`](./AilonFFTComplexityReduction.lean):

1. **One-Parameter Unitary Subgroup (`X_mat_unitary`, `X_mat_mul`):**
   - For any unitary $F \in U(n)$, $G^2 = -I_{2n}$ and $G^* = -G$ (`G_mat_sq`, `G_mat_conjTranspose`).
   - Consequently $X_\alpha \in U(2n)$ and $X_\alpha X_\beta = X_{\alpha + \beta}$ for all $\alpha, \beta \in \mathbb{R}$, formalizing Eq. `(030303)` of `arXiv:1907.07471v1`.

2. **Full-Rank Algebraic Lower Bound (`finrank_range_X_mat_sub_one`, `twoLevel_rank_lower_bound`):**
   - Each 2-level unitary $R$ satisfies $\operatorname{rank}(R - I) \le 2$ (`finrank_range_twoLevel_sub_one_le`), and subadditivity under matrix multiplication (`finrank_range_mul_sub_one_le`) yields $\operatorname{rank}(U - I) \le 2m$ for any $m$-gate circuit (`finrank_range_circuit_sub_one_le`).
   - Meanwhile $X_\alpha - I$ is invertible (full rank $2n$) whenever $\cos\alpha \neq 1$, giving the unconditional bound:
     $$m(X_\alpha) \ge n \quad \text{whenever } \cos\alpha \neq 1.$$
   - Note: For tiny $\alpha$ (specifically $\alpha = o(1/\log n)$ or $\alpha = n^{-\omega(1)}$), this $n$ lower bound already exceeds both Ailon's shifted entropy bound $\Omega(\alpha n \log n)$ and the conjectured $\Omega((n \log n)/\log(1/\alpha))$ scaling.

3. **Sharpened Matrix-Entropy Lower Bound (`abs_matEntropy_twoLevel_sub_le`, `matEntropy_X_mat`, `entropy_lower_bound`, `entropy_lower_bound_pi_div_4`):**
   - Formalizing Ailon's columnwise binary-entropy conservation (`abs_entTerm_pair_sub_le`) yields $|\Phi(RM) - \Phi(M)| \le 2$ for every 2-level unitary $R$ and unitary $M$, hence $|\Phi(U M_0) - \Phi(M_0)| \le 2m$ (`abs_matEntropy_circuit_sub_le`).
   - For any flat unitary $F$ ($|F_{ij}|^2 = 1/n$), $\Phi(X_\beta) = 2 n \sin^2\beta \log_2 n + 2 n H_2(\sin^2\beta)$ (`matEntropy_X_mat`).
   - Shifting by $M_0 = X_{\pi/4 - \alpha/2}$ so $X_\alpha M_0 = X_{\pi/4 + \alpha/2}$ cancels the binary-entropy terms $2n H_2(\sin^2\beta)$ identically via $\sin^2(\pi/4+\alpha/2) + \sin^2(\pi/4-\alpha/2) = 1$, leaving $\Phi(X_\alpha M_0) - \Phi(M_0) = 2 (\sin\alpha) n \log_2 n$ and proving:
     $$m(X_\alpha) \ge (\sin\alpha) \, n \log_2 n \quad (\text{for } \sin\alpha \ge 0).$$
   - At $\alpha = \pi/4$, `entropy_lower_bound_pi_div_4` proves $m(X_{\pi/4}) \ge \frac{1}{\sqrt{2}} n \log_2 n$, strictly twice Ailon's $\frac{1}{2\sqrt{2}} n \log_2 n$ benchmark stated in Section 2.3 of `arXiv:1907.07471v1`.

4. **Additive Entrywise Potential Barrier (`additive_potential_barrier`):**
   - Any additive entrywise potential $\Psi_f(U) = \sum_{i,j} f(|U_{ij}|^2)$ with $f(0) = 0$ whose change per 2-level unitary gate is universally bounded by $C$ satisfies
     $$\left| 2^k f(2^{-k}) - f(1) \right| \le k C \quad \text{for all } k \in \mathbb{N},$$
     forcing $f(p) = O(p \log(1/p))$ on dyadic probabilities and explaining why additive entrywise potentials cannot break the $O(\alpha n \log n)$ barrier on $X_\alpha$.

5. **Exact Factorization Reduction (`X_mat_factorization`):**
   - For any unitary $F$,
     $$X_\alpha = \operatorname{diag}(F, I_n) \, J_{\mathrm{rot}}(\alpha) \, \operatorname{diag}(F^*, I_n),$$
     where $J_{\mathrm{rot}}(\alpha) = \begin{pmatrix} (\cos\alpha) I_n & (\sin\alpha) I_n \\ -(\sin\alpha) I_n & (\cos\alpha) I_n \end{pmatrix}$ factors as a product of $n$ disjoint coordinate-pair rotations (`pairRot`), giving the exact reduction $m(X_\alpha) \le 2\, m(F) + n$ (verified numerically for $n=4$ Walsh–Hadamard with $2(4) + 4 = 12$ 2-level unitary gates).
