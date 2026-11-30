# Refutation of Both Parts of Open Problem 6.1 (*Price of Asynchrony*, `ARXP-30015`)

**Source:** `arXiv:2303.11464v1`, Section 6 (`Sections/ratfish.tex`, Open Problem 6.1, Parts 1 & 2).

> **Scope notice:** Only Open Problem 6.1 in Section 6 is addressed by this submission. All other problems and sections (Sections 1–5 and 7) are outside scope and are not claimed.

---

## Problem Statement

For an $n \times n$ matrix $M$ with spectral radius $\rho(M) = \lambda \in (0, 1)$ (denoted $p(M)$ in `ratfish.tex`) and a bounded delay matrix $\delta \in [k]^{n \times n}$ with zero diagonal, the asynchronous operator $M^{(\delta, \kappa)}$ acts on $x^{(\kappa)} \in \mathbb{R}^{n(k+1)}$ by updating
$$x_i^{(\kappa+1)} = \sum_{j=1}^n M_{ij}\, x_j^{(\kappa - \delta_{ji})}$$
and shifting the history window. Open Problem 6.1 asks:
1. *(Part 1)* Whether $\rho(M^{(\delta)}) \le \lambda^{1/(k+1)}$ (or $< \lambda^{1/2}$? Specifically the conjectured bound vs. $1$ / $\lambda^{1/(k+1)}$); and
2. *(Part 2)* Whether there always exists a function $f(\lambda, k) \in (0, 1)$ bounding $\rho(M^{(\delta)}) \le f(\lambda, k) < 1$ uniformly over all matrices with $\rho(M) = \lambda \in (0,1)$ and all valid delays $\delta \in [k]^{n \times n}$.

---

## Explicit Counterexample Family (`M(λ, k, m)`)

Fix any scalar $\lambda \in (0, 1)$ in an ordered field $F$, any integer $k \ge 1$, and any integer $m \ge 3$ such that $\lambda(2m - \lambda) > 1$ (always achievable by taking $m$ sufficiently large, since $\lambda > 0$). Define the symmetric zero-diagonal delay matrix
$$\delta(k) = \begin{pmatrix} 0 & k \\ k & 0 \end{pmatrix},$$
set
$$\nu := \frac{m - \lambda}{(2m - \lambda)\, m^{2k-1} - 1},$$
and define
$$M(\lambda, k, m) := \begin{pmatrix} \lambda - m & 1 \\ (\lambda - m)(m + \nu) - \lambda\nu & m + \nu \end{pmatrix}.$$

### Proof of Synchronous Spectral Radius ($\rho(M) = \lambda < 1$)
1. From $\lambda(2m - \lambda) > 1$ and $m \ge 3, k \ge 1$, direct ordered-field algebra proves the denominator is strictly positive and $0 < \nu < \lambda < 1$.
2. $\operatorname{tr}(M) = \lambda + \nu$ and $\det(M) = \lambda\nu$, so Cayley–Hamilton gives $(M - \lambda I)(M - \nu I) = 0$. Consequently, over any integral domain extension $K \supseteq F$ (including $\mathbb{C}$), every eigenvalue $\mu$ of $M$ satisfies $(\mu - \lambda)(\mu - \nu) = 0$, i.e. $\mu \in \{\lambda, \nu\}$.
3. Furthermore, $M \begin{pmatrix} 1 \\ m \end{pmatrix} = \lambda \begin{pmatrix} 1 \\ m \end{pmatrix}$, so $\lambda$ is an eigenvalue of $M$. Therefore $\rho(M) = \max(|\lambda|, |\nu|) = \lambda < 1$.

### Proof of Asynchronous Eigenvalue $m \ge 3$
Construct the history vector $v^{(k)} \in F^{2(k+1)}$ with components $v_0^{(t)} = m^t$ and $v_1^{(t)} = (2m - \lambda) m^{t+k}$ for $0 \le t \le k$ (modulo explicit normalization/integer scaling `(15, 261, 5, 87)` at $\lambda = 1/5, k = 1, m = 3$). Because $\delta(k)$ is symmetric ($\delta_{01} = \delta_{10} = k$) with zero diagonal, evaluating $M^{(\delta(k), \kappa)} v^{(k)}$ cancels $(m-\lambda)$ against $\nu$ cleanly to produce exact eigenvalue **$m \ge 3$** for every $\kappa \ge k$. Thus:
$$\rho\bigl(M(\lambda, k, m)^{(\delta(k))}\bigr) \ge m \ge 3 > 1.$$

### Refutation of Both Parts
- **Concrete Part 1 witness ($M_0$ at $\lambda = 1/5, k = 1, m = 3$):** Gives $\nu = 7/41$, $\rho(M_0) = 1/5 < 1$, and asynchronous eigenvalue $3 > 1 > (1/5)^{1/2}$ (disproving Part 1 unconditionally in $\mathbb{Q}$ via `concrete_refutation_part1_ratQ` as well as over any ordered field containing $\sqrt{1/5}$ via `concrete_refutation_part1`).
- **Parametric Part 2 witness:** Since $\mathbb{Q}$ / every Archimedean ordered field allows choosing $m \ge 3$ arbitrarily large with $\lambda(2m - \lambda) > 1$ for *any* $\lambda \in (0, 1)$ and $k \ge 1$, $\rho(M^{(\delta)})$ is unbounded above, refuting Part 2 for every candidate $f(\lambda, k) < 1$ (and indeed any real bound).
- **(Optional normal-form witness $M_A$):** The companion witness $M_A^2 = \frac{1}{25}I_2$ with $\delta_A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ satisfies $\rho(M_A) = 1/5$ and gives $\rho(M_A^{(\delta_A)}) \ge 3$ under both index-order conventions ($\delta_{ij}$ and $\delta_{ji}$), and operator 2-norm check confirms the paper's $p(M)$ means spectral radius.

---

## Formal & Computational Verification

- **Lean 4.36.0 (`Init`-only) formal proof:** `artifacts/brean0-price-of-asynchrony-refutation/Solution.lean` (`546` declarations, standard axioms `{propext, Classical.choice, Quot.sound}` only):
  - `pMat_has_spectral_radius`, `pMat_async_eig`, `M0_async_kappa1_int_eigenvector`
  - `concrete_refutation_part1`, `concrete_refutation_part1_ratQ`
  - `MA_sq_eq`, `MA_all_eigs`, `MA_eig_lam`, `MA_async_eig`
  - `refute_part2_unit_interval`, `refute_part2_archimedean_unbounded`, `refute_part2_ratQ_unbounded`
- **Python exact verifier:** `artifacts/brean0-price-of-asynchrony-refutation/verify.py` (exact `Fraction` checks for Witness 1, Witness 2, 96 parametric $(λ, k, m)$ instances, and operator-2-norm check).

```bash
python3 submissions/solutions/ARXP-30015/artifacts/brean0-price-of-asynchrony-refutation/verify.py
python3 tools/lean_check.py --require-compile submissions/solutions/ARXP-30015/artifacts/brean0-price-of-asynchrony-refutation/Solution.lean
```
