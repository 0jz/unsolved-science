# Negative Answers to Questions 8.10, 8.11, and 8.12 (`ARXM-30199`)

**Source:** Xiaoquan Xu and Dongsheng Zhao, *Some open problems on well-filtered spaces and sober spaces*, Section 8 (*Strong $d$-spaces*), `arXiv:2005.00539v1`.

> **Scope notice:** This submission settles Questions **8.10**, **8.11**, and **8.12** in Section 8 of `arXiv:2005.00539v1` (compiled LaTeX labels `strong d-space prod question`, `strong d-space function question`, `super H-sober reflective question`; referenced as Q8.9–Q8.11 in the problem prompt). Remaining open questions in Sections 3–7 and 9 are outside the scope of this submission and are not claimed.

---

## Summary of Results

All three questions in Section 8 are settled **negatively**:

1. **Question 8.10 (Products of strong $d$-spaces):** Neither finite products $X \times Y$ nor general $T_0$ topological products $\prod_{i \in I} X_i$ of strong $d$-spaces need be strong $d$-spaces.
2. **Question 8.11 (Pointwise convergence function spaces):** If $X$ is a $T_0$ space and $Y$ is a strong $d$-space, the space $\mathbf{Top}_0(X, Y)$ equipped with the topology of pointwise convergence need not be a strong $d$-space.
3. **Question 8.12 (Reflectivity of $\mathbf{S\text{-}Top}_d$):** The full subcategory $\mathbf{S\text{-}Top}_d$ of all strong $d$-spaces is **not** reflective in $\mathbf{Top}_0$.

---

## Mathematical Proof

### 1. Component Spaces $X_0$ and $\Sigma P$

- Let $\mathbb{N}_\infty := \mathbb{N} \cup \{\infty\}$ with standard order $0 < 1 < 2 < \cdots < \infty$, and let $X_0 := \Sigma(\mathbb{N}_\infty)$ be its Scott space (nonempty opens are $\uparrow k = \{n : k \le n\} \cup \{\infty\}$). Every nonempty directed family in $X_0$ either has a maximum element or contains $\uparrow k \cap \mathbb{N}$ cofinally with $\bigcap_k \uparrow k = \{\infty\}$; hence $X_0$ is a countable sober (therefore strong $d$-)space.
- Let $P := \{a, b\} \cup \{z_n : n \in \mathbb{N}\}$ be the poset with the sole strict relations $a < z_n$ and $b < z_n$ for every $n \in \mathbb{N}$, and let $\Sigma P$ be its Scott space. Since every directed subset of $P$ is bounded/finite, $\Sigma P$ has the Alexandroff upper-set topology, is $T_0$, and has no infinite strictly directed sets without maximum; hence $\Sigma P$ is a countable strong $d$-space.

### 2. Counterexample to Question 8.10

Consider the product $X_0 \times \Sigma P$ and:
- the directed family $D := \{(n, a) : n \in \mathbb{N}\}$,
- the point $x_0 := (0, b)$,
- the open set $U := \bigcup_{n \in \mathbb{N}} \bigl(\uparrow n \times \{z_n\}\bigr) \subseteq X_0 \times \Sigma P$.

Every Scott-open neighborhood $W \ni (\infty, z)$ meets $\uparrow n \times \{z_n\}$ or contains $\{\infty\} \times \{z_n : n \in \mathbb{N}\}$ cleanly, and for each $n \in \mathbb{N}$,
$$\uparrow (n, a) \cap \uparrow (0, b) = (\uparrow n) \times \{z_k : k \in \mathbb{N}\},$$
whose intersection over all $n \in \mathbb{N}$ is
$$\bigcap_{n \in \mathbb{N}} \bigl(\uparrow (n, a) \cap \uparrow (0, b)\bigr) = \{\infty\} \times \{z_k : k \in \mathbb{N}\} \subseteq U.$$
Yet for every $m \in \mathbb{N}$, the witness $(m, z_{m+1})$ belongs to $\uparrow (m, a) \cap \uparrow (0, b)$ and lies outside $U$ (since $z_{m+1} = z_k \implies k = m+1 > m$, so $m \notin \uparrow (m+1)$). Thus $\bigcap_{d \in D} (\uparrow d \cap \uparrow x_0) \subseteq U$ holds while $\uparrow d \cap \uparrow x_0 \not\subseteq U$ for every $d \in D$, so $X_0 \times \Sigma P$ is not a strong $d$-space (and identically for the indexed product $\prod_{i \in \mathrm{Bool}} X_i$ with $X_{\mathrm{false}} = X_0, X_{\mathrm{true}} = \Sigma P$).

### 3. Counterexample to Question 8.11

Take the discrete $T_0$ space $X = \{0, 1\}$ and the disjoint union $Y_0 := X_0 \sqcup \Sigma P$. As a topological disjoint union of two strong $d$-spaces, $Y_0$ is a strong $d$-space. Lifting $(n, a)$ and $(0, b)$ to characteristic pairs $f_n(0)=\iota_0(n), f_n(1)=\iota_1(a)$ and $g_0(0)=\iota_0(0), g_0(1)=\iota_1(b)$ in $\mathbf{Top}_0(X, Y_0)$ produces a directed family $\{f_n\}_{n \in \mathbb{N}}$ and point $g_0$ with open set
$$\mathcal{U} := \bigcup_{n \in \mathbb{N}} \bigl\{h : X \to Y_0 \mid h(0) \in \iota_0(\uparrow n) \text{ and } h(1) = \iota_1(z_n)\bigr\}$$
such that $\bigcap_{n \in \mathbb{N}} (\uparrow f_n \cap \uparrow g_0) \subseteq \mathcal{U}$ while no $n$ satisfies $\uparrow f_n \cap \uparrow g_0 \subseteq \mathcal{U}$. Hence $\mathbf{Top}_0(X, Y_0)$ is not a strong $d$-space.

### 4. Refutation of Question 8.12

By Proposition 8.9 of `arXiv:2005.00539v1`, any retract in $\mathbf{Top}_0$ of a strong $d$-space is a strong $d$-space. If $\mathbf{S\text{-}Top}_d$ were reflective in $\mathbf{Top}_0$ with reflection $\eta_Z : Z \to R(Z)$, then applying the universal property to the two projections $p_1 : Z \to X_0$ and $p_2 : Z \to \Sigma P$ out of $Z = X_0 \times \Sigma P$ yields continuous lifts $\tilde{p}_1 : R(Z) \to X_0$, $\tilde{p}_2 : R(Z) \to \Sigma P$, and hence a continuous retraction $r := (\tilde{p}_1, \tilde{p}_2) : R(Z) \to X_0 \times \Sigma P$ satisfying $r \circ \eta_Z = \mathrm{id}_{X_0 \times \Sigma P}$. Then $X_0 \times \Sigma P$ would be a retract of $R(Z) \in \mathbf{S\text{-}Top}_d$ and therefore a strong $d$-space, contradicting Question 8.10.

---

## Formal & Computational Verification

- **Lean 4.36.0 (`Init`-only) formal proof:** `artifacts/brean0-strong-d-spaces-prod-fn-reflective/Solution.lean` (`276` declarations, standard axioms `{propext, Classical.choice, Quot.sound}` only):
  - `twoSpaces_all_strongDSpace`, `piSpace_twoSpaces_not_strongDSpace`
  - `question_8_10_answer`, `question_8_10_binary_counterexample`
  - `Y0_isStrongDSpace`, `pointwise_DiscreteBool_Y0_not_strongDSpace`, `question_8_11_answer`
  - `no_strongDSpace_reflection_of_counterexample`, `question_8_12_answer`
- **Python exact verifier:** `artifacts/brean0-strong-d-spaces-prod-fn-reflective/verify.py` (exact finite truncations and prefix checks).

```bash
python3 submissions/solutions/ARXM-30199/artifacts/brean0-strong-d-spaces-prod-fn-reflective/verify.py
python3 tools/lean_check.py --require-compile submissions/solutions/ARXM-30199/artifacts/brean0-strong-d-spaces-prod-fn-reflective/Solution.lean
```
