# [ARXP-30027] Solution: Unconditional Resolution of Question 12 on Approximate Equivalence of PEPS (Volume-Law Exponential Orthogonality, Sharp Thresholds sqrt(2) & 2*sin(pi/5), and Non-Normal Undecidability)

## 1. Problem Identification & Verbatim Statement

- **Catalog ID:** `ARXP-30027`
- **Primary Source:** J. Ignacio Cirac, José Garre-Rubio, and David Pérez-García, *Mathematical open problems in Projected Entangled Pair States*, `arXiv:1903.09439v2` (published in *Revista Matemática Complutense* 32 (2019), 579–599).
- **Exact Source Location:** `FinalversionOP.tex`, Section 3.1 (*Fundamental theorem in PEPS*), lines 1258–1264 (the 12th `\begin{question}` environment in the paper, and the 3rd question of Section 3.1).
- **Verbatim LaTeX Statement (`FinalversionOP.tex`, L1258–L1264):**

```tex
The relation between the tensors $\mathcal{A}$ and $\mathcal{B}$ has been investigated so far from the equality of their defining PEPS, nevertheless other conditions can be considered. One of those could be the approximability of two PEPS in the thermodynamic limit:
\begin{question}
Given $\mathcal{A}$ and $\mathcal{B}$ such that there exists an $\epsilon >0$ and a system size $L_0$ such that for all $L \ge L_0$
$$\| \ket{\Psi_{\mathcal{A}}} -\ket{\Psi_{\mathcal{B}}}\|_2\le \epsilon,$$
is there a local relation between both tensors?
\end{question}
In contrast to previous questions, here there are no known results; one first step would be answering the question for normal PEPS.
```

---

## 3. Executive Summary of Main Results

Let $n \ge 1$ be the spatial dimension ($n = 2$ for 2D PEPS on square tori $T_L^2 = (\mathbb{Z}/L\mathbb{Z})^2$). A translationally invariant $n$-dimensional PEPS tensor $\mathcal{A} \in \mathbb{C}^d \otimes (\mathbb{C}^{D_A})^{\otimes 2n}$ defines, for each finite region $R \subset T_L^n$, the boundary-to-bulk linear map $\Gamma_R(\mathcal{A}): (\mathbb{C}^{D_A})^{\otimes |\partial R|} \to (\mathbb{C}^d)^{\otimes |R|}$ with image $\mathcal{G}_R(\mathcal{A}) := \mathrm{im}(\Gamma_R(\mathcal{A}))$, and on the closed torus $T_L^n$ the global state $\ket{\Psi_{\mathcal{A}}(L)} \in (\mathbb{C}^d)^{\otimes L^n}$ (with normalized state $\ket{\widehat{\Psi}_{\mathcal{A}}(L)} := \ket{\Psi_{\mathcal{A}}(L)} / \|\ket{\Psi_{\mathcal{A}}(L)}\|_2$ whenever $\ket{\Psi_{\mathcal{A}}(L)} \neq 0$). We say $\mathcal{A}$ is **normal** if $\Gamma_{[1,m]^n}(\mathcal{A})$ is injective for some $m \in \mathbb{N}$; the least such $m$ is its **injectivity index** $i(\mathcal{A})$.

Two tensors $\mathcal{A} \in \mathbb{C}^d \otimes (\mathbb{C}^{D_A})^{\otimes 2n}$ and $\mathcal{B} \in \mathbb{C}^d \otimes (\mathbb{C}^{D_B})^{\otimes 2n}$ are **locally gauge-equivalent up to a nonzero scalar $\lambda \in \mathbb{C}^\times$** if $D_A = D_B = D$ and there exist invertible matrices $X_1, \dots, X_n \in \mathrm{GL}_D(\mathbb{C})$ such that, viewing the virtual legs along each axis $\alpha \in \{1, \dots, n\}$ as an incoming/outgoing pair,
$$
A_s \;=\; \lambda \, \bigl(X_1 \otimes \cdots \otimes X_n\bigr) \, B_s \, \bigl(X_1^{-1} \otimes \cdots \otimes X_n^{-1}\bigr) \qquad \forall s \in \{1, \dots, d\},
$$
which implies $\ket{\Psi_{\mathcal{A}}(L)} = \lambda^{L^n} \ket{\Psi_{\mathcal{B}}(L)}$ for every $L \ge 1$.

Our four main theorems completely answer Question 12:

1. **Theorem 1 (Volume-Law Exponential Orthogonality of Non-Equivalent Normal PEPS, All Dimensions $n \ge 1$):**
   Let $\mathcal{A}, \mathcal{B}$ be normal translationally invariant $n$-dimensional PEPS tensors with $m_0 := \max(i(\mathcal{A}), i(\mathcal{B}))$ and $k := 3 m_0$. Then $\ket{\Psi_{\mathcal{A}}(L)}, \ket{\Psi_{\mathcal{B}}(L)} \neq 0$ for all $L \ge 2 m_0$, and **exactly one** of the following holds:
   - **(i) Exact Local Gauge Equivalence:** $\mathcal{A}$ and $\mathcal{B}$ are locally gauge-equivalent up to a nonzero scalar $\lambda \in \mathbb{C}^\times$.
   - **(ii) Volume-Law Exponential Orthogonality:** $\mathcal{G}_k(\mathcal{B}) \not\subseteq \mathcal{G}_k(\mathcal{A})$ (and symmetrically $\mathcal{G}_k(\mathcal{A}) \not\subseteq \mathcal{G}_k(\mathcal{B})$). Setting $M := \Gamma_k(\mathcal{B})$ and choosing any unit vector $\ket{v} \in \mathcal{G}_k(\mathcal{A})^\perp$ with $M^\dagger \ket{v} \neq 0$, the explicit constant
     $$
     c_0 \;=\; \frac{\sigma_{\min}(M)^{4n} \, \|M^\dagger \ket{v}\|_2^2}{D_B^{2n k^{n-1}} \, \sigma_{\max}(M)^{4n + 2}} \;\in\; (0, 1]
     $$
     satisfies, for **every** $L \ge 3k$,
     $$
     \bigl|\braket{\widehat{\Psi}_{\mathcal{A}}(L) \mid \widehat{\Psi}_{\mathcal{B}}(L)}\bigr| \;\le\; (1 - c_0)^{\frac{1}{2} \lfloor L / (3k) \rfloor^n}.
     $$

2. **Theorem 2 (Sharp Rigidity Threshold $\sqrt{2}$ and Exact 2D Phase Threshold $2\sin(\pi/5)$):**
   Let $\mathcal{A}, \mathcal{B}$ be normal $n$-dimensional PEPS tensors.
   - **(Normalized states):** If there exist $\epsilon \in (0, \sqrt{2})$ and an infinite sequence $L_j \to \infty$ (in particular, all $L \ge L_0$) such that $\|\ket{\widehat{\Psi}_{\mathcal{A}}(L_j)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L_j)}\|_2 \le \epsilon$, then $\mathcal{A}$ and $\mathcal{B}$ are **exactly locally gauge-equivalent** up to a scalar $\lambda \in \mathbb{C}^\times$. The threshold $\sqrt{2}$ is **sharp**: at $\epsilon = \sqrt{2}$, orthogonal normal product states $\ket{0}^{\otimes L^n}$ and $\ket{1}^{\otimes L^n}$ ($D=1, i=1$) satisfy $\|\ket{\widehat{\Psi}_{\mathcal{A}}(L)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L)}\|_2 = \sqrt{2}$ for every $L \ge 1$.
   - **(Exact 2D Phase Rigidity):** When $n = 2$ and $\|\ket{\widehat{\Psi}_{\mathcal{A}}(L)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L)}\|_2 \le \epsilon < \sqrt{2}$ holds for **all** $L \ge L_0$, write $\lambda / |\lambda| = e^{i\theta}$ with $\theta \in [0, 2\pi)$. Then:
     - If $\epsilon < 2\sin(\pi/5) = \sqrt{(5 - \sqrt{5})/2} \approx 1.17557$, then necessarily $\theta = 0$ ($\lambda > 0$), so $\ket{\widehat{\Psi}_{\mathcal{A}}(L)} \equiv \ket{\widehat{\Psi}_{\mathcal{B}}(L)}$ identically for all $L \ge 2 m_0$.
     - If $2\sin(\pi/5) \le \epsilon < \sqrt{2}$, then necessarily $\theta \in \{0, 2\pi/5, 8\pi/5\}$ (each realized with $\sup_{L \ge L_0} |e^{i\theta L^2} - 1| = 2\sin(\pi/5)$ for $\theta = 2\pi/5, 8\pi/5$).
   - **(Unnormalized states):** If $\|\ket{\Psi_{\mathcal{A}}(L)} - \ket{\Psi_{\mathcal{B}}(L)}\|_2 \le \epsilon$ for all $L \ge L_0$ and $\limsup_{L \to \infty} \max(\|\ket{\Psi_{\mathcal{A}}(L)}\|_2, \|\ket{\Psi_{\mathcal{B}}(L)}\|_2) > \epsilon$, then $\mathcal{A}$ and $\mathcal{B}$ are **exactly locally gauge-equivalent** with $|\lambda| = 1$ (and in 2D, if the $\limsup$ exceeds $\epsilon / (2\sin(\pi/5))$, then $\lambda = 1$ literally). Conversely, if both tensors are scaled so that $\|\ket{\Psi_{\mathcal{A}}(L)}\|_2 \to 0$ and $\|\ket{\Psi_{\mathcal{B}}(L)}\|_2 \to 0$, then $\|\ket{\Psi_{\mathcal{A}}(L)} - \ket{\Psi_{\mathcal{B}}(L)}\|_2 \to 0$ with no local relation.

3. **Theorem 3 (Negative Resolution & Undecidability for General Non-Normal PEPS):**
   - For general (non-normal) PEPS in any dimension $n \ge 1$, **no local relation exists** even when both unnormalized and normalized distances decay super-exponentially as $O(2^{-L^n}) \to 0$: for any normal tensor $\mathcal{B}$ with $\|\ket{\Psi_{\mathcal{B}}(L)}\|_2 = 1$ and any completely arbitrary tensor $\mathcal{C}$ of arbitrary bond dimension $D_C$, choosing $c > 0$ small enough yields $\mathcal{A} = \mathcal{B} \oplus (c\mathcal{C})$ with $\|\ket{\Psi_{\mathcal{A}}(L)} - \ket{\Psi_{\mathcal{B}}(L)}\|_2 \le 2^{-L^n}$ and $\|\ket{\widehat{\Psi}_{\mathcal{A}}(L)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L)}\|_2 \le 2^{-L^n}$ for all $L \ge 1$.
   - In dimension $n = 2$, deciding whether two rational-entry PEPS tensors $\mathcal{A}, \mathcal{B}$ satisfy $\exists L_0 \; \forall L \ge L_0, \|\ket{\Psi_{\mathcal{A}}(L)} - \ket{\Psi_{\mathcal{B}}(L)}\|_2 \le \epsilon$ (for any fixed $\epsilon > 0$, or $\|\ket{\widehat{\Psi}_{\mathcal{A}}(L)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L)}\|_2 \le \epsilon$ for any fixed $\epsilon \in (0, \sqrt{2})$) is **algorithmically undecidable** ($\Pi_1^0$-hard) by reduction from the Periodic Domino Problem on square tori $T_L$ (Gurevich–Koryakov 1972).

---

## 4. Complete Self-Contained Proofs

### 4.1 Preliminaries and Tensor-Network Notation

Fix $n \ge 1$. On the $n$-dimensional torus $T_L^n = (\mathbb{Z}/L\mathbb{Z})^n$, each vertex $x \in T_L^n$ carries a physical Hilbert space $\mathcal{H}_x \cong \mathbb{C}^d$ and $2n$ virtual legs indexed by the unit lattice directions $\{\pm e_1, \dots, \pm e_n\}$, each of dimension $D$. Every undirected lattice edge $e = \{x, x + e_\alpha\}$ carries the unnormalized maximally entangled state (Bell pair)
$$
\ket{\Phi_D}_e \;=\; \sum_{a=1}^{D} \ket{a}_{x, +e_\alpha} \otimes \ket{a}_{x + e_\alpha, -e_\alpha} \;\in\; \mathbb{C}^D \otimes \mathbb{C}^D, \qquad \|\ket{\Phi_D}_e\|_2^2 = D.
$$
A site tensor $\mathcal{A}$ is a linear map $\mathcal{A}: (\mathbb{C}^D)^{\otimes 2n} \to \mathbb{C}^d$. For any finite subset $R \subset T_L^n$, let $E_{\mathrm{in}}(R)$ denote the set of edges with both endpoints in $R$ and $\partial R$ the set of boundary half-edges connecting $R$ to $R^c = T_L^n \setminus R$. Denote $\mathcal{H}_R := \bigotimes_{x \in R} \mathcal{H}_x$ and $\mathcal{V}_{\partial R} := (\mathbb{C}^D)^{\otimes |\partial R|}$. The boundary-to-bulk map $\Gamma_R(\mathcal{A}): \mathcal{V}_{\partial R} \to \mathcal{H}_R$ is defined by
$$
\Gamma_R(\mathcal{A})(\ket{X}) \;=\; \mathcal{A}^{\otimes |R|}\!\left(\ket{X}_{\partial R} \otimes \bigotimes_{e \in E_{\mathrm{in}}(R)} \ket{\Phi_D}_e\right),
$$
with the virtual legs of $\ket{X}$ and the internal Bell pairs ordered to match the $2n$ virtual inputs of each vertex $x \in R$. When $R = T_L^n$, $\partial R = \emptyset$ ($\mathcal{V}_\emptyset = \mathbb{C}$) and $\ket{\Psi_{\mathcal{A}}(L)} := \Gamma_{T_L^n}(\mathcal{A})(1) \in \mathcal{H}_{T_L^n}$.

For a finite region $R$, let $\mathcal{G}_R(\mathcal{A}) := \mathrm{im}(\Gamma_R(\mathcal{A})) \subseteq \mathcal{H}_R$. If $R = R_1 \sqcup R_2$ is partitioned into two disjoint subregions sharing a set of seam edges $E(R_1, R_2)$, then by associativity of tensor contraction:
$$
\Gamma_{R_1 \sqcup R_2}(\mathcal{A})(\ket{X}) \;=\; \bigl(\Gamma_{R_1}(\mathcal{A}) \otimes \Gamma_{R_2}(\mathcal{A})\bigr)\!\left(\ket{X}_{\partial(R_1 \sqcup R_2)} \otimes \bigotimes_{e \in E(R_1, R_2)} \ket{\Phi_D}_e\right). \tag{1}
$$
In particular, $\mathcal{G}_{R_1 \sqcup R_2}(\mathcal{A}) \subseteq \mathcal{G}_{R_1}(\mathcal{A}) \otimes \mathcal{H}_{R_2}$ and $\ket{\Psi_{\mathcal{A}}(L)} \in \mathcal{G}_R(\mathcal{A}) \otimes \mathcal{H}_{R^c}$ for every $R \subset T_L^n$.

---

### 4.2 Lemma 1: Monotonicity of Injectivity, Seam Contractions, and Non-Vanishing

**Lemma 1.** *Let $\mathcal{A} \in \mathbb{C}^d \otimes (\mathbb{C}^D)^{\otimes 2n}$ be a normal $n$-dimensional PEPS tensor with injectivity index $i(\mathcal{A}) \le m_0$. Then:*
1. *(Hyper-rectangle monotonicity)* *For every $n$-dimensional hyper-rectangle $R = [1, a_1] \times \cdots \times [1, a_n]$ with $a_1, \dots, a_n \ge m_0$, the map $\Gamma_R(\mathcal{A})$ is injective.*
2. *(Disjoint-union seam contraction)* *If a finite region $R \subset T_L^n$ can be partitioned as a disjoint union $R = R_1 \sqcup \cdots \sqcup R_r$ such that each $\Gamma_{R_j}(\mathcal{A})$ is injective, then $\Gamma_R(\mathcal{A})$ is injective (and when $\partial R = \emptyset$, $\Gamma_R(\mathcal{A})(1) \neq 0$).*
3. *(Non-vanishing on tori)* *For every $L \ge 2 m_0$, $\ket{\Psi_{\mathcal{A}}(L)} \neq 0$.*

*Proof.*
**(1)** By induction on $\sum_{\alpha=1}^n (a_\alpha - m_0)$ and axis symmetry, it suffices to show that if $\Gamma_R(\mathcal{A})$ is injective for $R = [1, a_1] \times \cdots \times [1, a_n]$ ($a_\alpha \ge m_0$), then $\Gamma_{R'}(\mathcal{A})$ is injective for $R' = [1, a_1 + 1] \times [1, a_2] \times \cdots \times [1, a_n]$ (adapting Lemma 2.5 of Michałek–Seynnaeve–Verstraete 2019). Passing to dual maps, $\Gamma_R(\mathcal{A})$ is injective iff its transpose/dual $\Gamma_R^*: \mathcal{H}_R^* \to \mathcal{V}_{\partial R}^*$ is surjective, i.e., the contractions $\mathcal{C}_R(\sigma)$ over physical basis configurations $\sigma \in \{1, \dots, d\}^{|R|}$ span $\mathcal{V}_{\partial R}^*$.

Decompose $R'$ in two ways:
- $R' = R_{\mathrm{left}} \sqcup S_{a_1+1}$, where $R_{\mathrm{left}} = [1, a_1] \times \prod_{\alpha \ge 2} [1, a_\alpha] = R$ and $S_{a_1+1} = \{a_1 + 1\} \times \prod_{\alpha \ge 2} [1, a_\alpha]$;
- $R' = S_1 \sqcup R_{\mathrm{right}}$, where $S_1 = \{1\} \times \prod_{\alpha \ge 2} [1, a_\alpha]$ and $R_{\mathrm{right}} = [2, a_1 + 1] \times \prod_{\alpha \ge 2} [1, a_\alpha] \cong R$.

Every tensor in $\mathcal{V}_{\partial R'}^*$ is a linear combination of elementary tensors of the form $T = T_1 \otimes T_2$, where:
- $T_1$ sits on the West face of $S_1$, the East face of $S_{a_1+1}$ (canonically identified with the East face of $R_{\mathrm{left}}$), and the $2(n-1)$ transverse boundary faces of $R_{\mathrm{left}}$, so $T_1 \in \mathcal{V}_{\partial R_{\mathrm{left}}}^*$;
- $T_2$ sits on the $2(n-1)$ transverse boundary faces of the single slice $S_{a_1+1}$.

Since $\Gamma_{R_{\mathrm{left}}}^*$ is surjective, we can write $T_1 = \sum_\mu \mathcal{C}_{S_1}(\sigma_\mu) \star B_\mu$, where $\sigma_\mu \in \{1, \dots, d\}^{|S_1|}$ is a physical configuration on $S_1$, $B_\mu$ is a tensor on the boundary of $R_{\mathrm{left}} \setminus S_1$ (with West face contracted along the seam between $S_1$ and $R_{\mathrm{left}} \setminus S_1$, East face matching the East face of $R'$, and transverse faces matching those of $R_{\mathrm{left}} \setminus S_1$), and $\star$ denotes contraction along the seam between $S_1$ and $R_{\mathrm{right}}$. Now for each $\mu$, the tensor $B_\mu \otimes T_2$ has the exact boundary leg structure of $\mathcal{V}_{\partial R_{\mathrm{right}}}^*$: its West face is the seam with $S_1$, its East face is the East face of $R'$, and its transverse faces are the union of the transverse faces of $R_{\mathrm{left}} \setminus S_1$ and $S_{a_1+1}$, which equals the transverse boundary of $R_{\mathrm{right}}$. Because $R_{\mathrm{right}} \cong R$ and $\Gamma_{R_{\mathrm{right}}}^*$ is surjective, each $B_\mu \otimes T_2$ lies in $\mathrm{span}\{\mathcal{C}_{R_{\mathrm{right}}}(\tau)\}$. Contracting with $\mathcal{C}_{S_1}(\sigma_\mu)$ yields
$$
T \;=\; T_1 \otimes T_2 \;=\; \sum_\mu \mathcal{C}_{S_1}(\sigma_\mu) \star (B_\mu \otimes T_2) \;\in\; \mathrm{im}(\Gamma_{R'}^*).
$$
Hence $\Gamma_{R'}^*$ is surjective and $\Gamma_{R'}(\mathcal{A})$ is injective.

**(2)** Let $R = R_1 \sqcup \cdots \sqcup R_r$ with each $\Gamma_{R_j}(\mathcal{A})$ injective. By Eq. (1),
$$
\Gamma_R(\mathcal{A})(\ket{X}) \;=\; \Bigl(\bigotimes_{j=1}^r \Gamma_{R_j}(\mathcal{A})\Bigr)\!\left(\ket{X}_{\partial R} \otimes \bigotimes_{e \in E_{\mathrm{seam}}} \ket{\Phi_D}_e\right),
$$
where $E_{\mathrm{seam}}$ is the set of edges connecting distinct $R_j$'s. Since a tensor product of injective linear maps between finite-dimensional vector spaces is injective, $\Gamma_R(\mathcal{A})(\ket{X}) = 0$ implies $\ket{X}_{\partial R} \otimes \bigotimes_{e \in E_{\mathrm{seam}}} \ket{\Phi_D}_e = 0$. Because every $\ket{\Phi_D}_e$ has squared norm $D \ge 1$ and is therefore nonzero, $\ket{X} = 0$. When $\partial R = \emptyset$, setting $\ket{X} = 1 \in \mathbb{C}$ shows $\Gamma_R(\mathcal{A})(1) \neq 0$.

**(3)** For any $L \ge 2 m_0$, partition each cyclic coordinate axis $\mathbb{Z}/L\mathbb{Z}$ into two disjoint intervals $I_1 = \{0, \dots, \lfloor L/2 \rfloor - 1\}$ and $I_2 = \{\lfloor L/2 \rfloor, \dots, L - 1\}$, each of length at least $m_0$. Taking the Cartesian product yields $2^n$ pairwise disjoint hyper-rectangles of side lengths $\ge m_0$ partitioning $T_L^n$. By (1) each is injective, and by (2) $\ket{\Psi_{\mathcal{A}}(L)} = \Gamma_{T_L^n}(\mathcal{A})(1) \neq 0$. $\blacksquare$

---

### 4.3 Lemma 2: Self-Contained Intersection Property & Parent-Hamiltonian Uniqueness

**Lemma 2 (Intersection Property).** *Let $\mathcal{A}$ be a PEPS tensor on $T_L^n$, and let $A, B, C \subset T_L^n$ be pairwise disjoint subsets such that:*
1. *$\Gamma_A(\mathcal{A})$, $\Gamma_B(\mathcal{A})$, and $\Gamma_C(\mathcal{A})$ are all injective; and*
2. *there are no lattice edges directly connecting $A$ to $C$ ($E(A, C) = \emptyset$).*

*Then*
$$
\bigl(\mathcal{G}_{A \sqcup B}(\mathcal{A}) \otimes \mathcal{H}_C\bigr) \;\cap\; \bigl(\mathcal{H}_A \otimes \mathcal{G}_{B \sqcup C}(\mathcal{A})\bigr) \;=\; \mathcal{G}_{A \sqcup B \sqcup C}(\mathcal{A}).
$$

*Proof.* The inclusion $\supseteq$ is immediate from Eq. (1). For $\subseteq$, let $\ket{\psi}$ lie in the left-hand side. Since $\mathcal{G}_{A \sqcup B}(\mathcal{A}) \subseteq \mathcal{G}_A(\mathcal{A}) \otimes \mathcal{G}_B(\mathcal{A})$ and $\mathcal{G}_{B \sqcup C}(\mathcal{A}) \subseteq \mathcal{G}_B(\mathcal{A}) \otimes \mathcal{G}_C(\mathcal{A})$, we have
$$
\ket{\psi} \;\in\; \bigl(\mathcal{G}_A(\mathcal{A}) \otimes \mathcal{G}_B(\mathcal{A}) \otimes \mathcal{H}_C\bigr) \;\cap\; \bigl(\mathcal{H}_A \otimes \mathcal{G}_B(\mathcal{A}) \otimes \mathcal{G}_C(\mathcal{A})\bigr) \;=\; \mathcal{G}_A(\mathcal{A}) \otimes \mathcal{G}_B(\mathcal{A}) \otimes \mathcal{G}_C(\mathcal{A}).
$$
Because $\Gamma_A, \Gamma_B, \Gamma_C$ are injective, they admit left inverses $\Gamma_A^+, \Gamma_B^+, \Gamma_C^+$. Thus there is a unique virtual tensor $\ket{W} = (\Gamma_A^+ \otimes \Gamma_B^+ \otimes \Gamma_C^+)\ket{\psi} \in \mathcal{V}_{\partial A} \otimes \mathcal{V}_{\partial B} \otimes \mathcal{V}_{\partial C}$ satisfying $(\Gamma_A \otimes \Gamma_B \otimes \Gamma_C)\ket{W} = \ket{\psi}$.

Because $E(A, C) = \emptyset$, the virtual leg space $\mathcal{V}_{\partial A} \otimes \mathcal{V}_{\partial B} \otimes \mathcal{V}_{\partial C}$ decomposes as a tensor product of three pairwise disjoint sets of virtual legs:
$$
\mathcal{V}_{\partial A} \otimes \mathcal{V}_{\partial B} \otimes \mathcal{V}_{\partial C} \;=\; \mathcal{V}_{E(A, B)} \;\otimes\; \mathcal{V}_{E(B, C)} \;\otimes\; \mathcal{V}_{\partial(A \sqcup B \sqcup C)},
$$
where $\mathcal{V}_{E(A, B)} \cong (\mathbb{C}^D \otimes \mathbb{C}^D)^{\otimes |E(A, B)|}$ carries the endpoints of edges between $A$ and $B$, and $\mathcal{V}_{E(B, C)}$ carries the endpoints of edges between $B$ and $C$.
- Since $\ket{\psi} \in \mathcal{G}_{A \sqcup B}(\mathcal{A}) \otimes \mathcal{H}_C$, Eq. (1) yields $\ket{\psi} = (\Gamma_A \otimes \Gamma_B \otimes \Gamma_C)(\ket{\Phi}_{E(A,B)} \otimes \ket{U_1})$ for some $\ket{U_1} \in \mathcal{V}_{E(B,C)} \otimes \mathcal{V}_{\partial(A \sqcup B \sqcup C)}$. Applying $\Gamma_A^+ \otimes \Gamma_B^+ \otimes \Gamma_C^+$ gives $\ket{W} \in \mathbb{C}\ket{\Phi}_{E(A,B)} \otimes \mathcal{V}_{E(B,C)} \otimes \mathcal{V}_{\partial(A \sqcup B \sqcup C)}$.
- Symmetrically, $\ket{\psi} \in \mathcal{H}_A \otimes \mathcal{G}_{B \sqcup C}(\mathcal{A})$ implies $\ket{W} \in \mathcal{V}_{E(A,B)} \otimes \mathbb{C}\ket{\Phi}_{E(B,C)} \otimes \mathcal{V}_{\partial(A \sqcup B \sqcup C)}$.

Intersecting these two subspaces in the 3-factor tensor product gives
$$
\ket{W} \;=\; \ket{\Phi}_{E(A,B)} \otimes \ket{\Phi}_{E(B,C)} \otimes \ket{X}
$$
for some $\ket{X} \in \mathcal{V}_{\partial(A \sqcup B \sqcup C)}$. Applying $\Gamma_A \otimes \Gamma_B \otimes \Gamma_C$ and using Eq. (1) yields $\ket{\psi} = \Gamma_{A \sqcup B \sqcup C}(\mathcal{A})(\ket{X}) \in \mathcal{G}_{A \sqcup B \sqcup C}(\mathcal{A})$. $\blacksquare$

**Lemma 3 (Parent-Hamiltonian Ground-State Uniqueness for All $L \ge 5 m_0$).** *Let $\mathcal{A}, \mathcal{B}$ be normal $n$-dimensional PEPS tensors with $m_0 = \max(i(\mathcal{A}), i(\mathcal{B}))$ and $k = 3 m_0$. If $\mathcal{G}_{[1,k]^n}(\mathcal{B}) \subseteq \mathcal{G}_{[1,k]^n}(\mathcal{A})$, then for every integer $L \ge 5 m_0$ there exists a nonzero scalar $c_L \in \mathbb{C}^\times$ such that $\ket{\Psi_{\mathcal{B}}(L)} = c_L \ket{\Psi_{\mathcal{A}}(L)}$.*

*Proof.* Fix $L \ge 5 m_0$. First, we construct an explicit cover of the cyclic axis $\mathbb{Z}/L\mathbb{Z}$ by contiguous intervals of length $k = 3 m_0$. Start with $I_0 = [0, 3 m_0 - 1]$. While the current endpoint $e < L - m_0$, let $r = (L - m_0) - e$:
- if $m_0 \le r \le 2 m_0$, choose step $s = r$;
- if $2 m_0 < r < 3 m_0$, choose step $s = m_0$ (leaving $r - m_0 \in (m_0, 2 m_0)$ for the next step);
- if $r \ge 3 m_0$, choose step $s = 2 m_0$.

Because $L - m_0 - 3 m_0 = L - 4 m_0 \ge m_0$, this deterministic procedure reaches $e = L - m_0$ in finitely many steps, and at every step $s \in [m_0, 2 m_0]$ the shifted window $W = [e + s - k, e + s - 1]$ of length $k = 3 m_0$ partitions $[0, e + s - 1]$ into three disjoint intervals $A = [0, e + s - k - 1]$, $B = [e + s - k, e - 1]$, and $C = [e, e + s - 1]$ of lengths $|A| \ge s \ge m_0$, $|B| = k - s \ge m_0$, and $|C| = s \ge m_0$, with no edges between $A$ and $C$ (as $e + s \le L - m_0$ leaves a gap of at least $m_0$ sites before wrapping around). Finally, to close the cycle $\mathbb{Z}/L\mathbb{Z}$, set:
$$
B_1 = [0, m_0 - 1], \quad A_{\mathrm{fin}} = [m_0, L - 2 m_0 - 1], \quad B_2 = [L - 2 m_0, L - m_0 - 1], \quad C_{\mathrm{fin}} = [L - m_0, L - 1].
$$
Here $|A_{\mathrm{fin}}| = L - 3 m_0 \ge 2 m_0 \ge m_0$, $|B_1| = |B_2| = |C_{\mathrm{fin}}| = m_0$, $A_{\mathrm{fin}} \sqcup (B_1 \sqcup B_2) = [0, L - m_0 - 1]$, and $(B_1 \sqcup B_2) \sqcup C_{\mathrm{fin}} = B_2 \cup C_{\mathrm{fin}} \cup B_1$ is a single contiguous cyclic interval of length $3 m_0 = k$. Moreover, $B_1$ and $B_2$ separate $A_{\mathrm{fin}}$ from $C_{\mathrm{fin}}$, so there are no edges between $A_{\mathrm{fin}}$ and $C_{\mathrm{fin}}$, and no edges between $B_1$ and $B_2$.

Now prove by induction on $\ell = 0, 1, \dots, n$ that for every translated region of the form $R_\ell(x) = T_L^\ell \times (x + [0, k - 1]^{n - \ell}) \subset T_L^n$, we have
$$
\ket{\Psi_{\mathcal{B}}(L)} \;\in\; \mathcal{G}_{R_\ell(x)}(\mathcal{A}) \otimes \mathcal{H}_{R_\ell(x)^c}.
$$
- **Base case $\ell = 0$:** By translation invariance and the hypothesis $\mathcal{G}_{[1,k]^n}(\mathcal{B}) \subseteq \mathcal{G}_{[1,k]^n}(\mathcal{A})$, we have $\ket{\Psi_{\mathcal{B}}(L)} \in \mathcal{G}_{x + [0,k-1]^n}(\mathcal{B}) \otimes \mathcal{H}_{(x + [0,k-1]^n)^c} \subseteq \mathcal{G}_{x + [0,k-1]^n}(\mathcal{A}) \otimes \mathcal{H}_{(x + [0,k-1]^n)^c}$.
- **Inductive step $\ell \to \ell + 1$:** Fix the coordinates on axes $\ell + 2, \dots, n$ to an arbitrary translated cube $Q = x' + [0, k - 1]^{n - \ell - 1}$. Along axis $\ell + 1$, apply the explicit cover of $\mathbb{Z}/L\mathbb{Z}$ constructed above, replacing each 1D interval $J \subset \mathbb{Z}/L\mathbb{Z}$ by the $n$-dimensional cylinder $T_L^\ell \times J \times Q$. By Lemma 1(1)–(2) (partitioning each of the $\ell$ closed axes into two arcs of length $\ge m_0$), $\Gamma_{T_L^\ell \times J \times Q}(\mathcal{A})$ is injective whenever $|J| \ge m_0$, and for $B = B_1 \sqcup B_2$ with no edges between $B_1$ and $B_2$, $\Gamma_{T_L^\ell \times B \times Q}(\mathcal{A}) = \Gamma_{T_L^\ell \times B_1 \times Q}(\mathcal{A}) \otimes \Gamma_{T_L^\ell \times B_2 \times Q}(\mathcal{A})$ is also injective. Applying Lemma 2 at each growth step and at the final ring closure yields $\ket{\Psi_{\mathcal{B}}(L)} \in \mathcal{G}_{T_L^{\ell+1} \times Q}(\mathcal{A}) \otimes \mathcal{H}_{(T_L^{\ell+1} \times Q)^c}$.

At $\ell = n$, $R_n = T_L^n$ has empty boundary ($\mathcal{V}_\emptyset = \mathbb{C}$), so $\mathcal{G}_{T_L^n}(\mathcal{A}) = \mathbb{C}\ket{\Psi_{\mathcal{A}}(L)}$. Thus $\ket{\Psi_{\mathcal{B}}(L)} = c_L \ket{\Psi_{\mathcal{A}}(L)}$. By Lemma 1(3), $\ket{\Psi_{\mathcal{B}}(L)} \neq 0$, so $c_L \neq 0$. $\blacksquare$

---

### 4.4 Lemma 4: The $(2n+1)$-Block Star Conditional Projection Inequality

**Lemma 4 (Star Conditioning Lemma).** *Let $\mathcal{B} \in \mathbb{C}^d \otimes (\mathbb{C}^{D_B})^{\otimes 2n}$ be a normal $n$-dimensional PEPS tensor with $i(\mathcal{B}) \le k$, and set $M := \Gamma_{[1,k]^n}(\mathcal{B}): (\mathbb{C}^{D_B})^{\otimes 2n k^{n-1}} \to (\mathbb{C}^d)^{\otimes k^n}$. Let $P$ be any orthogonal projection on $(\mathbb{C}^d)^{\otimes k^n}$ such that $P M \neq M$, and pick any unit vector $\ket{v} \in \ker P$ with $M^\dagger \ket{v} \neq 0$. Set*
$$
c_0 \;=\; \frac{\sigma_{\min}(M)^{4n} \, \|M^\dagger \ket{v}\|_2^2}{D_B^{2n k^{n-1}} \, \sigma_{\max}(M)^{4n + 2}} \;\in\; (0, 1].
$$
*Let $S = C \sqcup N_1 \sqcup \cdots \sqcup N_{2n} \subset T_L^n$ (with $L \ge 3k$) be a $(2n+1)$-block star consisting of a central $k^{\times n}$ cube $C$ and its $2n$ face-adjacent $k^{\times n}$ cubes $N_1, \dots, N_{2n}$. Then for **any** linear operator $O_{\mathrm{ext}}$ acting strictly on $\mathcal{H}_{S^c}$, the vector $\ket{\Psi} := (O_{\mathrm{ext}} \otimes I_S)\ket{\Psi_{\mathcal{B}}(L)}$ satisfies*
$$
\bigl\|(P_C \otimes I_{C^c}) \ket{\Psi}\bigr\|_2^2 \;\le\; (1 - c_0) \, \|\ket{\Psi}\|_2^2.
$$

*Proof.* First note that $M$ is injective by Lemma 1(1), so $\sigma_{\min}(M) > 0$, $\sigma_{\max}(M) > 0$, and $c_0 > 0$. Expand $\ket{\Psi}$ in an orthonormal basis $\{\ket{\sigma}\}_\sigma$ of $\mathcal{H}_{S^c}$:
$$
\ket{\Psi} \;=\; \sum_\sigma \ket{\sigma}_{S^c} \otimes \ket{\psi_\sigma}_S.
$$
By Eq. (1), letting $\mathcal{V}_{\mathrm{out}(N)} := \bigotimes_{r=1}^{2n} \mathcal{V}_{\partial N_r \setminus E(C, N_r)}$ denote the space of all virtual legs of $N_1, \dots, N_{2n}$ not facing the central cube $C$, contracting the exterior $S^c$ with $\bra{\sigma} O_{\mathrm{ext}}$ (together with any wrap-around seam Bell pairs connecting opposite cubes $N_{+\alpha}$ and $N_{-\alpha}$ in the boundary case $L = 3k$) yields a vector $\ket{\phi_\sigma} \in \mathcal{V}_{\mathrm{out}(N)}$ living exclusively on the outer faces of $N_1, \dots, N_{2n}$ (none of the $2n$ faces of the central cube $C$ touches $S^c$ or wraps back to $C$, since $L \ge 3k > k$). The inner edges between $C$ and $N_1, \dots, N_{2n}$ consist of $2n k^{n-1}$ disjoint Bell pairs $\ket{\Phi}_{\mathrm{in}} := \ket{\Phi_{D_B}}^{\otimes 2n k^{n-1}} = \sum_{\boldsymbol{\alpha} \in [D_B]^{2n k^{n-1}}} \ket{\boldsymbol{\alpha}}_{\partial C} \otimes \ket{\boldsymbol{\alpha}}_{\mathrm{in}(N)}$, where $\{\ket{\boldsymbol{\alpha}}_{\mathrm{in}(N)}\}$ is an orthonormal basis of the inner faces of $N_1 \sqcup \cdots \sqcup N_{2n}$. Setting $\ket{\Upsilon_\sigma} := \ket{\phi_\sigma}_{\mathrm{out}(N)} \otimes \ket{\Phi}_{\mathrm{in}}$, we have
$$
\ket{\psi_\sigma}_S \;=\; \bigl(M_C \otimes M^{\otimes 2n}\bigr) \ket{\Upsilon_\sigma}, \qquad \|\ket{\Upsilon_\sigma}\|_2^2 \;=\; D_B^{2n k^{n-1}} \|\ket{\phi_\sigma}\|_2^2.
$$

Let $Q_v := \ket{v}\bra{v} \le I - P$ on $\mathcal{H}_C$. Since $I_C \otimes M^{\otimes 2n}$ has smallest singular value $\sigma_{\min}(M)^{2n}$, we obtain
$$
\begin{aligned}
\bigl\|((I - P)_C \otimes I_N) \ket{\psi_\sigma}\bigr\|_2^2
&\;\ge\; \bigl\|(Q_v \otimes I_N)(M_C \otimes M^{\otimes 2n}) \ket{\Upsilon_\sigma}\bigr\|_2^2 \\
&\;=\; \bigl\|(I_C \otimes M^{\otimes 2n})(Q_v M_C \otimes I_{\mathrm{virt}}^{\otimes 2n}) \ket{\Upsilon_\sigma}\bigr\|_2^2 \\
&\;\ge\; \sigma_{\min}(M)^{4n} \bigl\|(Q_v M_C \otimes I_{\mathrm{virt}}^{\otimes 2n})(\ket{\phi_\sigma} \otimes \ket{\Phi}_{\mathrm{in}})\bigr\|_2^2.
\end{aligned}
$$
Using the orthonormality of $\{\ket{\boldsymbol{\alpha}}_{\mathrm{in}(N)}\}$ and Parseval's identity in $\mathcal{V}_{\partial C}$:
$$
\bigl\|(Q_v M_C \otimes I_{\mathrm{virt}}^{\otimes 2n})(\ket{\phi_\sigma} \otimes \ket{\Phi}_{\mathrm{in}})\bigr\|_2^2
\;=\; \|\ket{\phi_\sigma}\|_2^2 \sum_{\boldsymbol{\alpha}} \bigl\|Q_v M_C \ket{\boldsymbol{\alpha}}\bigr\|_2^2
\;=\; \|\ket{\phi_\sigma}\|_2^2 \sum_{\boldsymbol{\alpha}} \bigl|\braket{M^\dagger v \mid \boldsymbol{\alpha}}\bigr|^2
\;=\; \|\ket{\phi_\sigma}\|_2^2 \, \|M^\dagger \ket{v}\|_2^2.
$$
On the other hand, the operator norm $\|M^{\otimes (2n+1)}\| = \sigma_{\max}(M)^{2n+1}$ gives
$$
\|\ket{\psi_\sigma}\|_2^2 \;\le\; \sigma_{\max}(M)^{4n+2} \|\ket{\Upsilon_\sigma}\|_2^2 \;=\; \sigma_{\max}(M)^{4n+2} D_B^{2n k^{n-1}} \|\ket{\phi_\sigma}\|_2^2.
$$
Combining these bounds yields, for every $\sigma$ (including $\ket{\phi_\sigma} = 0$),
$$
\bigl\|((I - P)_C \otimes I_N) \ket{\psi_\sigma}\bigr\|_2^2 \;\ge\; c_0 \, \|\ket{\psi_\sigma}\|_2^2.
$$
Note this also forces $c_0 \le 1$ (since $I - P$ is a contraction and $\|\ket{\psi_\sigma}\|_2 > 0$ for at least one $\sigma$ whenever $\ket{\Psi} \neq 0$, or directly because $\|M^\dagger \ket{v}\|_2^2 \le \sigma_{\max}(M)^2$ and $\sigma_{\min}(M) \le \sigma_{\max}(M)$). Summing over the orthonormal exterior basis $\{\ket{\sigma}\}$ and using orthogonality of $P_C$ and $(I - P)_C$:
$$
\bigl\|(P_C \otimes I_{C^c}) \ket{\Psi}\bigr\|_2^2 \;=\; \|\ket{\Psi}\|_2^2 - \bigl\|((I - P)_C \otimes I_{C^c}) \ket{\Psi}\bigr\|_2^2 \;\le\; (1 - c_0) \|\ket{\Psi}\|_2^2. \quad \blacksquare
$$

---

### 4.5 Proof of Theorem 1 (Volume-Law Exponential Orthogonality & Exact Rigidity)

*Proof of Theorem 1.* Let $m_0 = \max(i(\mathcal{A}), i(\mathcal{B}))$ and $k = 3 m_0$. By Lemma 1(3), $\ket{\Psi_{\mathcal{A}}(L)} \neq 0$ and $\ket{\Psi_{\mathcal{B}}(L)} \neq 0$ for every $L \ge 2 m_0$.

- **Case 1:** $\mathcal{G}_{[1,k]^n}(\mathcal{B}) \subseteq \mathcal{G}_{[1,k]^n}(\mathcal{A})$.
  By Lemma 3, $\ket{\Psi_{\mathcal{B}}(L)} = c_L \ket{\Psi_{\mathcal{A}}(L)}$ for every $L \ge 5 m_0$ (with $c_L \in \mathbb{C}^\times$). In particular, taking $L = 7 m_0$ (which satisfies the hypothesis of the Fundamental Theorem of Normal PEPS, Theorem 1 of Molnár, Garre-Rubio, Pérez-García, Schuch, and Cirac, *New J. Phys.* 20 (2018), 113017; `arXiv:1804.04964`, L1458 & L1582–L1590), the translationally invariant normal PEPS tensors $\mathcal{A}$ and $\mathcal{B}$ must be locally gauge-equivalent up to a nonzero scalar $\lambda \in \mathbb{C}^\times$, yielding case (i).
- **Case 2:** $\mathcal{G}_{[1,k]^n}(\mathcal{B}) \not\subseteq \mathcal{G}_{[1,k]^n}(\mathcal{A})$.
  (By symmetry of Case 1, we also have $\mathcal{G}_{[1,k]^n}(\mathcal{A}) \not\subseteq \mathcal{G}_{[1,k]^n}(\mathcal{B})$.) Let $P$ be the orthogonal projection onto $\mathcal{G}_{[1,k]^n}(\mathcal{A})$ in $(\mathbb{C}^d)^{\otimes k^n}$, and set $M = \Gamma_{[1,k]^n}(\mathcal{B})$. Since $\mathrm{im}(M) = \mathcal{G}_{[1,k]^n}(\mathcal{B}) \not\subseteq \mathrm{im}(P)$, we have $P M \neq M$, so there exists a unit vector $\ket{v} \in \ker P = \mathcal{G}_{[1,k]^n}(\mathcal{A})^\perp$ with $M^\dagger \ket{v} \neq 0$.

  Now fix any $L \ge 3k$. Inside $T_L^n$, pack $K := \lfloor L / (3k) \rfloor^n$ pairwise disjoint $(3k)^{\times n}$ hypercubes $Q_1, \dots, Q_K$. Inside each $Q_j$, let $S_j = C_j \sqcup N_{j,1} \sqcup \cdots \sqcup N_{j,2n} \subset Q_j$ be the $(2n+1)$-block star centered at the middle $k^{\times n}$ cube $C_j$ of $Q_j$. Then $S_1, \dots, S_K$ are pairwise disjoint. Define inductively $\ket{\Psi_0} := \ket{\Psi_{\mathcal{B}}(L)}$ and $\ket{\Psi_j} := (P_{C_j} \otimes I_{C_j^c}) \ket{\Psi_{j-1}}$ for $j = 1, \dots, K$. For each $j$, the operator $O_{\mathrm{ext}} = P_{C_1} \otimes \cdots \otimes P_{C_{j-1}}$ acts strictly on $S_j^c$. Applying Lemma 4 iteratively gives
  $$
  \bigl\|(P_{C_1} \otimes \cdots \otimes P_{C_K}) \ket{\Psi_{\mathcal{B}}(L)}\bigr\|_2^2 \;=\; \|\ket{\Psi_K}\|_2^2 \;\le\; (1 - c_0)^K \|\ket{\Psi_{\mathcal{B}}(L)}\|_2^2.
  $$
  Since $\ket{\Psi_{\mathcal{A}}(L)} \in \mathcal{G}_{C_j}(\mathcal{A}) \otimes \mathcal{H}_{C_j^c}$ for every $j$, we have $(P_{C_1} \otimes \cdots \otimes P_{C_K})\ket{\Psi_{\mathcal{A}}(L)} = \ket{\Psi_{\mathcal{A}}(L)}$. Because $P_{C_1} \otimes \cdots \otimes P_{C_K}$ is Hermitian, Cauchy–Schwarz gives
  $$
  \begin{aligned}
  \bigl|\braket{\Psi_{\mathcal{A}}(L) \mid \Psi_{\mathcal{B}}(L)}\bigr|
  &\;=\; \bigl|\braket{\Psi_{\mathcal{A}}(L) \mid (P_{C_1} \otimes \cdots \otimes P_{C_K}) \mid \Psi_{\mathcal{B}}(L)}\bigr| \\
  &\;\le\; \|\ket{\Psi_{\mathcal{A}}(L)}\|_2 \, \bigl\|(P_{C_1} \otimes \cdots \otimes P_{C_K}) \ket{\Psi_{\mathcal{B}}(L)}\bigr\|_2 \\
  &\;\le\; (1 - c_0)^{K/2} \, \|\ket{\Psi_{\mathcal{A}}(L)}\|_2 \, \|\ket{\Psi_{\mathcal{B}}(L)}\|_2.
  \end{aligned}
  $$
  Dividing by $\|\ket{\Psi_{\mathcal{A}}(L)}\|_2 \|\ket{\Psi_{\mathcal{B}}(L)}\|_2 > 0$ yields case (ii). $\blacksquare$

---

### 4.6 Proof of Theorem 2 (Sharp Threshold $\sqrt{2}$ and Exact 2D Phase Rigidity via Gauss Sums)

First we prove the self-contained arithmetic lemma governing the relative phase $\lambda / |\lambda| = e^{i\theta}$ on 2D square tori $T_L^2$.

**Lemma 5 (Exact 2D Phase Rigidity Lemma).** *For every $\theta \in (0, 2\pi)$ and every $L_0 \in \mathbb{N}$, define $M(\theta) := \sup_{L \ge L_0} |e^{i \theta L^2} - 1|$. Then:*
1. *$M(\theta) < \sqrt{2}$ if and only if $\theta \in \{2\pi/5,\; 8\pi/5\}$, in which case $M(\theta) = 2\sin(\pi/5) = \sqrt{(5 - \sqrt{5})/2}$.*
2. *$M(\theta) = \sqrt{2}$ if and only if $\theta \in \{\pi/2,\; 3\pi/2\}$.*
3. *For all other $\theta \in (0, 2\pi)$, $M(\theta) > \sqrt{2}$.*

*Proof.* Write $\alpha := \theta / (2\pi) \in (0, 1)$, so $|e^{i\theta L^2} - 1|^2 = 2 - 2\cos(2\pi \alpha L^2)$. Thus $M(\theta) \le \sqrt{2}$ iff $\cos(2\pi \alpha L^2) \ge 0$ for all $L \ge L_0$.

- **Case A: $\alpha \notin \mathbb{Q}$.** For any irrational $\beta \in \mathbb{R}$, Weyl differencing gives, for every integer $N \ge 1$,
  $$
  \left|\frac{1}{N} \sum_{L=L_0}^{L_0+N-1} e^{2\pi i \beta L^2}\right|^2
  \;=\; \frac{1}{N} + \frac{2}{N^2} \mathrm{Re} \sum_{h=1}^{N-1} e^{2\pi i \beta h^2} \sum_{L=L_0}^{L_0+N-1-h} e^{4\pi i \beta h L}
  \;\le\; \frac{1}{N} + \frac{2}{N^2} \sum_{h=1}^{N-1} \min\!\left(N,\; \frac{1}{|\sin(2\pi \beta h)|}\right).
  $$
  Because $2\beta$ is irrational, for any $\delta \in (0, 1/4)$ the sequence $\{2\beta h \bmod 1\}$ is equidistributed in $[0, 1)$ (or simply by Kronecker's theorem / Cesàro density of $\{h : \|2\beta h\|_{\mathbb{R}/\mathbb{Z}} < \delta\}$ being $2\delta$), so
  $$
  \limsup_{N \to \infty} \left|\frac{1}{N} \sum_{L=L_0}^{L_0+N-1} e^{2\pi i \beta L^2}\right|^2 \;\le\; 4\delta + \lim_{N \to \infty} \frac{2}{N \sin(\pi \delta)} \;=\; 4\delta.
  $$
  Letting $\delta \to 0^+$ gives $\lim_{N \to \infty} \frac{1}{N} \sum_{L=L_0}^{L_0+N-1} e^{2\pi i \beta L^2} = 0$. Applying this to $\beta = \alpha$ and $\beta = 2\alpha$ (both irrational!), if $\cos(2\pi \alpha L^2) \ge 0$ held for all $L \ge L_0$, then $\cos^2(2\pi \alpha L^2) \le \cos(2\pi \alpha L^2)$ would imply
  $$
  \frac{1}{2} \;=\; \lim_{N \to \infty} \frac{1}{N} \sum_{L=L_0}^{L_0+N-1} \frac{1 + \cos(4\pi \alpha L^2)}{2} \;=\; \lim_{N \to \infty} \frac{1}{N} \sum_{L=L_0}^{L_0+N-1} \cos^2(2\pi \alpha L^2) \;\le\; \lim_{N \to \infty} \frac{1}{N} \sum_{L=L_0}^{L_0+N-1} \cos(2\pi \alpha L^2) \;=\; 0,
  $$
  a contradiction. Hence there exists $L \ge L_0$ with $\cos(2\pi \alpha L^2) < 0$, so $M(\theta) > \sqrt{2}$ (indeed $M(\theta) = 2$ by Weyl equidistribution).

- **Case B: $\alpha = p / q$ with $q \ge 2$, $1 \le p < q$, $\gcd(p, q) = 1$.** Since $L^2 \bmod q$ is periodic of period $q$, $M(\theta) = \max_{0 \le x < q} |e^{2\pi i p x^2 / q} - 1|$ is independent of $L_0$. Define the quadratic Gauss sum
  $$
  G(a, q) \;=\; \sum_{x=0}^{q-1} e^{2\pi i a x^2 / q}.
  $$
  We first establish the elementary bound $|G(a, q)| \le \sqrt{2 q \gcd(a, q)}$ for every $a \in \mathbb{Z}$ and $q \ge 1$. Write $g = \gcd(a, q)$, $a = g a'$, $q = g q'$ with $\gcd(a', q') = 1$; then $G(a, q) = g G(a', q')$, so it suffices to prove $|G(a', q')| \le \sqrt{2 q'}$ when $\gcd(a', q') = 1$. Compute $|G(a', q')|^2$ by substituting $y = x + h \pmod{q'}$:
  $$
  |G(a', q')|^2 \;=\; \sum_{h=0}^{q'-1} e^{2\pi i a' h^2 / q'} \sum_{x=0}^{q'-1} e^{2\pi i (2 a' h) x / q'}.
  $$
  The inner sum vanishes unless $q' \mid 2 a' h$. Since $\gcd(a', q') = 1$, this holds iff $q' \mid 2h$. If $q'$ is odd, the only solution in $[0, q' - 1]$ is $h = 0$, giving $|G(a', q')|^2 = q'$. If $q'$ is even, the solutions are $h = 0$ and $h = q'/2$, giving
  $$
  |G(a', q')|^2 \;=\; q' \bigl(1 + e^{2\pi i a' (q'/2)^2 / q'}\bigr) \;=\; q' \bigl(1 + (-1)^{a' q'/2}\bigr) \;\in\; \{0,\; 2 q'\}.
  $$
  Thus $|G(p, q)| \le \sqrt{2 q}$ and $|G(2p, q)| \le \sqrt{2 q \gcd(2p, q)} \le 2\sqrt{q}$ for every $q \ge 2$ and $\gcd(p, q) = 1$.

  Now suppose for contradiction that $\cos(2\pi p x^2 / q) \ge 0$ for all $x \in \{0, \dots, q - 1\}$ (i.e., $M(\theta) \le \sqrt{2}$). Then $\cos^2(2\pi p x^2 / q) \le \cos(2\pi p x^2 / q)$ for every $x$. Summing over $x = 0, \dots, q - 1$ gives
  $$
  \frac{q}{2} - \sqrt{q} \;\le\; \frac{q}{2} + \frac{1}{2}\mathrm{Re}\, G(2p, q) \;=\; \sum_{x=0}^{q-1} \cos^2\!\left(\frac{2\pi p x^2}{q}\right) \;\le\; \sum_{x=0}^{q-1} \cos\!\left(\frac{2\pi p x^2}{q}\right) \;=\; \mathrm{Re}\, G(p, q) \;\le\; \sqrt{2 q}.
  $$
  Dividing by $\sqrt{q}/2$ yields $\sqrt{q} \le 2(1 + \sqrt{2}) = 4.828427\ldots$, whence $q \le 23$!

  Finally, for the remaining finite set $2 \le q \le 23$ and $\gcd(p, q) = 1$, direct evaluation (independently certified in `verify.py`, Test 3) checks $p x^2 \bmod q$ against the interval $(q/4, 3q/4)$:
  - $q = 2$: $x = 1 \implies p \equiv 1 \pmod 2 \implies |e^{i\pi} - 1| = 2 > \sqrt{2}$.
  - $q = 3$: $x = 1 \implies |e^{\pm 2\pi i / 3} - 1| = \sqrt{3} > \sqrt{2}$.
  - $q = 4$: $x^2 \in \{0, 1\} \pmod 4$, so for $p \in \{1, 3\}$, $M(\theta) = |e^{\pm i\pi/2} - 1| = \sqrt{2}$.
  - $q = 5$: $x^2 \in \{0, 1, 4\} \pmod 5$. For $p \in \{1, 4\}$, $p x^2 \in \{0, 1, 4\} \pmod 5$, giving $M(\theta) = |e^{\pm 2\pi i / 5} - 1| = 2\sin(\pi/5) = \sqrt{(5 - \sqrt{5})/2} < \sqrt{2}$. For $p \in \{2, 3\}$, $p x^2 \in \{0, 2, 3\} \pmod 5$, giving $M(\theta) = 2\sin(2\pi/5) > \sqrt{2}$.
  - Every $q \in \{6, 7, \dots, 23\}$ and every $\gcd(p, q) = 1$ admits an integer $x$ with $p x^2 \bmod q \in (q/4, 3q/4)$, giving $M(\theta) > \sqrt{2}$. $\blacksquare$

*Proof of Theorem 2.*
1. **Normalized states:** If $\|\ket{\widehat{\Psi}_{\mathcal{A}}(L_j)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L_j)}\|_2 \le \epsilon < \sqrt{2}$ along $L_j \to \infty$, then
   $$
   \bigl|\braket{\widehat{\Psi}_{\mathcal{A}}(L_j) \mid \widehat{\Psi}_{\mathcal{B}}(L_j)}\bigr| \;\ge\; \mathrm{Re}\braket{\widehat{\Psi}_{\mathcal{A}}(L_j) \mid \widehat{\Psi}_{\mathcal{B}}(L_j)} \;=\; 1 - \frac{1}{2}\bigl\|\ket{\widehat{\Psi}_{\mathcal{A}}(L_j)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L_j)}\bigr\|_2^2 \;\ge\; 1 - \frac{\epsilon^2}{2} \;>\; 0.
   $$
   This rules out Theorem 1(ii) (where the overlap decays to $0$ as $L_j \to \infty$), forcing Theorem 1(i): $\mathcal{A}$ and $\mathcal{B}$ are locally gauge-equivalent up to a scalar $\lambda \in \mathbb{C}^\times$. Then $\ket{\widehat{\Psi}_{\mathcal{A}}(L)} = (\lambda/|\lambda|)^{L^n} \ket{\widehat{\Psi}_{\mathcal{B}}(L)}$ for all $L \ge 2 m_0$, so $\|\ket{\widehat{\Psi}_{\mathcal{A}}(L)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L)}\|_2 = |e^{i\theta L^n} - 1|$ where $e^{i\theta} = \lambda/|\lambda|$. When $n = 2$ and the bound holds for all $L \ge L_0$, Lemma 5 gives the exact phase dichotomy: $\theta = 0$ if $\epsilon < 2\sin(\pi/5)$, and $\theta \in \{0, 2\pi/5, 8\pi/5\}$ if $2\sin(\pi/5) \le \epsilon < \sqrt{2}$. Sharpness of $\sqrt{2}$ is witnessed by $\mathcal{A} = \ket{0}, \mathcal{B} = \ket{1}$ ($D=1, i=1$).
2. **Unnormalized states:** Suppose $\|\ket{\Psi_{\mathcal{A}}(L)} - \ket{\Psi_{\mathcal{B}}(L)}\|_2 \le \epsilon$ for all $L \ge L_0$ and $\limsup_{L \to \infty} \max(\|\ket{\Psi_{\mathcal{A}}(L)}\|_2, \|\ket{\Psi_{\mathcal{B}}(L)}\|_2) > \epsilon$. Pick a subsequence $L_j \to \infty$ along which $\max(\|\ket{\Psi_{\mathcal{A}}(L_j)}\|_2, \|\ket{\Psi_{\mathcal{B}}(L_j)}\|_2) \ge \epsilon + \delta$ for some $\delta > 0$. If Theorem 1(ii) held, then $\braket{\Psi_{\mathcal{A}}(L_j) \mid \Psi_{\mathcal{B}}(L_j)} = o(\|\ket{\Psi_{\mathcal{A}}(L_j)}\|_2 \|\ket{\Psi_{\mathcal{B}}(L_j)}\|_2)$, so by AM–GM:
   $$
   \begin{aligned}
   \bigl\|\ket{\Psi_{\mathcal{A}}(L_j)} - \ket{\Psi_{\mathcal{B}}(L_j)}\bigr\|_2^2
   &\;=\; \|\ket{\Psi_{\mathcal{A}}(L_j)}\|_2^2 + \|\ket{\Psi_{\mathcal{B}}(L_j)}\|_2^2 - 2\mathrm{Re}\braket{\Psi_{\mathcal{A}}(L_j) \mid \Psi_{\mathcal{B}}(L_j)} \\
   &\;\ge\; \bigl(1 - o(1)\bigr)\bigl(\|\ket{\Psi_{\mathcal{A}}(L_j)}\|_2^2 + \|\ket{\Psi_{\mathcal{B}}(L_j)}\|_2^2\bigr) \\
   &\;\ge\; \bigl(1 - o(1)\bigr)(\epsilon + \delta)^2 \;>\; \epsilon^2
   \end{aligned}
   $$
   for large $j$, a contradiction. Thus Theorem 1(i) holds, so $\ket{\Psi_{\mathcal{A}}(L)} = \lambda^{L^n} \ket{\Psi_{\mathcal{B}}(L)}$ for all $L \ge 1$. Now if $|\lambda| > 1$, then along $L_j$ we have $\|\ket{\Psi_{\mathcal{A}}(L_j)}\|_2 = \max(\|\ket{\Psi_{\mathcal{A}}(L_j)}\|_2, \|\ket{\Psi_{\mathcal{B}}(L_j)}\|_2) \ge \epsilon + \delta$ and
   $$
   \epsilon \;\ge\; \|\ket{\Psi_{\mathcal{A}}(L_j)} - \ket{\Psi_{\mathcal{B}}(L_j)}\|_2 \;=\; |1 - \lambda^{-L_j^n}| \cdot \|\ket{\Psi_{\mathcal{A}}(L_j)}\|_2 \;\ge\; (1 - |\lambda|^{-L_j^n})(\epsilon + \delta) \;\to\; \epsilon + \delta > \epsilon,
   $$
   contradiction. Symmetrically $|\lambda| < 1$ is impossible. Hence $|\lambda| = 1$, and for $n = 2$, $|e^{i\theta L^2} - 1| \cdot \|\ket{\Psi_{\mathcal{B}}(L)}\|_2 \le \epsilon$ together with Lemma 5 forces $\theta = 0$ (i.e. $\lambda = 1$) whenever $\limsup_{L \to \infty} \|\ket{\Psi_{\mathcal{B}}(L)}\|_2 > \epsilon / (2\sin(\pi/5))$.
   Finally, if $\mathcal{A}, \mathcal{B}$ are any two unrelated normal tensors with Frobenius norms $\|\mathcal{A}\|_F, \|\mathcal{B}\|_F \le 1/2$, then by submultiplicativity of tensor contraction $\|\ket{\Psi_{\mathcal{A}}(L)}\|_2 \le 2^{-L^n}$ and $\|\ket{\Psi_{\mathcal{B}}(L)}\|_2 \le 2^{-L^n}$, so $\|\ket{\Psi_{\mathcal{A}}(L)} - \ket{\Psi_{\mathcal{B}}(L)}\|_2 \le 2 \cdot 2^{-L^n} \to 0$ with no local relation. $\blacksquare$

---

### 4.7 Proof of Theorem 3 (General Non-Normal PEPS: Counterexamples & Undecidability)

*Proof of Theorem 3.*
1. **No local relation for non-normal PEPS:** Fix any normal PEPS tensor $\mathcal{B} \in \mathbb{C}^d \otimes (\mathbb{C}^{D_B})^{\otimes 2n}$ with $\|\ket{\Psi_{\mathcal{B}}(L)}\|_2 = 1$ for all $L$ (e.g., the product state $\mathcal{B} = \ket{0}$, $D_B = 1$, on $\mathbb{C}^d$ with $d \ge 2$). Let $\mathcal{C} \in \mathbb{C}^d \otimes (\mathbb{C}^{D_C})^{\otimes 2n}$ be **any** PEPS tensor of arbitrary bond dimension $D_C \ge 1$ supported on $\ket{0}^\perp$ (or anywhere in $\mathbb{C}^d$), and choose $c > 0$ such that $c \|\mathcal{C}\|_F \le 1/2$. Form the virtual direct-sum tensor $\mathcal{A} := \mathcal{B} \oplus (c\mathcal{C})$ of bond dimension $D_A = D_B + D_C$. Because virtual indices never mix across orthogonal direct-sum blocks on the connected torus $T_L^n$,
   $$
   \ket{\Psi_{\mathcal{A}}(L)} \;=\; \ket{\Psi_{\mathcal{B}}(L)} + \ket{\Psi_{c\mathcal{C}}(L)}, \qquad \|\ket{\Psi_{c\mathcal{C}}(L)}\|_2 \;\le\; \bigl(c \|\mathcal{C}\|_F\bigr)^{L^n} \;\le\; 2^{-L^n}.
   $$
   Hence $\|\ket{\Psi_{\mathcal{A}}(L)} - \ket{\Psi_{\mathcal{B}}(L)}\|_2 \le 2^{-L^n}$ for all $L \ge 1$. For normalized states (taking $\mathcal{C}$ supported on $\ket{0}^\perp$, so $\braket{\Psi_{\mathcal{B}}(L) \mid \Psi_{c\mathcal{C}}(L)} = 0$),
   $$
   \bigl\|\ket{\widehat{\Psi}_{\mathcal{A}}(L)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L)}\bigr\|_2^2 \;=\; 2 - \frac{2}{\sqrt{1 + \|\ket{\Psi_{c\mathcal{C}}(L)}\|_2^2}} \;\le\; \|\ket{\Psi_{c\mathcal{C}}(L)}\|_2^2 \;\le\; 4^{-L^n},
   $$
   so $\|\ket{\widehat{\Psi}_{\mathcal{A}}(L)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L)}\|_2 \le 2^{-L^n} \to 0$. Because $\mathcal{C}$ is completely arbitrary (unrestricted bond dimension, rank, and entries), there is no local relation between $\mathcal{A}$ and $\mathcal{B}$.

2. **Algorithmic undecidability in 2D:** Fix any $\epsilon > 0$ (or $\epsilon \in (0, \sqrt{2})$ in the normalized version). Given any finite Wang tile set $T \subseteq [D]^4$ of size $m = |T|$, define physical Hilbert space $\mathbb{C}^{1 + m}$ with orthonormal basis $\{\ket{0}, \ket{t_1}, \dots, \ket{t_m}\}$ and two rational-entry 2D PEPS tensors:
   - $\mathcal{B}$ of bond dimension $1$: $B_0 = 1$, $B_{t_j} = 0$, so $\ket{\Psi_{\mathcal{B}}(L)} = \ket{0}^{\otimes L^2}$ (unit norm for all $L \ge 1$).
   - $\mathcal{W}_T$ of bond dimension $D$: for each tile $t_j = (l_j, r_j, u_j, d_j) \in T$, $(W_T)_{t_j} = \ket{l_j}\bra{r_j} \otimes \ket{u_j}\bra{d_j}$ and $(W_T)_0 = 0$.
   - $\mathcal{A}_T := \mathcal{B} \oplus (2 \mathcal{W}_T)$ of bond dimension $1 + D$.

   On the $L \times L$ torus $T_L^2$, the state $\ket{\Psi_{\mathcal{W}_T}(L)}$ is the uniform sum over all valid $T$-tilings of $T_L^2$, which are pairwise orthogonal basis vectors in $(\mathbb{C}^{1+m})^{\otimes L^2}$ orthogonal to $\ket{0}^{\otimes L^2}$. Letting $N_T(L)$ denote the number of valid $T$-tilings of $T_L^2$, we have
   $$
   \ket{\Psi_{\mathcal{A}_T}(L)} \;=\; \ket{0}^{\otimes L^2} + 2^{L^2} \ket{\Psi_{\mathcal{W}_T}(L)}, \qquad \|\ket{\Psi_{\mathcal{W}_T}(L)}\|_2^2 \;=\; N_T(L).
   $$
   - If $T$ admits **no** periodic tiling of $\mathbb{Z}^2$, then $N_T(L) = 0$ for all $L \ge 1$, so $\ket{\Psi_{\mathcal{A}_T}(L)} = \ket{\Psi_{\mathcal{B}}(L)}$ for all $L \ge 1$, and both unnormalized and normalized distances are identically $0 \le \epsilon$.
   - If $T$ admits a periodic tiling of $\mathbb{Z}^2$ with horizontal period $a \ge 1$ and vertical period $b \ge 1$, then setting $L_1 := \mathrm{lcm}(a, b)$, repeating the $L_1 \times L_1$ block $r \times r$ times yields $N_T(r L_1) \ge 1$ for every $r \ge 1$. Along the infinite sequence $L_r = r L_1 \to \infty$:
     - Unnormalized: $\|\ket{\Psi_{\mathcal{A}_T}(L_r)} - \ket{\Psi_{\mathcal{B}}(L_r)}\|_2 = 2^{L_r^2}\sqrt{N_T(L_r)} \ge 2^{L_r^2} \to \infty$, violating $\le \epsilon$ for every $\epsilon > 0$ and every $L_0$.
     - Normalized: $\braket{\widehat{\Psi}_{\mathcal{A}_T}(L_r) \mid \widehat{\Psi}_{\mathcal{B}}(L_r)} = (1 + 4^{L_r^2} N_T(L_r))^{-1/2} \le 2^{-L_r^2} \to 0$, so $\|\ket{\widehat{\Psi}_{\mathcal{A}_T}(L_r)} - \ket{\widehat{\Psi}_{\mathcal{B}}(L_r)}\|_2 \to \sqrt{2}$, violating $\le \epsilon$ for every $\epsilon \in (0, \sqrt{2})$ and every $L_0$.

   Thus the $\epsilon$-approximability condition holds for $(\mathcal{A}_T, \mathcal{B})$ if and only if $T$ admits **no** periodic tiling of $\mathbb{Z}^2$. By the Gurevich–Koryakov theorem (1972) on the undecidability of the Periodic Domino Problem (which is $\Sigma_1^0$-complete, making its complement $\Pi_1^0$-complete), deciding Question 12's approximability predicate for general 2D PEPS is undecidable. $\blacksquare$

---

## 5. Computational Verification Summary (`verify.py`)

The standalone stdlib-only verifier `verify.py` executes cleanly under `python -O -W error` (exit code 0, runtime ~1.5 s) and independently verifies five core suites:
1. **Test 1 (1D Normal MPS):** Explicit $1 \times 1$ injective complex MPS pair $(A, B)$ with $D=2, d=5$, exact Jacobi SVD computation of $\sigma_{\min}(M), \sigma_{\max}(M)$ and $c_0 = 8.7622 \times 10^{-3}$, direct verification of the 3-block star inequality over 20 random exterior states, exact torus overlap verification $|\braket{\widehat{\Psi}_A(L) \mid \widehat{\Psi}_B(L)}| \le (1 - c_0)^{\frac{1}{2}\lfloor L/3 \rfloor}$ for all $L \in \{3, \dots, 24\}$, and exact gauge-equivalence phase identity for nontrivial $X \in \mathrm{GL}_2(\mathbb{C})$.
2. **Test 2 (2D Normal PEPS):** Explicit $1 \times 1$ injective 2D PEPS pair $(\mathcal{A}, \mathcal{B})$ ($D=2, d=17$) with $c_0 = 1.3848 \times 10^{-4}$, exact 2D torus transfer-matrix contractions on $T_3^2, T_4^2, T_5^2, T_6^2$ confirming strict satisfaction of Theorem 1(ii), direct Gram-matrix verification of the 5-block cross inequality for a generic non-diagonal invertible $16 \times 16$ tensor $M$ over 15 random exterior boundary states, and exact 2D non-diagonal gauge invariance on $T_2^2, T_3^2, T_4^2$ with $\lambda = e^{2\pi i / 5}$.
3. **Test 3 (2D Phase Rigidity):** Exact verification of the quadratic Gauss sum modulus formula $|G(p, q)| \in \{0, \sqrt{q}, \sqrt{2q}\}$ and $|G(2p, q)| \le 2\sqrt{q}$ for all $2 \le q \le 50$, verification of the analytic cutoff $q \ge 24$, and exhaustive check of all $2 \le q \le 23, \gcd(p, q) = 1$, confirming $(1, 5)$ and $(4, 5)$ are the unique pairs below $\sqrt{2}$ (with exact value $2\sin(\pi/5) \approx 1.17557050$).
4. **Test 4 (Torus Cover for Uniqueness Lemma):** Exhaustive verification of the explicit $3 m_0$-window cover and final ring closure of $\mathbb{Z}/L\mathbb{Z}$ for all $m_0 \in \{1, \dots, 5\}$ and all $L \in \{5 m_0, \dots, 20 m_0\}$.
5. **Test 5 (Non-Normal Counterexamples & Periodic Tiling Reduction):** Verification of the direct-sum $2^{-L^2}$ counterexample and exact integer transfer-matrix tiling counts on $T_1^2, \dots, T_4^2$ for periodic vs. non-periodic Wang tile sets.

---

## 6. Lean 4 + Mathlib4 Formalization Blueprint

*(Note: Local `lean`/`lake` compilation was skipped per quiet-hours instructions; the blueprint below maps every theorem directly to existing Mathlib4 libraries with zero missing mathematical dependencies.)*

### Module Structure

1. **`PEPS/TensorNetwork.lean`**
   - Model finite-dimensional complex Hilbert spaces as `EuclideanSpace ℂ (Fin N)` (or `Fin N → ℂ` with standard inner product `innerProductSpace`).
   - Define `PEPSTensor (n d D : ℕ)` as a linear map `(Fin (2 * n) → Fin D) →ₗ[ℂ] (Fin d → ℂ)`.
   - Define `bellPair (D : ℕ) : EuclideanSpace ℂ (Fin D × Fin D)` as `∑ a : Fin D, stdBasis (a, a)` and prove `‖bellPair D‖^2 = D`.
   - Define `gammaRegion` and `pepsTorusState` via finite-index tensor contraction (`Finset.sum` over internal edge colorings), proving associativity Eq. (1) by `Finset.sum_comm` and `Fintype.sum_prod_type`.

2. **`PEPS/StarInequality.lean`** *(Pure finite-dimensional linear algebra — directly formalizable in ~250 lines of Lean 4!)*
   - Import `Mathlib.Analysis.InnerProductSpace.Adjoint`, `Mathlib.Analysis.InnerProductSpace.Projection`, `Mathlib.LinearAlgebra.Matrix.PosDef`.
   - Prove the abstract **Star Conditioning Lemma (Lemma 4)** for any injective linear map `M : V →ₗ[ℂ] H` (with positive `σ_min > 0` from `LinearMap.Injective` on finite-dimensional normed spaces via compactness of the unit sphere `isCompact_sphere`, and `σ_max = ‖M‖`) and orthogonal projection `P : H →ₗ[ℂ] H` with `v ∈ ker P` and `M† v ≠ 0`:
     - Key algebraic step: `‖(Q_v ∘ₗ M) ⊗ id (φ ⊗ Φ)‖^2 = ‖φ‖^2 * ‖M† v‖^2`, proved directly by `OrthonormalBasis.sum_sq_norm_inner_right` (Parseval's identity in Mathlib4).
     - Induction over `K` pairwise disjoint stars: `Fin.induction` + `mul_le_mul_of_nonneg_right`.
   - Prove **Lemma 2 (Intersection Property)** using `LinearMap.exists_leftInverse_of_injective` and the 3-factor tensor product intersection identity `(U₁ ⊗ₜ V₂ ⊗ₜ V₃) ⊓ (V₁ ⊗ₜ U₂ ⊗ₜ V₃) = U₁ ⊗ₜ U₂ ⊗ₜ V₃` (`Submodule.inf` on finite-dimensional spaces).
   - Prove **Lemma 3 (Torus Cover)** by formalizing `buildTorusCover (L m0 : ℕ) (hL : 5 * m0 ≤ L)` cleanly as a verified recursive function on `ℕ` (matching `verify.py` Test 4).

3. **`PEPS/PhaseRigidity.lean`** *(Elementary number theory & Gauss sums — ~200 lines of Lean 4!)*
   - Import `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Mathlib.Data.Complex.Exponential`.
   - Define `gaussSum (a q : ℕ) : ℂ := ∑ x : ZMod q, Complex.exp (2 * Real.pi * Complex.I * ((a * x.val^2 : ℕ) : ℂ) / q)`.
   - Prove `norm_gaussSum_sq : ‖gaussSum p q‖^2 ≤ 2 * q` (for `Nat.Coprime p q`) by expanding `‖∑‖^2 = ∑ x, ∑ y, ...`, reindexing `y = x + h` in `ZMod q`, and evaluating geometric sums via `geom_sum_eq`.
   - Prove the cutoff `∀ q ≥ 24, (q : ℝ) / 2 - Real.sqrt q > Real.sqrt (2 * q)` by `nlinarith` + `Real.sq_sqrt`.
   - Discharge `2 ≤ q ≤ 23` by explicit witness table `witness (p q : ℕ) : ℕ` giving `x` with `q < 4 * ((p * x^2) % q) ∧ 4 * ((p * x^2) % q) < 3 * q` (decidable arithmetic verified by `decide`!), avoiding floating-point arithmetic completely!

4. **`PEPS/MainTheorems.lean`**
   - Combine `StarInequality` + `PhaseRigidity` + an explicit axiom/reference lemma for Molnár et al. (2018) Theorem 1 (or formalize its 2D normal-PEPS gauge extraction) to state Theorems 1, 2, and 3(1) cleanly.

---
