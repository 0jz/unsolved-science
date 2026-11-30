# Independent Audit Brief — `PHYS-0001` Non-Abelian `(2,4)`-Lifted Product `[[1100, 226, 8]]`

## 1. Claim Summary (Anti-Loophole Scoped)

- **Target Problem**: `PHYS-0001` (*Optimal fault-tolerance thresholds for low-connectivity quantum LDPC codes*)
- **Contribution Type**: `reduction` (+40 pts; intentionally **not** `solution` and **not** `PHYS-0001.M1`, because `M1` specifies bivariate bicycle codes and full `PHYS-0001` additionally requires Stim circuit-level threshold and asymptotic $d \ge O(\sqrt{n})$ family scaling).
- **Constructed Code**: `[[1100, 226, 8]]` CSS qLDPC code over the non-Abelian group $G = \mathbb{Z}_{11} \rtimes \mathbb{Z}_5$ ($|G| = 55$, action $r = 3 \bmod 11$):
  - Check weight: **$6 \le 6$**
  - Qubit degree: **$4$**
  - Encoding rate: **$k/n = 226/1100 \approx 0.2055 \ge 0.15$**
  - Exact distance: **$d = d_X = d_Z = 8$** (exceeding the existing merged `[[72, 12, 6]]` BB code in both rate and distance, and bypassing the Abelian BB rate-distance cap noted in `ihatesas-m2-threshold-rate-bound.json`).

## 2. Construction

Let $G = \mathbb{Z}_{11} \rtimes \mathbb{Z}_5$ with $(a_1, b_1)(a_2, b_2) = (a_1 + 3^{b_1} a_2 \bmod 11, b_1 + b_2 \bmod 5)$, encoded as $a \cdot 5 + b \in \{0, \dots, 54\}$.
Choose $2 \times 4$ base matrices over $\mathbb{F}_2[G]$:
- $A = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 7 & 18 & 50 \end{pmatrix}$, $B = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 37 & 2 & 26 \end{pmatrix}$.

Define $L(A) \in \mathbb{F}_2^{2M \times 4M}$ via left multiplication $L(s)_{s h, h} = 1$, and $R(B) \in \mathbb{F}_2^{2M \times 4M}$ via right multiplication $R(t)_{h t, h} = 1$. Since $L(s) R(t) = R(t) L(s)$ and $R(t)^T = R(t^{-1})$ for all $s, t \in G$:
$$H_X = \begin{bmatrix} L(A) \otimes I_4 & I_2 \otimes R(B)^T \end{bmatrix}, \qquad H_Z = \begin{bmatrix} I_4 \otimes R(B) & L(A)^T \otimes I_2 \end{bmatrix}$$
satisfy $H_X H_Z^T = 0 \pmod 2$ identically over $\mathbb{F}_2$.

## 3. Exact Proof that $d = 8$ (Target of Independent Audit)

Upper bound $d_X \le 8, d_Z \le 8$: exhibited directly by `verifiers/phys-0001-qldpc/verify.py` (`d_X = 8, d_Z = 8`).

Lower bound $d_X \ge 8$ (and symmetrically $d_Z \ge 8$ by swapping $A \leftrightarrow B$):
Write any $x = (X, Y) \in \ker(H_Z)$ with blocks $X_{c_1, c_2} \in \mathbb{F}_2[G]$ ($c_1, c_2 \in \{0..3\}$) and $Y_{r_1, r_2} \in \mathbb{F}_2[G]$ ($r_1, r_2 \in \{0, 1\}$). For each $c_1 \in \{0..3\}$, $H_Z x = 0$ gives two equations in $\mathbb{F}_2[G]$:
1. ($r_2 = 0$): $\sum_{c_2=0}^3 X_{c_1, c_2} = Y_{0,0} + A[1, c_1]^{-1} Y_{1,0}$
2. ($r_2 = 1$): $\sum_{c_2=0}^3 X_{c_1, c_2} B[1, c_2] = Y_{0,1} + A[1, c_1]^{-1} Y_{1,1}$

Assume $0 < |X| + |Y| \le 7$. Let $w_{r_2} = |Y_{0, r_2}| + |Y_{1, r_2}|$.
- **Parity**: Comparing Hamming-weight parities of (1) and (2) for any $c_1$ yields $|X_{c_1, \cdot}| \equiv w_0 \equiv w_1 \pmod 2$. Hence $|Y| = w_0 + w_1$ is **even**, and $|X| = \sum_{c_1=0}^3 |X_{c_1, \cdot}|$ is **even**.
- **Case $|Y| = 0$**: Each $c_1$ slice independently satisfies $R(B) X_{c_1, \cdot} = 0$. Since the 4-regular bipartite Cayley graph of $R(B)$ has exact girth $8$ (verified in `generate_and_certify_d8.py`), every nonzero $X_{c_1, \cdot}$ has weight $\ge 8$, contradicting $|X| \le 7$.
- **Case $|Y| = 2$ with $(w_0, w_1) \in \{(2, 0), (0, 2)\}$**:
  - If one of $Y_{0, r}, Y_{1, r}$ has weight $2$ and the other is $0$, every $c_1 \in \{0..3\}$ has nonzero RHS of weight $2$, forcing $|X_{c_1, \cdot}| \ge 2$ for all 4 slices $\implies |X| \ge 8$.
  - If $|Y_{0, r}| = |Y_{1, r}| = 1$, since the 4 elements $A[1, c_1]$ are distinct, $Y_{0, r} + A[1, c_1]^{-1} Y_{1, r} = 0$ holds for at most **one** $c_1$. The remaining $\ge 3$ slices each have RHS weight $2$, forcing $|X_{c_1, \cdot}| \ge 2 \implies |X| \ge 6 \implies |X| + |Y| \ge 8$.
- **Case $|Y| = 2$ with $(w_0, w_1) = (1, 1)$**: Every slice has odd $|X_{c_1, \cdot}| \ge 1$. Since $|X| \le 5$ and $|X|$ is even, necessarily $|X| = 4$ (exactly one nonzero element per $c_1$). `certify_case_3b_x` exhaustively enumerates all valid $(r_{1,0}, r_{1,1}, y_0, y_1, f)$ and proves every solution (440 total) lies in $\mathrm{span}(H_X)$ (`non_stab = 0`).
- **Case $|Y| = 4$**:
  - $(w_0, w_1) \in \{(3, 1), (1, 3)\}$: odd parity forces $|X_{c_1, \cdot}| \ge 1$ for all 4 slices $\implies |X| \ge 4 \implies |X| + |Y| \ge 8$.
  - $(w_0, w_1) = (2, 2)$: for each $r_2$, at most 1 slice cancels; even if two different slices cancel in $r_2 = 0$ and $r_2 = 1$, at least 2 slices (in fact $\ge 3$ unless both cancel at the same $c_1$) have nonzero even RHS $\implies |X| \ge 6 \implies |X| + |Y| \ge 10$.
  - $(w_0, w_1) \in \{(4, 0), (0, 4)\}$: if $|Y_{0, r}| = |Y_{1, r}| = 2$, the equation $a^{-1} \{v_1, v_2\} = \{u_1, u_2\}$ has at most **two** solutions $a \in \{v_1 u_1^{-1}, v_1 u_2^{-1}\}$, so at most 2 of the 4 distinct $A[1, c_1]$ cancel. The remaining $\ge 2$ slices have RHS weight $\ge 2 \implies |X| \ge 4 \implies |X| + |Y| \ge 8$. (All other splits $(4,0),(3,1),(1,3),(0,4)$ of $w_r=4$ have nonzero RHS for all 4 slices $\implies |X| \ge 8$.)
- **Case $|Y| = 6$**: $|X| \le 1$ and $|X|$ even forces $|X| = 0$. Then $Y_{\cdot, r} \in \ker(L(A)^T)$ for both $r \in \{0, 1\}$. Since $\mathrm{rank}(L(A)) = 109 = 2M - 1$ (graph is connected), the unique nonzero vector in $\ker(L(A)^T)$ is the all-ones vector of weight $2M = 110 > 6$, contradiction.

Therefore, no non-stabilizer X-logical (and symmetrically Z-logical) of weight $\le 7$ exists, proving **$d = 8$ exactly**.

## 4. Audit Checklist for Codex

1. Verify every case of the $|X| + |Y| \le 7$ proof above for any hidden loophole (especially $(w_0, w_1) = (2, 2)$, $(4, 0)$, and Case 3b's enumeration completeness in `generate_and_certify_d8.py`).
2. Verify that `generate_and_certify_d8.py` faithfully matches the matrix layout of `H_X` and `H_Z` in `certify_case_3b_x` / `certify_case_3b_z` (no index transposition bug).
3. Verify Anti-Loophole compliance: is `contribution_type: "reduction"` honest and appropriate, and are all caveats (no Stim threshold yet, single finite code rather than asymptotic family) stated clearly?
