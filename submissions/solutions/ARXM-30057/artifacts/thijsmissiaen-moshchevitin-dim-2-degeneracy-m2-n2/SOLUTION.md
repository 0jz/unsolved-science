# Resolution of Moshchevitin's Open Problem on Degeneracy of Dimension ($m = n = 2$)

**Target:** `ARXM-30057` — Nikolay G. Moshchevitin, *On some open problems in Diophantine approximation*, arXiv:1202.4539v5 (2012), **Section 2.2 ("Degeneracy of dimension: $m = n = 2$")**, lines 1046–1079.

**Answer:** **YES.** There exists an explicit rank-1 matrix $\Theta_0 \in \mathbb{R}^{2 \times 2}$ with $\det \Theta_0 = 0$, satisfying condition (6) (as well as its transpose condition $\Theta_0^T \mathbf{y} \notin \mathbb{Z}^2$ for all $\mathbf{y} \in \mathbb{Z}^2 \setminus \{\mathbf{0}\}$, and even $\mathbb{Q}$-linear independence of $\{1, (\Theta_0)_{00}, (\Theta_0)_{01}, (\Theta_0)_{10}, (\Theta_0)_{11}\}$), such that for **both** the supremum norm and the Euclidean norm on $\mathbb{R}^2$, the complete infinite sequence of best Diophantine approximation vectors $\{\mathbf{z}_\nu\}_{\nu \ge 0} \subset \mathbb{Z}^4$ satisfies
$$\dim_{\mathbb{R}} \operatorname{span}_{\mathbb{R}}\{\mathbf{z}_\nu : \nu \ge \nu_0\} = 2$$
for **every** $\nu_0 \in \mathbb{N}$.

---

## 1. Exact Problem Statement

In Section 2 of arXiv:1202.4539v5, for a real $n \times m$ matrix $\Theta$ satisfying condition (6):
$$\Theta \mathbf{x} \notin \mathbb{Z}^n, \qquad \forall \mathbf{x} \in \mathbb{Z}^m \setminus \{\mathbf{0}\},$$
and norms $|\cdot|_*^m$ on $\mathbb{R}^m$ and $|\cdot|_*^n$ on $\mathbb{R}^n$ (primarily the sup-norm $|\cdot|_{\sup}$ or the Euclidean norm $|\cdot|_2$), a nonzero integer vector $\mathbf{z} = (\mathbf{x}, \mathbf{y}) \in \mathbb{Z}^{m+n}$ is a **best approximation vector** if the closed box
$$\{(\mathbf{x}', \mathbf{y}') \in \mathbb{R}^{m+n} : |\mathbf{x}'|_*^m \le |\mathbf{x}|_*^m,\; |\Theta \mathbf{x}' - \mathbf{y}'|_*^n \le |\Theta \mathbf{x} - \mathbf{y}|_*^n\}$$
contains no integer points other than $\mathbf{0}$ and $\pm \mathbf{z}$.

In Section 2.2 ($m = n = 2$), Moshchevitin recalls that if $\det \Theta \neq 0$ and (6) holds then $\dim \operatorname{span}\{\mathbf{z}_\nu : \nu \ge \nu_0\} = 4$, and poses the open question (lines 1074–1078):

> *Does there exist a matrix $\Theta$ (probably, with zero determinant) and satisfying (6) such that for all $\nu_0$ (large enough) one has*
> $$\dim \operatorname{span}\{\mathbf{z}_\nu, \nu \ge \nu_0\} = 2\,?$$

---

## 2. Explicit Construction

Set
$$\varepsilon = \frac{\sqrt{5}}{30}, \qquad \phi = \sqrt{2}, \qquad \lambda = \sqrt{3} - 1 \in (0, 1),$$
and define the rank-1 matrix
$$\Theta_0 = \varepsilon \begin{pmatrix} 1 & -\lambda \\ \phi & -\phi \lambda \end{pmatrix} = \frac{\sqrt{5}}{30} \begin{pmatrix} 1 & 1 - \sqrt{3} \\ \sqrt{2} & \sqrt{2} - \sqrt{6} \end{pmatrix}.$$

For any $\mathbf{x} = (x_0, x_1) \in \mathbb{R}^2$, letting $t = x_0 - \lambda x_1$, we have
$$\Theta_0 \mathbf{x} = \begin{pmatrix} \varepsilon t \\ \varepsilon \phi t \end{pmatrix}.$$

---

## 3. Proof Outline

### Step 1: Determinant and Irrationality Conditions
- **Zero determinant:** $\det \Theta_0 = \varepsilon^2(-\phi\lambda + \phi\lambda) = 0$.
- **Condition (6):** If $\mathbf{x} \in \mathbb{Z}^2 \setminus \{\mathbf{0}\}$ satisfies $\Theta_0 \mathbf{x} = \mathbf{y} \in \mathbb{Z}^2$, then $t = x_0 - (\sqrt{3}-1)x_1 \neq 0$ (as $\sqrt{3} \notin \mathbb{Q}$), hence $y_0 = \varepsilon t \neq 0$ and $\sqrt{2} = \phi = y_1 / y_0 \in \mathbb{Q}$, contradiction.
- **Transpose condition (6\*):** Similarly, $\Theta_0^T \mathbf{y} = \varepsilon(y_0 + \sqrt{2} y_1)(1, -\lambda)^T \notin \mathbb{Z}^2$ for all $\mathbf{y} \in \mathbb{Z}^2 \setminus \{\mathbf{0}\}$ since $\sqrt{2}, \sqrt{3} \notin \mathbb{Q}$.
- **$\mathbb{Q}$-linear independence of $\{1, (\Theta_0)_{00}, (\Theta_0)_{01}, (\Theta_0)_{10}, (\Theta_0)_{11}\}$:** Since $\mathbb{Q}(\sqrt{2}, \sqrt{3}, \sqrt{5})$ has $\mathbb{Q}$-basis $\{1, \sqrt{2}, \sqrt{3}, \sqrt{5}, \sqrt{6}, \sqrt{10}, \sqrt{15}, \sqrt{30}\}$, the five numbers $\{1, \frac{\sqrt{5}}{30}, \frac{\sqrt{5}-\sqrt{15}}{30}, \frac{\sqrt{10}}{30}, \frac{\sqrt{10}-\sqrt{30}}{30}\}$ are linearly independent over $\mathbb{Q}$. This rules out any trivial rational-entry or zero-row degeneracy.

### Step 2: Exclusion of All Vectors with $\mathbf{y} \neq \mathbf{0}$
Let $|\cdot|_*$ denote either $|\cdot|_{\sup}$ or $|\cdot|_2$. Let $\mathbf{z} = (\mathbf{x}, \mathbf{y}) \in \mathbb{Z}^4$ have $\mathbf{x} \neq \mathbf{0}$ and $\mathbf{y} \neq \mathbf{0}$, with $M = |\mathbf{x}|_* \ge 1$ and $\zeta = |\Theta_0 \mathbf{x} - \mathbf{y}|_*$.

1. **Large error ($\zeta \ge 1/2$):** Take $\mathbf{x}' = (1, 0)$ and $\mathbf{y}' = (0, 0)$. Then $|\mathbf{x}'|_* = 1 \le M$, while $|\Theta_0 \mathbf{x}'|_{\sup} = \varepsilon \sqrt{2} < 0.12 < 1/2 \le \zeta$ and $|\Theta_0 \mathbf{x}'|_2 = \varepsilon \sqrt{3} < 0.14 < 1/2 \le \zeta$.
2. **Small error ($\zeta < 1/2$):** Write $t = x_0 - \lambda x_1$, so $|t| \le (1 + \lambda) M$. From $|\varepsilon t - y_0| \le \zeta < 1/2$ and $|\varepsilon \phi t - y_1| \le \zeta < 1/2$, we get $|y_0|, |y_1| < \varepsilon \phi (1 + \lambda) M + 1/2$. Since $\mathbf{y} \in \mathbb{Z}^2 \setminus \{\mathbf{0}\}$, $\max(|y_0|, |y_1|) \ge 1$, forcing $1/2 < \varepsilon \phi (1 + \lambda) M$, and hence
   $$|y_0|, |y_1| < 2 \varepsilon \phi (1 + \lambda) M, \qquad |y_1 + \phi y_0| \le 2 \varepsilon \phi (1 + \phi)(1 + \lambda) M.$$
   Because $\phi = \sqrt{2}$ is a quadratic irrational, $|y_1 - \phi y_0|\,|y_1 + \phi y_0| = |y_1^2 - 2 y_0^2| \ge 1$. On the other hand, eliminating $t$ gives $y_1 - \phi y_0 = \phi(\varepsilon t - y_0) - (\varepsilon \phi t - y_1)$, so $|y_1 - \phi y_0| \le (1 + \phi) \zeta$. Combining these yields the lower bound
   $$\zeta \ge \frac{1}{2 \varepsilon \phi (1 + \phi)^2 (1 + \lambda) M}.$$
3. **Comparison with 1D Dirichlet approximation ($\mathbf{y}' = \mathbf{0}$):**
   - For $|\cdot|_{\sup}$: $M \in \mathbb{Z}_{\ge 1}$. By 1D Dirichlet pigeonhole on $\lambda \in (0, 1)$, there exist $p, q \in \mathbb{Z}$ with $0 \le p \le M$, $1 \le q \le M$, and $|p - \lambda q| < 1/M$. Setting $\mathbf{x}' = (p, q)$ gives $|\mathbf{x}'|_{\sup} \le M$ and
     $$|\Theta_0 \mathbf{x}'|_{\sup} = \varepsilon \phi |p - \lambda q| < \frac{\varepsilon \phi}{M} < \frac{1}{2 \varepsilon \phi (1 + \phi)^2 (1 + \lambda) M} \le \zeta,$$
     since $2(\varepsilon \phi)^2 (1 + \phi)^2 (1 + \lambda) \approx 0.224 < 1$.
   - For $|\cdot|_2$: from $1/2 < \varepsilon \phi (1 + \lambda) M$ we get $M > 2$, so $N = \lfloor M / \sqrt{2} \rfloor \ge 1$ satisfies $\sqrt{2} N \le M$ and $N \ge M / (2\sqrt{2})$. Applying Dirichlet with $N$ yields $\mathbf{x}' = (p, q)$ with $|\mathbf{x}'|_2 \le \sqrt{2} N \le M$ and
     $$|\Theta_0 \mathbf{x}'|_2 = \varepsilon \sqrt{3} |p - \lambda q| < \frac{2\sqrt{6}\,\varepsilon}{M} < \frac{1}{2 \varepsilon \phi (1 + \phi)^2 (1 + \lambda) M} \le \zeta,$$
     since $(2\sqrt{6}\,\varepsilon) \cdot 2\varepsilon \phi (1 + \phi)^2 (1 + \lambda) = \frac{2}{45}\sqrt{3}(1 + \sqrt{2})^2\sqrt{3} = \frac{2}{15}(3 + 2\sqrt{2}) \approx 0.777 < 1$.

In every case, $(\mathbf{x}', \mathbf{0})$ strictly beats $(\mathbf{x}, \mathbf{y})$, so **no best approximation vector can have $\mathbf{y} \neq \mathbf{0}$** (and no vector with $\mathbf{x} = \mathbf{0}$ can satisfy the box condition either, since both $(\mathbf{0}, (1,0))$ and $(\mathbf{0}, (0,1))$ lie in the box).

### Step 3: Infinitude, Uniqueness, and Tail Span Dimension = 2
- For every $R \in \mathbb{N}$, choosing the minimum norm key among nonzero $\mathbf{x} \in \mathbb{Z}^2$ whose error $|\Theta_0 \mathbf{x}|_*$ strictly improves on all nonzero vectors of key $\le R$ produces a best approximation vector $(\mathbf{x}^*, \mathbf{0})$ of key $> R$.
- Ordering the infinite set of attained keys via `Nat.nth` yields the complete (unique up to sign) infinite sequence $\{\mathbf{z}_\nu\}_{\nu \ge 0}$ of best approximation vectors with strictly increasing $M_\nu$ and strictly decreasing $\zeta_\nu$.
- Every $\mathbf{z}_\nu = (\mathbf{x}_\nu, \mathbf{0})$ lies in the 2-dimensional subspace $V_2 = \{(x_0, x_1, 0, 0)\} \subset \mathbb{R}^4$, so $\dim \operatorname{span}\{\mathbf{z}_\nu : \nu \ge \nu_0\} \le 2$.
- Conversely, for any $\nu_0$, $\mathbf{z}_{\nu_0}$ and $\mathbf{z}_{\nu_0 + 1}$ are $\mathbb{R}$-linearly independent: if $\mathbf{x}_{\nu_0 + 1} = \alpha \mathbf{x}_{\nu_0}$, then $M_{\nu_0 + 1} > M_{\nu_0} > 0$ implies $|\alpha| > 1$, which implies $\zeta_{\nu_0 + 1} = |\alpha| \zeta_{\nu_0} > \zeta_{\nu_0}$, contradicting $\zeta_{\nu_0 + 1} < \zeta_{\nu_0}$.
- Therefore $\dim_{\mathbb{R}} \operatorname{span}_{\mathbb{R}}\{\mathbf{z}_\nu : \nu \ge \nu_0\} = 2$ for every $\nu_0 \in \mathbb{N}$.

---

## 4. Formal Verification & Independent Numerical Check

- **Lean 4 formalization:** `Solution.lean` compiles cleanly under Lean 4.36.0 + Mathlib v4.36.0 via `tools/lean_check.py`:
  ```
  [PASS] Solution.lean
     - axiom audit passed on 155 declarations: only propext, Classical.choice, Quot.sound
  ```
  Main theorem: `MoshchevitinDim2.moshchevitin_section_2_2_resolved`.
- **Independent verification:** `verify.py` verifies $\det \Theta_0 = 0$, the exact inequality constants, and exhaustively computes all sup-norm best approximations ($|\mathbf{x}|_{\sup} \le 2000$) and Euclidean-norm best approximations ($|\mathbf{x}|_2 \le 250$), confirming every vector has $\mathbf{y} = (0, 0)$ and consecutive vectors span $\mathbb{R}^2 \times \{\mathbf{0}\}$.
