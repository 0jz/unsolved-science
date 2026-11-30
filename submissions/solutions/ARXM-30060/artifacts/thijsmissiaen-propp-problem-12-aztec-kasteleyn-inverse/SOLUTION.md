# Solution to Propp's Problem 12 (`ARXM-30060`)

## Target Problem

From James Propp, *"Twenty Open Problems in Enumeration of Matchings"*, arXiv:math/9801060v3 (December 9, 1996; revised September 2, 1998):

> Consider the Kasteleyn matrix $K_n$ for the Aztec diamond of order $n$, in which every other vertical domino has its sign flipped (that is, the corresponding $1$'s in the bipartite adjacency matrix are replaced by $-1$'s).
>
> **Problem 12:** Show that the sum of the entries of the matrix inverse of $K_n$ is
> $$\frac{(n-1)(n+3)}{2} - 2^{n-1} + 2.$$
> *(This formula works for $n=1$ through $n=8$.)*

### Literature Context and Attribution

In Propp's follow-up survey *"Enumeration of Matchings: Problems and Progress"* (MSRI Publications Vol. 38, 1999; arXiv:math/9904150), the exact sign convention is clarified as negating every vertical domino whose white square lies above its black square (or, equivalently by $180^\circ$ rotation, every vertical domino with its black square above its white square), and related inverse-Kasteleyn methods of Harald Helfgott (see also Helfgott's thesis / arXiv:math/0007136) and Rick Kenyon / David Wilson are noted. Here we present a completely self-contained, elementary algebraic proof using Krawtchouk generating polynomials and iterated forward differences, and formalize the full theorem for all $n \ge 1$ in Lean 4 (`Solution.lean`) with zero `sorry`s and only standard axioms.

---

## Complete Proof

### 1. Coordinates and Kasteleyn Matrix

Model the Aztec diamond $AD_n$ of order $n \ge 1$ as the set of unit squares $(x, y) \in \mathbb{Z}^2$ satisfying
$$n - 1 \le x + y \le 3n - 1, \qquad -n \le x - y \le n.$$
Its $2n$ horizontal rows have lengths $2, 4, \dots, 2n, 2n, \dots, 4, 2$, for a total of $2n(n+1)$ squares. Under the standard checkerboard coloring
$$W_n = \{(x,y) \in AD_n : x+y \equiv 0 \pmod 2\}, \qquad B_n = \{(x,y) \in AD_n : x+y \equiv 1 \pmod 2\},$$
we have $|W_n| = |B_n| = n(n+1)$. The Kasteleyn matrix $K_n \in \mathbb{Q}^{W_n \times B_n}$ has entries
$$(K_n)_{w,b} = \begin{cases} 1 & \text{if } b - w \in \{(1,0), (-1,0), (0,-1)\}, \\ -1 & \text{if } b - w = (0,1) \text{ (white above black)}, \\ 0 & \text{otherwise.} \end{cases}$$
Around every $2 \times 2$ square face, exactly one of the two vertical edges has a white square above a black square, so the product of the four edge weights around every face is $-1$ (Kasteleyn's clockwise-odd condition; verified in `kasteleynWeight_face_prod`).

### 2. $45^\circ$ Rotated Coordinates and Block Bidiagonal Form

Let $\rho_n(x, y) = (x, y)$ if $n$ is odd and $\rho_n(x, y) = (2n - 1 - x, y)$ if $n$ is even. The reflection $\rho_n$ maps $AD_n$ onto itself and preserves $(K_n)_{w,b}$ (since horizontal edges both have weight $+1$ and vertical orientation is unchanged). Define bijections
$$\phi_W : \{0,\dots,n\} \times \{0,\dots,n-1\} \xrightarrow{\sim} W_n, \qquad (r, s) \mapsto \rho_n(r + s,\, n - 1 + r - s),$$
$$\phi_B : \{0,\dots,n-1\} \times \{0,\dots,n\} \xrightarrow{\sim} B_n, \qquad (p, q) \mapsto \rho_n(p + q,\, n + p - q).$$
In these coordinates, $K_n$ becomes the block bidiagonal matrix $K_{\mathrm{rot}}$ whose action on $v = (v_0, \dots, v_{n-1})$ with $v_p : \{0, \dots, n\} \to \mathbb{Q}$ is
$$(K_{\mathrm{rot}} v)_{r, s} = (v_{r, s+1} - v_{r, s}) + (v_{r-1, s} + v_{r-1, s+1}) \qquad (0 \le r \le n,\; 0 \le s < n),$$
with the boundary convention $v_{-1, \cdot} \equiv 0$ and $v_{n, \cdot} \equiv 0$. Equivalently, writing $(\Delta f)(s) = f(s+1) - f(s)$ and $(A f)(s) = f(s) + f(s+1)$:
$$\Delta v_0 = b_0, \qquad A v_{r-1} + \Delta v_r = b_r \;\; (1 \le r < n), \qquad A v_{n-1} = b_n.$$

### 3. Invertibility of $K_n$ via Iterated Forward Differences

Suppose $K_{\mathrm{rot}} u = 0$. Since $\Delta$ and $A$ commute:
- $\Delta^1 u_0 = 0$;
- for $1 \le r < n$, $\Delta^{r+1} u_r = \Delta^r (\Delta u_r) = -\Delta^r (A u_{r-1}) = -A(\Delta^r u_{r-1}) = 0$ by induction on $r$.

Since $r + 1 \le n$ for every $0 \le r < n$, it follows that $(\Delta^n u_r)(0) = 0$ for all $0 \le r < n$.

Now we prove $u_r \equiv 0$ by downward induction on $r = n-1, n-2, \dots, 0$:
- At $r = n - 1$, $A u_{n-1} = 0$.
- For $r < n - 1$, the inductive hypothesis gives $u_{r+1} \equiv 0$, so $A u_r = -\Delta u_{r+1} = 0$.

In both cases, $u_r(s+1) = -u_r(s)$ for all $0 \le s < n$. A direct induction on $k \le n$ shows $(\Delta^k u_r)(q) = (-2)^k u_r(q)$ whenever $k + q \le n$. Evaluating at $k = n, q = 0$ yields
$$0 = (\Delta^n u_r)(0) = (-2)^n u_r(0) \implies u_r(0) = 0 \implies u_r \equiv 0.$$
Thus $\ker(K_{\mathrm{rot}}) = \{0\}$, so for any orderings of $W_n$ and $B_n$ the square matrix $K_n \in \mathbb{Q}^{n(n+1) \times n(n+1)}$ is invertible ($\det K_n \ne 0$).

### 4. Explicit Krawtchouk Solution to $K_{\mathrm{rot}} v = \mathbf{1}$

For $0 \le q \le n$, define the Krawtchouk generating polynomial
$$P_q(X) = (1 + X)^{n-q} (1 - X)^q \in \mathbb{Q}[X], \qquad c_n(k, q) := [X^k] P_q(X).$$
Then:
1. **Recurrence:** For $0 \le q < n$, $(1+X) P_{q+1}(X) = (1-X) P_q(X)$. Comparing coefficients of $X^{k+1}$ gives
   $$c_n(k+1, q+1) - c_n(k+1, q) + c_n(k, q) + c_n(k, q+1) = 0.$$
2. **Boundary values:** $c_n(0, q) = P_q(0) = 1$, and $c_n(n+1, q) = 0$ since $\deg P_q \le n$.

Define
$$v(p, q) := \frac{1 - c_n(p+1, q)}{2} \qquad (0 \le p < n,\; 0 \le q \le n).$$
Substituting into $(K_{\mathrm{rot}} v)_{r, s}$:
- For $r = 0$: $v(0, s+1) - v(0, s) = \tfrac{1}{2}(c_n(1, s) - c_n(1, s+1)) = \tfrac{1}{2}(c_n(0, s) + c_n(0, s+1)) = \tfrac{1+1}{2} = 1$.
- For $1 \le r < n$: $(K_{\mathrm{rot}} v)_{r, s} = 1 - \tfrac{1}{2}(c_n(r+1, s+1) - c_n(r+1, s) + c_n(r, s) + c_n(r, s+1)) = 1$.
- For $r = n$: $v(n-1, s) + v(n-1, s+1) = 1 - \tfrac{1}{2}(c_n(n, s) + c_n(n, s+1)) = 1 + \tfrac{1}{2}(c_n(n+1, s+1) - c_n(n+1, s)) = 1$.

Hence $K_{\mathrm{rot}} v = \mathbf{1}$ identically!

### 5. Exact Sum via Column Sums of $K_{\mathrm{rot}}$

For every column $(p, q)$ of $K_{\mathrm{rot}}$:
- If $q = 0$, the non-zero entries in column $(p, 0)$ are $-1$ at $(p, 0)$ and $+1$ at $(p+1, 0)$, summing to $0$.
- If $0 < q < n$, the four non-zero entries are $+1, -1, +1, +1$, summing to $2$.
- If $q = n$, the two non-zero entries are $+1$ at $(p, n-1)$ and $+1$ at $(p+1, n-1)$, summing to $2$.

Summing $(K_{\mathrm{rot}} v)_{r,s} = 1$ over all $n(n+1)$ white squares $(r, s)$ and exchanging the order of summation gives
$$n(n+1) = \sum_{r,s} (K_{\mathrm{rot}} v)_{r,s} = \sum_{p=0}^{n-1} \sum_{q=0}^{n} \left(\sum_{r,s} (K_{\mathrm{rot}})_{(r,s),(p,q)}\right) v(p,q) = 2 \sum_{p=0}^{n-1} \sum_{q=1}^{n} v(p,q),$$
whence
$$\sum_{p=0}^{n-1} \sum_{q=0}^{n} v(p,q) = \frac{n(n+1)}{2} + \sum_{p=0}^{n-1} v(p, 0).$$
Finally, $P_0(X) = (1 + X)^n$, so evaluating at $X = 1$ gives
$$\sum_{p=0}^{n-1} c_n(p+1, 0) = P_0(1) - P_0(0) = 2^n - 1,$$
and therefore
$$\sum_{p=0}^{n-1} v(p, 0) = \sum_{p=0}^{n-1} \frac{1 - c_n(p+1, 0)}{2} = \frac{n - (2^n - 1)}{2} = \frac{n+1}{2} - 2^{n-1}.$$
Combining the two displays:
$$\sum_{i,j} (K_n^{-1})_{i,j} = \mathbf{1}^\top K_n^{-1} \mathbf{1} = \sum_{p,q} v(p,q) = \frac{n(n+1)}{2} + \frac{n+1}{2} - 2^{n-1} = \frac{(n-1)(n+3)}{2} - 2^{n-1} + 2.$$

Applying the $180^\circ$ rotation $(x, y) \mapsto (2n - 1 - x, 2n - 1 - y)$ preserves $W_n$ and $B_n$ while exchanging the two vertical sign conventions, proving the identical formula when black-on-top vertical dominoes carry $-1$. $\square$

---

## Formalization & Verification

- **`Solution.lean`** (Lean 4.36.0 + Mathlib v4.36.0):
  - `ProppProblem12.kasteleynWeight_face_prod`: proves every $2 \times 2$ face has edge-weight product $-1$.
  - `ProppProblem12.propp_problem_12`: proves `IsUnit K.det` and $\sum_{i,j} (K^{-1})_{i,j} = \frac{(n-1)(n+3)}{2} - 2^{n-1} + 2$ for every $n \ge 1$ and arbitrary bijections `eW : Fin (n * (n + 1)) ≃ WhiteSquare n` and `eB : Fin (n * (n + 1)) ≃ BlackSquare n`.
  - `ProppProblem12.propp_problem_12_alt`: proves the same result under the alternative vertical sign convention (`kasteleynWeightAlt`).
  - Checked with `python tools/lean_check.py Solution.lean`: `[PASS]` with exit code `0`, zero `sorry`s, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **`verify.py`**: independent Python script verifying exact rational matrix inverses $K_n^{-1}$ and $|\det(K_n)| = 2^{n(n+1)/2}$ for $n = 1, \dots, 6$ (both sign conventions) and verifying $K_n v_n = \mathbf{1}$ and $\sum v_n$ for $n = 1, \dots, 15$.
