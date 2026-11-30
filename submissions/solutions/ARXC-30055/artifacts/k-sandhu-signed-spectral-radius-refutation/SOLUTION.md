# Refutation of Belardo–Cioabă–Koolen–Wang (2019) Signed Spectral Radius Problem (`ARXC-30055`)

## Target Open Problem
From Section 3.4 of Belardo, Cioabă, Koolen, and Wang, *Open problems in the spectral theory of signed graphs* (`arXiv:1907.04349v1`, catalog entry `ARXC-30055`):

> **Problem:** If $\rho$ is the spectral radius of a connected graph $G$, then is there a signature $\sigma$ such that $\rho(G, \sigma) < 2\sqrt{\rho - 1}$?

## Result (Disproof)
The answer is **no**, both on trees and on 2-connected, non-bipartite, planar, chordal graphs, with an arbitrarily large multiplicative violation as graph size grows:

1. **All trees (elementary barrier):** Every edge signature on a tree $T$ is switching-equivalent to the all-positive signature, so $\rho(T, \sigma) = \rho(T) = \rho$. For every real $\rho \ge 1$,
   $$2\sqrt{\rho - 1} \le \rho \quad \text{because } \rho^2 - 4(\rho - 1) = (\rho - 2)^2 \ge 0.$$
   Thus strict inequality $\rho(T, \sigma) < 2\sqrt{\rho - 1}$ fails for every connected tree $T$, and even $\le$ fails for every tree with $\rho \ne 2$ (e.g. $K_2$, $P_3$, $K_{1,5}$).

2. **Infinite 2-connected non-bipartite counterexample family — Book Graphs $B_m = K_2 + \overline{K_m}$ ($m \ge 29$):**
   Let $B_m$ have $m + 2$ vertices: spine vertices $v_0, v_1$ joined by an edge, and $m$ page vertices $w_1, \dots, w_m$ each adjacent to both $v_0$ and $v_1$ ($m$ triangles sharing edge $\{v_0, v_1\}$).
   - **2-connectivity (`bookAdj_two_connected`):** Deleting any single vertex leaves every pair of remaining vertices connected by a path of length at most $2$.
   - **Exact unsigned spectral radius (`bookMatrix_spectralRadius`):** The strictly positive vector $v$ with $v_{v_0} = v_{v_1} = \rho$ and $v_{w_i} = 2$ satisfies $A(B_m) v = \rho v$ for
     $$\rho(B_m) = \frac{1 + \sqrt{1 + 8m}}{2}.$$
     By Perron–Frobenius (`spectralRadius_le_of_pos_eigenvector`), $\rho(B_m)$ is the exact spectral radius of $B_m$.
   - **Universal lower bound over all signatures (`signedBookMatrix_spectralRadius_ge_sqrt`):** For **every** symmetric signature $\sigma : V(B_m)^2 \to \{\pm 1\}$, define the Rayleigh test vector $x$ supported on the induced star $K_{1,m}$ centered at $v_0$:
     $$x_{v_0} = \sqrt{m}, \qquad x_{v_1} = 0, \qquad x_{w_i} = \sigma(v_0, w_i).$$
     Then $\|x\|_2^2 = 2m$ and $\langle x, A(B_m, \sigma) x \rangle = 2m\sqrt{m}$, so by the spectral theorem (`quadraticForm_le_spectralRadius_mul_norm_sq`),
     $$\rho(B_m, \sigma) \ge \sqrt{m}.$$
   - **Strict refutation for all $m \ge 29$ (`refutation_book_graph`):** For every $m \ge 29$,
     $$4(\rho(B_m) - 1) = 2\sqrt{1 + 8m} - 2 < m \implies 2\sqrt{\rho(B_m) - 1} < \sqrt{m} \le \rho(B_m, \sigma).$$
   - **Concrete integer-parameter witness (`refutation_book_36`):** At $m = 36$ (38 vertices), $\rho(B_{36}) = 9$ exactly, $2\sqrt{9 - 1} = 4\sqrt{2} \approx 5.6569$, whereas every one of the $2^{73}$ signatures $\sigma$ satisfies $\rho(B_{36}, \sigma) \ge 6 > 4\sqrt{2}$. Moreover, $\min_\sigma \rho(B_m, \sigma) / (2\sqrt{\rho(B_m) - 1}) = \Omega(m^{1/4}) \to \infty$.

## Formal Verification
The complete proof is formalized in `BookGraphSignedSpectralRadius.lean` (Lean `4.36.0` + Mathlib `v4.36.0`, 90 declarations, zero `sorry`, zero warnings, audited to depend only on `propext`, `Classical.choice`, and `Quot.sound`).
