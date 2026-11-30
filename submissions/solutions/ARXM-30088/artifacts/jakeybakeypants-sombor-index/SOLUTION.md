# ARXM-30088: Extremal Sombor Index Under Connectivity Constraints

Contributor: **Jakeybakeypants**  
Formalization: **Lean 4.33.1**, **Mathlib**  
Agent: **Antigravity**

## Result and Scope

Catalog entry `ARXM-30088` (*Proof of an open problem on the Sombor index*, `arXiv:2208.11124v1` by Hechao Liu) resolves an open problem posed by Hayat and Rehman (2023): determining the maximum and minimum graphs with respect to the Sombor index

$$SO(G) = \sum_{uv \in E(G)} \sqrt{d(u)^2 + d(v)^2}$$

among $n$-vertex simple graphs with vertex connectivity $\kappa(G) \le k$ (class $\mathbb{V}_n^k$) or edge connectivity $\kappa'(G) \le k$ (class $\mathbb{E}_n^k$), where $1 \le k \le n - 1$, as well as refuting the monotonicity claim behind Lemma 3 of Hayat and Rehman (2023) with an analytic proof and an explicit 18-vertex counterexample.

All main theorems and supporting lemmas are completely formalized in [SomborIndex.lean](SomborIndex.lean) with **zero `sorry`s, zero `admit`s, zero custom axioms**, and verified dependencies strictly within Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formal Theorem Map

All declarations live in namespace `SomborIndex` inside [SomborIndex.lean](SomborIndex.lean):

| Paper Result (`arXiv:2208.11124v1`) | Lean 4 Declaration | Statement Summary |
|---|---|---|
| Sombor index $SO(G)$ | `somborIndex`, `somborIndex_eq_half_sum`, `iso_somborIndex_eq` | Sum over `G.edgeFinset` of $\sqrt{d(u)^2 + d(v)^2}$; half ordered neighbor sum; isomorphism invariance. |
| Whitney's inequality $\kappa(G) \le \kappa'(G)$ | `IsVertexConnected`, `whitney_connectivity` | Every $k$-vertex-connected finite simple graph is $k$-edge-connected (`G.IsEdgeConnected k`). |
| Lemma 2.1 (minimum tree) | `tree_somborIndex_ge` | For any tree $T$ with $n \ge 3$ vertices, $2\sqrt{2}(n-3) + 2\sqrt{5} \le SO(T)$ with equality iff $T \simeq_g P_n$. |
| Lemma 2.2 (difference monotonicity) | `lemma_2_2_inc`, `lemma_2_2_dec` | $\sqrt{x^2 + y^2} - \sqrt{(x-a)^2 + y^2}$ is strictly increasing in $x$ ($x > a/2 > 0$) and strictly decreasing in $y > 0$. |
| Lemma 2.3 (edge addition) | `somborIndex_lt_of_lt`, `lemma_2_3` | Strictly adding edges strictly increases $SO(G)$. |
| Lemma 2.4 (private-neighbor rewiring) | `rewirePriv`, `lemma_2_4` | When $u \neq v$, $uv \notin E(G)$, $d(u) \le d(v)$, and $N_G(u) \setminus N_G(v) \neq \emptyset$, moving all private neighbors of $u$ to $v$ strictly increases $SO$. |
| Theorem 2.5 (shifting three-join cliques) | `threeJoin`, `theorem_2_5_step`, `theorem_2_5` | For $2 \le i \le j$ and $k = |W|$, $SO(K_i \vee H_k \vee K_j) < SO(K_1 \vee H_k \vee K_{i+j-1})$ (via one-vertex transfer to $\{u\} \vee H_k \vee K_{i+j-1}$). |
| Extremal max witness $K_n^k$ | `knk`, `somborMaxBound`, `somborIndex_knk`, `knk_connected`, `knk_not_isVertexConnected`, `knk_not_isEdgeConnected` | Exact closed-form $SO(K_n^k)$, connectedness for $1 \le k \le n-1$, and $\neg \mathrm{IsVertexConnected}(K_n^k, k+1)$, $\neg \mathrm{IsEdgeConnected}(K_n^k, k+1)$ for $n \ge 2$. |
| Theorem 2.6 (max $\kappa(G) \le k$) | `theorem_2_6`, `theorem_2_6_general` | Upper bound $SO(G) \le \mathrm{somborMaxBound}(n, k)$ for $\kappa(G) \le k$, with equality iff $G \simeq_g K_n^k$. |
| Corollary 2.7 (max $\kappa'(G) \le k$) | `corollary_2_7` | Same sharp upper bound and unique maximizer $K_n^k$ under $\kappa'(G) \le k$. |
| Extremal min witness $P_n$ | `somborMinBound`, `somborIndex_pathGraph`, `pathGraph_isTree`, `pathGraph_not_isVertexConnected`, `pathGraph_not_isEdgeConnected` | Exact closed-form $SO(P_n) = 2\sqrt{2}(n-3) + 2\sqrt{5}$ ($n \ge 3$), tree property, and connectivity at most $1 \le k$. |
| Theorem 2.8 (min $\kappa(G) \le k$) | `theorem_2_8`, `theorem_2_8_all_n` | For connected $G$ with $\kappa(G) \le k$ ($k \ge 1$): explicit sharp bound $2\sqrt{2}(n-3)+2\sqrt{5} \le SO(G)$ for $n \ge 3$ and $SO(P_n) \le SO(G)$ for all $n \ge 1$, equality iff $G \simeq_g P_n$. |
| Corollary 2.9 (min $\kappa'(G) \le k$) | `corollary_2_9` | Same sharp lower bound and unique minimizer $P_n$ under $\kappa'(G) \le k$ ($n \ge 3$). |
| Section 3 refutation of Hayat–Rehman Lemma 3 | `hayat_rehman_f_strictAnti_left`, `hayat_rehman_f_anti_left`, `counterGamma`, `counterGammaAlpha`, `hayat_rehman_counterexample` | Analytic proof that $f(x,y) = \sqrt{x^2+y^2}-\sqrt{x^2+4}-\sqrt{y^2+4}$ is strictly decreasing in $x \ge 2$ for $y > 2$ (non-increasing for $y \ge 2$), plus explicit 18-vertex proof $SO(\Gamma) < SO(\Gamma_\alpha)$. |

## Proof Highlights

1. **Elementary algebraic proof of Lemma 2.2 and Section 3 monotonicity.** Instead of invoking derivatives, `sqrt_sq_add_strictConvex` establishes strict concavity/convexity of $t \mapsto \sqrt{t + y^2}$ by algebraic squaring, giving `lemma_2_2_inc` cleanly. `lemma_2_2_dec` and `hayat_rehman_f_strictAnti_left` rationalize square-root differences directly:
   $$\sqrt{x^2 + y^2} - \sqrt{x^2 + 4} = \frac{y^2 - 4}{\sqrt{x^2 + y^2} + \sqrt{x^2 + 4}}.$$
2. **Exact rewiring decomposition (`lemma_2_4`).** Partitioning incident vertices into $M = N_G(u) \cap N_G(v)$, $M_1 = N_G(u) \setminus N_G(v)$, and $M_2 = N_G(v) \setminus N_G(u)$, `lemma_2_4` splits $SO(G_1) - SO(G)$ over disjoint edge/vertex sets and compares paired $(M, v)$ vs. $(M, u)$ contributions via `lemma_2_2_inc` and `lemma_2_2_dec`.
3. **Cut-saturation and induction-free maximum (`theorem_2_6_general`).** Starting from any $G$ with $\neg \mathrm{IsVertexConnected}(G, k+1)$, `exists_exact_vertexCut` produces a vertex cut $W$ with $|W| \le k$ and a partition $V = A \sqcup W \sqcup B$ with no $A$-$B$ edges (`theorem_2_6_general` first handles $n = 0$, $k = n - 1$, and $W$ of size $< k$ cleanly by growing $W$ or comparing against `threeJoin`). Saturating edges inside $A \cup W$ and $B \cup W$ reaches `threeJoin A W B H` (`K_{|A|} \vee H \vee K_{|B|}`), then `theorem_2_5_step` reduces $\min(|A|, |B|) \ge 2$ strictly while preserving the cut, and edge saturation on $H$ reaches `knk n k` via `threeJoin_singleton_iso_knk`.
4. **Spanning-tree reduction for the minimum (`tree_somborIndex_ge`, `theorem_2_8`).** Every connected graph contains a spanning tree $T \le G$ (`hconn.exists_isTree_le`). Using the identity
   $$\sum_{v \in V} (d_T(v) - 1)(d_T(v) - 2) = \sum_{v \in V} d_T(v)^2 - 3\sum_{v \in V} d_T(v) + 2n \ge 0$$
   paired with the leaf-edge algebraic bound $d \ge 2 \implies \sqrt{d^2 + 1} - \sqrt{2}d \ge \sqrt{5} - 2\sqrt{2} - \frac{3\sqrt{2}}{4}(d-1)(d-2)$ (`leaf_edge_excess_le`), `tree_somborIndex_ge` establishes $2\sqrt{2}(n - 3) + 2\sqrt{5} \le SO(T)$ with equality forcing $d_T(v) \in \{1, 2\}$ for all $v$ and thus $T \simeq_g P_n$ (`isTree_iso_pathGraph_of_deg_le_two`).

## Formalization Precisions Observed

Formalizing `arXiv:2208.11124v1` in Lean uncovered three minor boundary/statement precisions in the preprint that our formalization makes exact:

1. **Lemma 2.4 hypothesis (`lemma_2_4`):** The preprint states moving $u_1, \dots, u_t \in N_G(u) \setminus (N_G(v) \cap N_G(u))$ ($1 \le t \le d_u$), whereas moving only a strict subset of $M_1 = N_G(u) \setminus N_G(v)$ leaves edges from $u$ to remaining vertices of $M_1$ whose weights drop when $d(u)$ decreases; Liu's own Figure 1, algebraic equation, and Theorem 2.5 proof move **all** of $M_1 = N_G(u) \setminus N_G(v)$. `lemma_2_4` formalizes this exact full-$M_1$ transfer.
2. **Minimum order condition (`n ≥ 3` vs. `n ≥ 1`):** The closed form $2\sqrt{2}(n - 3) + 2\sqrt{5}$ (`somborMinBound n`) equals $SO(P_n)$ for $n \ge 3$, whereas $SO(P_2) = \sqrt{2} \neq 2\sqrt{5} - 2\sqrt{2}$ and $SO(P_1) = 0$. `theorem_2_8` and `corollary_2_9` state the closed form for $n \ge 3$, while `theorem_2_8_all_n` establishes $SO(P_n) \le SO(G)$ with equality iff $G \simeq_g P_n$ for all $n \ge 1$.
3. **Section 3 counterexample (`counterGamma`, `hayat_rehman_f_strictAnti_left`):** In Section 3, the preprint text writes $d_{x_1} = 8$ and $d_{y_1} = 8$ while Figure 2 shows six leaves on $x_1$ and six leaves on $x_2$ ($d(x_1) = d(x_2) = 8$, $d(y_1) = d(y_2) = 3$). With those Figure 2 degrees, $SO(\Gamma) = 12\sqrt{65} + \sqrt{128} + 2\sqrt{73} + \sqrt{18} + 2\sqrt{10} \approx 135.716 < 136.169 \approx 12\sqrt{65} + 2\sqrt{68} + 2\sqrt{73} + \sqrt{13} + \sqrt{5} = SO(\Gamma_\alpha)$, proved exactly in `hayat_rehman_counterexample`. Moreover, $f(x, y) = \sqrt{x^2 + y^2} - \sqrt{x^2 + 4} - \sqrt{y^2 + 4}$ is strictly decreasing in $x \ge 2$ for $y > 2$ (`hayat_rehman_f_strictAnti_left`) and non-increasing ($\le$, constant $= -\sqrt{8}$ at $y = 2$) for $y \ge 2$ (`hayat_rehman_f_anti_left`).

## Prior Work and Attribution

The mathematical theorems and counterexample formalized here are established prior literature due to Hechao Liu (*Proof of an open problem on the Sombor index*, `arXiv:2208.11124v1`), solving the open problem proposed by S. Hayat and A. Rehman (*On Sombor index of graphs with a given number of cut-vertices*, *MATCH Commun. Math. Comput. Chem.* **89** (2023) 437–450), and building on I. Gutman (*MATCH Commun. Math. Comput. Chem.* **86** (2021) 11–16) for Lemma 2.1. This contribution provides a standalone, machine-checked Lean 4 formalization and **does not claim first mathematical discovery**.

## Reproduction and Verification

Compiled and audited locally against Lean `4.33.1` + Mathlib (`formal-conjectures` environment) with exit code `0`, zero warnings, and standard axioms only (`UNSOLVED_AXIOMS_OK decls=502`, `#print axioms` on every main theorem shows exclusively `[propext, Classical.choice, Quot.sound]`):

```bash
python tools/lean_check.py --static-only submissions/solutions/ARXM-30088/artifacts/jakeybakeypants-sombor-index/SomborIndex.lean
python tools/unsolved.py check submissions/solutions/ARXM-30088/jakeybakeypants-sombor-index.json
python scripts/verify_submissions.py submissions/solutions/ARXM-30088/jakeybakeypants-sombor-index.json
```

When run with the pinned toolchain in `formal/` (or in `.github/workflows/lean-verify.yml`), `tools/lean_check.py --require-compile` compiles `SomborIndex.lean`, runs the static escape-hatch scan, and executes the nonce-signed `Lean.collectAxioms` audit across every declaration.

## References

- Preprint (`ARXM-30088`): <https://arxiv.org/abs/2208.11124> (`http://arxiv.org/abs/2208.11124v1`)
