# ARXM-30169 — The embedding of Nambu micro-graphs preserves linear identities

Author **unbowedgod**

Does adjoining a new Casimir leaf at each Levi–Civita vertex preserve every universal linear identity among Nambu micro-graph formulas? This is Open Problem 1 in Part I and Conjecture 2 in Part IV of *Kontsevich graphs act on Nambu–Poisson brackets*. Part IV, Open Problem 4 asks for the mechanism in the specific case of 3D sunflower linear combinations embedded in 4D. The catalog source, Part VI, defines the same embedding and discusses its cancellation mechanism on individual graphs, including in Appendix A. [Part I, §2](https://arxiv.org/html/2409.18875v1) · [Part IV, §4](https://arxiv.org/html/2503.10916v1#S4) · [Part VI, §2 and Appendix A](https://arxiv.org/html/2511.06121v1)

**Theorem.** In every dimension $d\ge 2$ and for every multivector degree, the embedding preserves every universal finite real linear identity among Nambu micro-graph formulas. At each point with nonzero new Casimir differential, the embedded graph formula is the original formula on an affine parametrization of the differential's kernel, with a single rescaling of the inverse density. The same parametrization and rescaling work for every graph in the identity.

## Graph evaluation

A micro-graph $\Gamma$ has an ordered $d$-tuple of outgoing arrows at each Levi–Civita vertex. A coordinate assignment gives a factor $\varepsilon^{i_1\cdots i_d}$ there. An arrow acts by differentiating its target. At each target the incoming indices specify a partial derivative of its label, which is the shared inverse density $\rho$, an old Casimir, or a sink test function. Each Levi–Civita vertex contributes one density factor, including the order-zero factor $\rho$ if there are no incoming arrows. The sum of these signed products is the scalar evaluation $\phi_d(\Gamma)$ on the test functions at a point.

The embedding $\Gamma\mapsto\widehat\Gamma$ appends one last arrow at each Levi–Civita vertex, to a new degree-one leaf with the same label $b$ at every vertex. The old arrows keep their targets.

For an alternating $k$-vector formula, the alternating sum on the $k$ sink test functions is a linear combination of relabelled graphs. Arbitrary differentials of the test functions at a point determine the $k$-vector.

## Proof

Fix the old smooth data on $\mathbb R^{d+1}$, the smooth new Casimir $b$, and an evaluation point $x$. Let $a=\mathrm db_x$. For each old $d$-tuple $p=(p_1,\ldots,p_d)$ at a source, sum over the new edge's index. Its resulting coefficient is

$$
  \tau_a(p)=\sum_{j=1}^{d+1}\varepsilon^{p_1\cdots p_dj}a(e_j)
           =\det A_p,
  \qquad
  A_p=\begin{bmatrix} e_{p_1}^{\mathsf T}\\ \vdots\\ e_{p_d}^{\mathsf T}\\
                       (a(e_j))_{j=1}^{d+1}\end{bmatrix}.
$$

Here $e_j$ are standard coordinate vectors. The same $a$ appears at all sources because the new leaves are labelled by the same $b$ and have exactly one incoming arrow.

Suppose first that $a\ne 0$. Choose a basis $v_1,\ldots,v_d$ of $\ker a$ and a vector $w$ with $a(w)=1$. Set $B=[v_1\,\cdots\,v_d\,w]$, let $L:\mathbb R^d\to\mathbb R^{d+1}$ send the $j$-th basis vector to $v_j$, and put $\lambda=(\det B)^{-1}$. The last row of $A_pB$ is $(0,\ldots,0,1)$. Thus

$$
 \tau_a(p)
  =\lambda\,\det\bigl((v_j)_{p_i}\bigr)_{1\le i,j\le d}
  =\lambda\sum_{q_1,\ldots,q_d=1}^d
           \varepsilon^{q_1\cdots q_d}
           \prod_{i=1}^d (v_{q_i})_{p_i}.
$$

Insert the expansion at every source and first sum over the ambient coordinate indices $p_e$ on the old arrows. In a term with lower-dimensional indices $q_e$, each $p_e$ occurs exactly once in a target derivative and once in the coefficient $(v_{q_e})_{p_e}$. Multilinearity of the target's iterated derivative replaces the sums of $e_{p_e}$ with these coefficients by $v_{q_e}$. Equivalently, all old target functions have been pulled back by $y\mapsto x+Ly$ and evaluated at $y=0$.

There is one factor $\lambda$ per source. Absorb it by replacing the pulled-back inverse density by $\widetilde\rho(y)=\lambda\rho(x+Ly)$. All derivative orders of $\rho$ acquire exactly that scale, including order zero. Thus for each graph, its embedded value at $x$ equals its old value at $0$ on the same restricted data, even when different graphs have different numbers of sources.

If $a=0$, each contracted coefficient $\tau_a$ vanishes. Take $L=0$, $\lambda=0$, and use the same formula for the restricted data. Every graph with a source vanishes on both sides because its density jet vanishes downstairs. A graph without sources has no arrows and uses only values of unchanged target labels at the evaluation point. Hence the same equality holds in this case.

Apply the lower-dimensional identity to the restricted smooth functions. Its sum equals the embedded sum at $x$. Since the point, functions and new Casimir were arbitrary, this proves the theorem, including the $3\to4$ sunflower case. At a point where $\mathrm db_x\ne0$, the affine plane used here is tangent to the level set of $b$. Only the first derivative of $b$ enters the formula. $\square$

## Verification and attribution

- **Solution.lean** models a graph by an equivalence from its incoming target slots to its ordered outgoing source slots. It proves the new-leaf sum formula and the restriction identity, then applies the iterated Fréchet derivative chain rule to obtain **NambuEmbedding.smooth_embedding_preserves_vanishing**. The smooth theorem starts with a universal identity for smooth functions in dimension $d$ and concludes the embedded identity for smooth functions in dimension $d+1$.
- **verify.py** independently expands signed coordinate permutations using integer coefficients or exact rationals. It checks all twelve published vanishing sunflower graphs as symbolic polynomials in dimensions 3 and 4. It also checks the restriction formula on four covectors and four graphs, including nonzero controls. The graph numbering follows Part VI, Table 1, and the encodings follow Part II, Lemma 2. [Part VI](https://arxiv.org/html/2511.06121v1) · [Part II, Lemma 2](https://arxiv.org/html/2409.12555v1)
- The authors established specific preservation cases in Parts I, IV and VI. This proof gives the general result for the embedding operation in those papers. Part IV's Conjecture 1 concerns the larger descendant operation, which also redirects old arrows to new Casimir leaves. [Part I, Propositions 4–5](https://arxiv.org/html/2409.18875v1) · [Part IV, §4](https://arxiv.org/html/2503.10916v1#S4)
