# ARXC-30028 · An incidence-forest criterion for nonsingular block graphs

Contributor [unbowedgod](https://github.com/unbowedgod)

## Catalog finding

The catalog asks which finite block graphs have nonsingular real adjacency matrices. Its source is the September 2020 withdrawal notice. The last full draft states the characterization question in §1 and gives Conjectures 2.6 and 4.2. [arXiv:1803.03947v3](https://arxiv.org/abs/1803.03947v3), [arXiv:1803.03947v2](https://arxiv.org/pdf/1803.03947v2)

The general characterization already appears in Singh, Zheng, Shaked-Monderer and Berman, *Nonsingular (vertex-weighted) block graphs*, Theorem 2.4 of the 2019 preprint, published in *Linear Algebra and its Applications* **602** (2020), 138–156. With every initial vertex weight zero, their necessary-and-sufficient criterion applies to the catalog's ordinary block graphs. Earlier work gives an adjacency determinant formula and an algorithm for deciding singularity. The catalog's open status therefore warrants a specification audit. The results below give a self-contained incidence-forest derivation and explicit counterexamples to both draft conjectures. [arXiv:1905.01921](https://arxiv.org/abs/1905.01921), [published characterization](https://doi.org/10.1016/j.laa.2020.05.007), [Bapat and Roy](https://doi.org/10.1080/03081087.2013.779268), [2018 singularity algorithm](https://arxiv.org/abs/1808.03411)

## A necessary-and-sufficient criterion

Let $G=(V,E)$ be a finite simple block graph, $n=|V|$, and $\mathcal B$ its blocks of order at least two. Let $T$ have node set $V\sqcup\mathcal B$ and edges $vb$ exactly when $v\in b$. Give each vertex node $v$ weight $d_v=|\{b\in\mathcal B\mid v\in b\}|$ and each block node weight $1$. For a matching $M$ of $T$, let $V(M)$ be the set of nodes it covers. Then

$$
\det A(G)=(-1)^n
\sum_{M\text{ matching of }T} (-1)^{|M|}
\prod_{v\in V\setminus V(M)} d_v .
\tag{1}
$$

Thus $G$ is nonsingular exactly when the signed, weighted matching sum is nonzero. This uses the block memberships and integer arithmetic. It covers disconnected graphs and isolated vertices. For the empty graph the determinant and the empty product both equal $1$.

### Proof

Distinct blocks have at most one common vertex. Indeed, if two connected subgraphs without cut vertices share two vertices, their union remains connected after deletion of any single vertex, so they cannot be distinct maximal such subgraphs. Each edge belongs to exactly one block since the two-vertex edge itself has no cut vertex. The incidence graph $T$ is a forest. A cycle of length four would give two blocks with two common vertices. A longer cycle would alternate distinct vertices $v_1,\ldots,v_r$ and distinct blocks $b_1,\ldots,b_r$, where $v_i,v_{i+1}\in b_i$ (indices modulo $r$). The clique edges $v_iv_{i+1}$ would form a simple cycle in $G$. Such a cycle lies wholly in a block since it has no cut vertex, contradicting the fact that these edges belong to distinct blocks. An isolated vertex of $G$ contributes an isolated vertex node of $T$.

Write $C$ for the $0,1$ vertex–block incidence matrix and $D=\operatorname{diag}(d_v)$. For $u\ne v$, the entry $(CC^{\mathsf T})_{uv}$ counts common blocks, and equals $1$ exactly when $uv\in E$. Its diagonal equals $D$. Hence $A(G)=CC^{\mathsf T}-D$. The matrix

$$
L=\begin{pmatrix}D&C\\ C^{\mathsf T}&I\end{pmatrix}
$$

has determinant $\det(D-CC^{\mathsf T})=(-1)^n\det A(G)$, by subtracting $C$ times the bottom block of rows from the top block. Its off-diagonal support is the forest $T$. In the Leibniz expansion a contributing permutation can only have fixed points and transpositions, since a permutation cycle of length at least three would require a cycle in $T$. Its transpositions form a matching $M$, with sign $(-1)^{|M|}$ and entry-product $1$ on matched nodes. The fixed points contribute their weights. Conversely every matching gives such a permutation, with zero product if an uncovered node has weight zero. This proves (1).

### Integer recurrence

Root each component of $T$ arbitrarily. For a node $u$ let $F_u$ be the signed matching sum for its subtree and $Q_u$ the signed matching sum for the forest after removing $u$ from that subtree. Keep the original node weights. If $u$ has children $v_1,\ldots,v_s$ and weight $w_u$, then

$$
Q_u=\prod_{i=1}^s F_{v_i},
\qquad
F_u=w_u Q_u-\sum_{i=1}^s Q_{v_i}\prod_{j\ne i}F_{v_j}.
\tag{2}
$$

The first term counts matchings leaving $u$ uncovered. The summand indexed by $i$ counts those using $uv_i$, with a minus sign for the added edge. The value in (1) before the factor $(-1)^n$ is the product of $F_u$ over the roots. A leaf has $(F_u,Q_u)=(w_u,1)$. For a node with many children, start with $(F,Q)=(w_u,1)$ and incorporate each pair $(f,q)=(F_v,Q_v)$ by $(F,Q)\leftarrow(Ff-Qq,Qf)$. This evaluates (2) in a number of integer arithmetic operations linear in the size of the incidence forest. The claim counts arithmetic operations and makes no constant-cost assumption for large integers.

### Equivalent criterion indexed by blocks

If $G$ has an isolated vertex then $A(G)$ has a zero row. Otherwise all $d_v>0$, so eliminating the top-left block of $L$ gives

$$
\det A(G)=(-1)^n\left(\prod_{v\in V}d_v\right)\det K,
\qquad
K=I-C^{\mathsf T}D^{-1}C,
\qquad
K_{bc}=\delta_{bc}-\sum_{v\in b\cap c}\frac1{d_v}.
\tag{3}
$$

The elimination subtracts $C^{\mathsf T}D^{-1}$ times the top block of rows from the bottom block. In particular $G$ is nonsingular exactly when the rational matrix $K$ is nonsingular. Integer and rational calculations here decide real singularity because the determinant of the integer adjacency matrix has the same value under the field embeddings into $\mathbb Q$ and $\mathbb R$.

## Counterexample to v2 Conjecture 2.6

For any $k\ge 1$, take $k$ copies of $K_4$ with exactly one common vertex $r$ and all other vertices disjoint. At each of the $3k$ vertices different from $r$, attach a pendant triangle by identifying just that vertex. Each addition meets the existing graph in a single vertex. Any connected subgraph containing vertices on both sides of such a gluing has the shared vertex as a cut vertex. Thus the resulting graph is connected and its blocks are precisely the $k$ copies of $K_4$ and $3k$ triangles.

Write $t=x_r$ for a vector in the adjacency kernel. Within arm $i$, let $x_{i1},x_{i2},x_{i3}$ be the values on its three noncentral $K_4$ vertices and put $s_i=x_{i1}+x_{i2}+x_{i3}$. The two new vertices of the triangle attached at each $x_{ij}$ both have value $-x_{ij}$ by their own kernel equations. The equation at $x_{ij}$ is then $t+s_i-3x_{ij}=0$. Summing over $j$ gives $3t=0$, so $t=0$ and the three values on arm $i$ coincide, say with value $a_i$. The row at $r$ now says $3\sum_i a_i=0$. Conversely these assignments solve every row equation whenever $\sum_i a_i=0$.

Consequently the graph has $9k+1$ vertices and nullity $k-1$ over the reals. At $k=3$ it has 28 vertices, rank 26 and nullity 2. The family disproves any finite universal upper bound on nullity for connected block graphs with every block of order at least three.

## Counterexample to v2 Conjecture 4.2

Use global vertex labels $0,\ldots,10$. Let $H$ have the three triangles
$\{0,1,2\}$, $\{0,3,4\}$ and $\{1,5,6\}$. Let $J$ have the triangle $\{7,9,10\}$ and the edge $\{7,8\}$. Add the bridge $\{2,8\}$. All listed cliques are blocks by the one-vertex gluing argument above, and the bridge is a block since every connected subgraph crossing it and using any further edge has a cut vertex.

In $H$, eliminate the two pairs of new triangle vertices using the inverse of their $K_2$ adjacency matrix, which is that same matrix with determinant $-1$. Each pair subtracts $2$ from the diagonal of its attachment vertex. After elimination, the determinant of $H$ is the determinant of

$$
\begin{pmatrix}-2&1&1\\1&-2&1\\1&1&0\end{pmatrix},
$$

which is $6$ because the eliminated determinant factors multiply to $1$. In $J$, the permutation terms contributing to the determinant must swap the leaf $8$ with $7$. The remaining $9,10$ must also swap, so $\det A(J)=1$. Both components are nonsingular. In the joined graph the vector

$$
(1,1,1,-1,-1,-1,-1,-1,-2,1,1)
$$

is nonzero and has zero sum on the neighbors of each vertex. For any kernel vector, the equations at the six pendant triangle vertices in $H$ and $J$ force their coordinates to be the negatives of their respective attachment coordinates. After substituting, the rows at $0,1$ force $x_0=x_1=x_2$. The rows at $2,8$ force $x_8=-2x_2$ and $x_7=-x_2$. These relations fix all coordinates given $x_2$. The joined graph therefore has nullity 1 and rank 10.

## Reproduction

Run from this directory.

```sh
python3 -B verify.py
python3 -B search.py --max-order 10
python3 -B search.py --max-order 15 --min-clique 3
TMPDIR="$PWD" python3 ../../unsolved-science/tools/lean_check.py "$PWD/Solution.lean"
```

The standard-library verifier recovers the edge-containing biconnected components directly from the adjacency matrix. It checks the clique structure, computes an integer Bareiss determinant and an independent rational rank, compares against (2), and checks explicit kernels.

```text
Bridge component H: order=7, blocks=3, det=6, rank=7, nullity=0
Bridge component J: order=4, blocks=2, det=1, rank=4, nullity=0
H and J joined at 2--8: order=11, blocks=6, det=0, rank=10, nullity=1
Three-arm graph: order=28, blocks=12, det=0, rank=26, nullity=2
Single isolated vertex: order=1, blocks=0, det=0, rank=0, nullity=1
Disjoint edge and triangle: order=5, blocks=2, det=-2, rank=5, nullity=0
Empty graph: order=0, blocks=0, det=1, rank=0, nullity=0
PASS: exact determinant, rational rank, block structure, and kernel checks.
```

The searches compared Bareiss and (2) on 2,299 connected block graphs through order 10 and 1,354 connected graphs through order 15 generated with cliques of order at least three, including the single-vertex seed. The first search paired reciprocal ratios of deleted-root and full determinants. When a bridge is added between roots, each contributing determinant permutation either stays within the two sides or swaps the two bridge endpoints. The determinant of the join is therefore the product of the full determinants minus the product of the deleted-root determinants. The search found the bridge witness above by this identity. The second search found no example of nullity greater than one in its search range.

The Lean file uses `SimpleGraph.adjMatrix` to formalize the incidence representation, the determinant transfer to $L$, and the singularity equivalence in (3), under the explicit common-block cardinality hypothesis proved above for block graphs. The signed matching expansion, recurrence, and counterexamples have the mathematical proofs above and Python checks as described.

Lean 4.36.0 and the repository checker reported

```text
[PASS] ./Solution.lean
   - axiom audit passed on 16 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
```
