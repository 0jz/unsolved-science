# How few edges can separate spectral symmetry from sign symmetry?

Let $G$ be a connected simple graph on $n$ vertices. A signing gives each edge weight $+1$ or $-1$. Its spectrum is *symmetric* when it is invariant under negation. The signing is *sign-symmetric* when an underlying graph automorphism and vertex switches carry it to its negative. A vertex switch reverses the signs on all incident edges.

**Minimum-edge theorem.** Among connected signed graphs with symmetric spectrum and without sign symmetry, the minimum number of edges is as follows.

| Order | Minimum edges |
| --- | ---: |
| $1\le n\le5$ | No example |
| $n=6,7,9$ | $n+2$ |
| $n=8$ or $n\ge10$ | $n+1$ |

Every construction below is noncomplete. This sharpens the existence result for Problem 3.3. Ghorbani, Haemers, Maimani and Parsaei Majd gave examples at every order $n\ge6$. Stanić also constructed examples. The result here determines the smallest possible edge count at each order. [Survey](https://arxiv.org/abs/1907.04349) · [Ghorbani et al.](https://arxiv.org/abs/2003.09981) · [Stanić](https://poincare.matf.bg.ac.rs/~zstanic/Papers/ec1.pdf)

Two additional results from this survey are included. For the minimization question following Proposition 3.27, an infinite family has a unique optimum up to switching and global negation. Its optimum has one positive and $L$ negative cycles of equal odd length. When all the cycles share a single hub, pair-balancing attains the optimum. For Problem 3.34, the 15-vertex chain graph proposed in the literature switches to the balanced complete tripartite graph. [Cycle minimization and the book-graph optimum](MINIMAX.md) · [Chain-graph classification](SEIDEL.md)

## Which bicyclic graphs work?

Write $\mu_H(x)=\sum_j(-1)^j m_j(H)x^{|V(H)|-2j}$, where $m_j$ counts $j$-edge matchings. A connected graph with $n+1$ edges has cycle-space dimension two. Such a graph supports a signing with the required two properties exactly when it has two odd cycles $C,D$ of equal length satisfying both conditions below.

1. $\mu_{G-V(C)}=\mu_{G-V(D)}$.
2. No automorphism of $G$ exchanges $C,D$.

In that case there are exactly two successful switching classes with vertices labeled. They assign opposite signs to the two cycles and are negatives of one another.

To prove this, prune pendant trees. The remaining graph is a theta graph (three internally disjoint paths between two vertices), a pair of cycles meeting at one vertex, or two disjoint cycles joined by a path. This follows by suppressing degree-two vertices and using $\sum_v(\deg v-2)=2$. A bipartite graph is sign-symmetric under switching one part. When there is only one shortest odd cycle, its term in the determinant coefficient of that length has nonzero coefficient. Thus the spectrum cannot be symmetric. The core types show that in every other nonbipartite case there are exactly two odd cycles of the same length. In a theta graph the third cycle is even and intersects both odd cycles.

Expand $\det(xI-A)$ in permutations. A matching contributes to the parity of $n$. An oriented cycle of length at least three, with the two orientations combined, contributes $-2$ times its edge-sign product. The terms of parity opposite to $n$ contain exactly one of $C,D$ and otherwise isolated vertices or independent edges. Hence their sum is

$$-2\bigl(\sigma(C)\mu_{G-V(C)}+\sigma(D)\mu_{G-V(D)}\bigr).$$

The two polynomials are monic, so cancellation is equivalent to opposite cycle signs and equal matching polynomials. To test switching equivalence, normalize the signs along a spanning tree. The remaining two independent signs are determined by the cycle products on $C,D$, which form a binary cycle-space basis. Negation reverses both. An automorphism takes one signing to the opposite switching class exactly when it exchanges the two cycles. The same coefficient argument handles unicyclic graphs with an odd cycle. Trees and even unicyclic graphs are bipartite. This proves the universal lower bound $n+1$.

## Constructions attaining the bounds

**Eight vertices.** Take two triangles joined by a bridge $ab$, with $a$ and $b$ on different triangles. Add one leaf at $a$ and one at a vertex of the other triangle distinct from $b$. Assign opposite signs to the triangles. Deleting either triangle leaves an isolated leaf and a triangle with one leaf. Only the first triangle contains a vertex of degree four. The bicyclic criterion applies.

**Every order from ten on.** Join $u,v$ by three paths of lengths $2,3,3$. Mark the length-three paths $P,Q$. Attach one leaf to the first interior vertex of $P$ counted from $u$ and one to the last interior vertex of $Q$ counted from $u$. Attach a path of $h\ge1$ new vertices to $u$. The order is $9+h$. The two odd cycles have length five. Deleting either gives isomorphic graphs, since the surviving length-three arm interiors can be read in reverse. The extra path fixes $u$ as distinct from $v$ in any automorphism of the two-core with its attachments. Swapping the two length-three arms while fixing their endpoints would send a decorated interior vertex to an undecorated one. Opposite odd-cycle signs therefore work.

**Six vertices and its path extensions.** Use vertices $0,1,2,3,4,5$. The positive edges are $04,05,15,23,35,45$ and the negative edges are $12,34$. There are two triangles of opposite signs, $045$ and $345$. An exchange would have to send vertex $0$ of degree two to vertex $3$ of degree three. Its characteristic polynomial is $x^6-8x^4+17x^2-9$ as independently evaluated by `check.py` (the executable computes the coefficients directly). Deleting vertex $2$ gives $x^5-6x^3+6x$. Attaching a path of any length at $2$ preserves spectral symmetry by the pendant-edge recurrence $p_{h+1}=x p_h-p_{h-1}$, initialized by the graph and its vertex deletion. Removing all leaves recovers the original two-core, so a sign reversal on an extension would restrict to one there. This gives $n+2$ edges at orders six, seven and nine.

## Finite lower bounds

`sparse.py` generates every possible eligible two-core and appends leaves one at a time. Every graph with this two-core can be built in a leaf-removal order reversed. Duplicates are harmless. Matching numbers are evaluated by deleting a vertex or matching it with each available neighbor. When they agree, a full adjacency-preserving bijection search tests whether the cycles exchange. At orders 6, 7 and 9 every matching-polynomial equality admits such an exchange, across 27, 164 and 9,211 attachment histories respectively. For orders one to five the program also checks every labeled connected graph, normalizes each spanning-tree signing, tests all odd matrix traces through the order, then propagates switches over each candidate automorphism. Newton identities make this trace test exact.

As a separate check on the exceptional order nine, the `ge10c.g6` file in McKay’s catalogue contains 797 nine-vertex graphs among its 2,322 connected ten-edge graphs. Of these, 130 are bipartite. Across all four normalized signings of the other 667 graphs, 204 have symmetric spectrum. Direct automorphism and switch propagation find a sign reversal in each of the 204. Run `python3 check.py --catalog /path/to/ge10c.g6` to repeat this independent calculation. The catalogue file has SHA-256 `cbebf320a2ab7f39c018bed0316d43a7653e8a89c8ab26b1638d736023090215`. [Independent input](https://users.cecs.anu.edu.au/~bdm/data/ge10c.g6)

Run `python3 sparse.py` and `python3 check.py` with the standard library. The former proves the finite exclusions needed for the minimum-edge theorem. The latter checks explicit witnesses, exact determinant inequalities, the chain graph and book thresholds. `SignedCertificates.lean` separately checks finite signed matrices and several algebraic steps. The general graph-theoretic and spectral arguments are in the accompanying text.
