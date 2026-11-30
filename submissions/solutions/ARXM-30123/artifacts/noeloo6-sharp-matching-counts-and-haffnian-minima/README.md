# Sharp partial-matching counts on fractional-perfect supports

For a simple graph $G$ on $2n$ vertices, let $m_k(G)$ count the sets of $k$ disjoint edges. Suppose there are nonnegative edge weights summing to one at each vertex, a fractional perfect matching. Put $K=\lceil 2n/3\rceil$. Then the exact minimum over all such graphs is

$$\min_G m_k(G)=\begin{cases}\binom nk,&0\le k\le K,\\0,&K<k\le n.\end{cases}$$

The first value is attained by $n$ disjoint edges. For $1\le k\le K$ with $k<n$, that graph is the unique minimizer up to isomorphism. The zero above $K$ is attained by disjoint triangles and edges.

This answers the exponential-growth question immediately after Theorem 6.3 in Friedland’s survey. Every loopless $r$-regular multigraph with $r\ge1$ has a fractional perfect matching on its simple support, by dividing multiplicities by $r$. Each support matching lifts to at least one multigraph matching. In particular for $pn\le k\le 2n/3$, the count is at least $\binom nk\ge(n/k)^k\ge(3/2)^{pn}$. The upper bound $2^{rn}$ comes from the number of edge subsets. The exact minimum above concerns the larger class defined by a fractional perfect matching. The fixed-$r$ multigraph minimum can exceed it. [Friedland, §6](https://arxiv.org/abs/1112.5632)

For the separate weighted problem in (6.2)–(6.3), the uniform matrix uniquely minimizes the cubic haffnian at every even order from eight upward. The six-vertex counterexample in the catalogue is reproduced below. For general $k$, the uniform matrix uniquely minimizes in an explicit growing range where the objective is strictly convex. [Weighted proof](WEIGHTED.md) · [Earlier six-vertex result](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30123/jakeybakeypants-six-vertex-haffnian.json)

## Reduce the graph to one polynomial

A fractional perfect matching has an extreme point supported on disjoint edges of weight one and odd cycles of weight one half. This is the zero-diagonal case of the Katz characterization stated as Theorem 6.1 in the survey. For completeness, choose a feasible weighting with minimal support. The unsigned vertex-edge incidence columns on its support are linearly independent, since otherwise one can perturb in the kernel until an edge weight vanishes. A vertex of degree one forces its edge weight to one and its neighbor to have no other positive incident edge. In every remaining connected component, minimum degree two gives at least as many edges as vertices, while independence gives at most as many. It must be a cycle, and an even cycle would have the alternating dependence. This proves the asserted support decomposition. [Friedland, Theorem 6.1](https://arxiv.org/abs/1112.5632)

Write $Z_G(x)=\sum_k m_k(G)x^k$. For an odd cycle of length $2j+1$, fix a $j$-matching leaving one vertex $w$ uncovered. All its subsets contribute $(1+x)^j$. Next choose either incident edge of $w$ and take any subset of the $j-1$ fixed edges disjoint from it. These two additional families are mutually disjoint and avoid the first family. Therefore the cycle polynomial dominates $(1+x)^{j-1}(1+3x)$ coefficient by coefficient.

The number of odd cycles in the factor is even, say $2h$. Multiplying over components shows that $Z_G$ dominates

$$P_h(x)=(1+x)^{n-3h}(1+3x)^{2h},\qquad 0\le h\le d=\lfloor n/3\rfloor.$$

Every $P_h$ is itself attained on $2h$ triangles and $n-3h$ independent edges. Thus there are only $d+1$ polynomials to compare at a given order, even though the graph and its fractional edge weights are arbitrary.

## Compare coefficients at the endpoint

Set $K=n-d$. For a polynomial $P$ with nonnegative coefficients let $C_k(P)=\inf_{x>0} P(x)/x^k$. If $P=\prod_{i=1}^n(1+a_ix)$ with $a_i\ge0$, Newton’s inequalities make $b_j=[x^j]P/\binom nj$ log-concave with positive support an initial interval. For $0<k<n$ and $b_k>0$ we have

$$ b_k\ \ge\ C_k(P)/C_k((1+x)^n).$$

Indeed, the successive positive ratios $b_{j+1}/b_j$ decrease. Choose $t>0$ with $b_j\le b_kt^{j-k}$ for all $j$, using any slope between the adjacent ratios at $k$. At a terminal positive coefficient the upper ratios are zero. Then $P(x)/x^k\le b_k(1+tx)^n/(tx)^k$. Taking infima gives the inequality. The $P_h$ have the required product form after padding with $h$ zero factors.

Assume $n\ge9$, so $d\ge3$. At each $x>0$, $P_h(x)/x^K$ is the geometric interpolation, with weight $h/d$, of $P_0(x)/x^K$ and $P_d(x)/x^K$. Thus

$$C_K(P_h)\ge C_K(P_0)^{1-h/d} C_K(P_d)^{h/d}.$$

Since $P_d$ has degree $K$, $C_K(P_d)=9^d$ by taking $x\to\infty$. Write $n=3d+r$, $0\le r\le2$. Evaluating $P_0(x)/x^K$ at $x=2$ gives $C_K(P_0)\le(27/4)^d(3/2)^r<9^d$. The strict inequality follows from $(4/3)^3>(3/2)^2$. Therefore $[x^K]P_h>\binom nK$ for $h>0$, with equality for $h=0$. For $1\le n\le8$ the endpoint coefficients at $h=0,1,\ldots,d$ are

| $n$ | $K$ | $[x^K]P_h$ in increasing $h$ |
| ---: | ---: | --- |
| 1 | 1 | 1 |
| 2 | 2 | 1 |
| 3 | 2 | 3, 9 |
| 4 | 3 | 4, 9 |
| 5 | 4 | 5, 9 |
| 6 | 4 | 15, 33, 81 |
| 7 | 5 | 21, 42, 81 |
| 8 | 6 | 28, 51, 81 |

Log-concavity of $b_j$ interpolates between $b_0=1$ and $b_K\ge1$, yielding $b_k\ge1$ throughout $0\le k\le K$, strictly for $h>0$, $k>0$. If $G$ has a perfect matching and any additional edge, that edge avoids at least $n-2$ matching edges. It extends to a new $k$-matching for $1\le k<n$. If $G$ has no perfect matching, every factor above has $h>0$. These observations prove uniqueness in the stated range. Finally $P_d$ has no coefficients above $K$, proving the second branch of the minimum.

## A direct proof of exponential growth

One can answer the survey’s growth question without the capacity argument. Let a factor with $q$ odd cycles have maximum matching size $m=n-q/2$. Suppose $3k\le2n$ and set $t=\lfloor k/4\rfloor$. If $q\ge t$, assign positive matching sizes to at least $t$ of the cycles, distributing $k$ edges among the components within their matching capacities. This is possible since $t\le k\le m$ and every cycle has capacity at least one. Each of those $t$ nonempty cycle matchings has at least two distinct rotations (an odd cycle admits no nonempty rotation-invariant matching). This gives $2^t$ choices. If $q<t$, the count identity $2m+q=2n$ gives $m\ge k+t$. From a fixed $m$-matching, reserve $k-t$ obligatory edges and $t$ disjoint pairs, choosing one edge in each pair. The resulting $2^t$ matchings are distinct.

## Verification

`python3 check.py` checks the factor lower bound using an independent cycle matching enumerator, tests the coefficient comparison over a finite grid, checks weighted cubic expansions and directional second derivatives on exact rational matrices, and reproduces the six-vertex counterexample. `MatchingBounds.lean` checks the short endpoint table, the large-order endpoint comparison, the counting split in the direct growth proof, and the algebraic estimates in the weighted argument. The all-orders factor argument, Newton inequality application, and matrix identities are proved in the text.
