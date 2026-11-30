# Sharp unit-radius gaps on continuous graphs

Sections 3.1 and 3.2 of Grigoriev and Faulkner compare a finite simple graph with the metric graph obtained by giving every edge length one. Both extremal ratios have exact answers. The largest independence ratio on $n\ge2$ vertices is $\lfloor n/2\rfloor$. For graphs with continuous unit-cover number $k\ge1$, the largest vertex-cover ratio is $2-1/k$. The latter approaches two and never attains it. The complete graphs proposed in the paper attain both finite bounds. [Source questions and definitions](https://arxiv.org/pdf/2501.14554v2)

## Vertex cover

Write $\beta$ for the ordinary minimum vertex-cover size and $\beta_1$ for the minimum number of closed radius-one balls covering the metric graph. Distances between different components are infinite. Isolated vertices may be included as isolated metric points. They require their own ball and do not affect the discrete cover.

Take any unit cover with $p$ centers strictly inside edges and $q$ centers at vertices. Mark both endpoints of each interior center's edge and mark each vertex center. The marked set $T$ has size at most $2p+q$. It meets every edge. Indeed, if edge $ab$ has no marked endpoint, its midpoint lies on no supporting edge. A path from a center to that midpoint must first pass through a marked vertex, then travel to $a$ or $b$ along at least one full edge, then traverse the final half-edge. Its length is at least $3/2$, contradicting coverage.

For $k=p+q>0$ we can always cover the discrete edges with at most $2k-1$ vertices. If $|T|<2k$, use $T$. Otherwise $q=0$. Every center then lies at positive distance from the endpoints of its supporting edge. An unmarked vertex incident with an edge would be at distance strictly greater than one from every center, since reaching it from a marked endpoint requires at least one full edge. Hence **both** endpoints of every edge lie in $T$. Erase any one vertex of the nonempty $T$. Looplessness ensures that every edge still has a marked endpoint. Taking a minimum cover proves $\beta\le2\beta_1-1$.

On $K_{2k}$, take the midpoints of a perfect matching, as in the source paper. Each vertex is at distance $1/2$ from one of them. Every edge point is within $1/2$ of some endpoint, so the balls cover the whole continuum. Since $\beta(K_{2k})=2k-1$, the upper bound just proved forces $\beta_1=k$. More generally $\beta_1(K_n)=\lceil n/2\rceil$ for $n\ge2$: for odd $n$ use the same matching and put one additional center on the unmatched vertex. The lower bound follows from $n-1\le2\beta_1-1$.

Earlier work gives an exact polynomial-time algorithm for minimum continuous unit cover. Hartmann's matching lower bound, combined with the ordinary maximal-matching vertex-cover argument, also gives the coarse factor two. The direct rounding above works on the centers supplied and proves the sharp finite correction. [Hartmann, Lendl and Woeginger, §6](https://doi.org/10.1007/s10107-021-01646-x) · [Hartmann, *Facility Location on Graphs*](https://publications.rwth-aachen.de/record/951030/files/951030.pdf)

## Independent sets

Write $\alpha$ for the ordinary independence number and $\alpha_1$ for the largest number of metric points at pairwise distance at least two, with equality allowed as in §3.1. Consider any such packing with $p$ interior points and $q$ vertex points. Two occupied edge interiors cannot share an endpoint because the route through it has length strictly less than two. An occupied interior excludes both of its endpoints from the packing. Thus $2p+q\le n$. The $q$ vertex points are independent. When $p>0$, add an endpoint of any occupied interior edge to those $q$ vertices. If a packed vertex were adjacent to this endpoint, its distance to the interior point would be strictly less than two. Consequently $\alpha\ge q+1$ in this case.

Put $b=\lfloor n/2\rfloor\ge1$. If $p=0$, the packing has size at most $\alpha$. Otherwise $p\le b$, so $p+q\le b+q\le b(q+1)\le b\alpha$. On $K_n$, the midpoints of a matching of size $b$ are pairwise at distance two, and $\alpha(K_n)=1$. This also proves $\alpha_1(K_n)=b$ for odd $n$. For a single isolated vertex the ratio is one.

## Recognition under the paper's bramble definition

Definition 12 in §3.4 allows subtrees anywhere in the metric graph and asks for one hitting point inside each subtree. On any edge and for any $r>0$, choose a closed subarc of length $0<L<\min(r,1)$. For each positive integer $m$, put $m$ pairwise disjoint closed intervals of positive length inside that subarc, for instance the intervals with endpoints $(3i+1)L/(3m)$ and $(3i+2)L/(3m)$ measured from its start, for $0\le i<m$. These are subtrees under Definition 7. Every pair is at distance less than $r$, yet any hitting set needs at least $m$ points, and one point per interval suffices. Thus the orders of finite brambles are unbounded on every graph with an edge. For an edgeless graph any nonempty bramble is confined to one isolated vertex and has order one. The empty graph has order zero under the empty-family convention. This decides the recognition question for every finite threshold by inspecting whether an edge exists. The conclusion depends on the paper's allowance of arbitrary subarcs. [Definitions 7, 12 and 13](https://arxiv.org/pdf/2501.14554v2)

## Verification

The geometry and extremizers are proved above. Lean checks the finite vertex-cover rounding, including the one-vertex deletion, and the independence ratio deduction. The Python certificate checks the matching examples on complete graphs of orders 2 through 15. It verifies coverage of each full edge using exact integer distances on subdivided edges and a closed-interval test. [Lean certificate](MetricRounding.lean) · [Run with Python 3](check_examples.py)
