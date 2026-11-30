# Stability and robustness of metric dimension under positive edge weights

This note answers the invariance question in §3.2(2), the stability questions in §3.2(3), and the perturbation-radius questions in §3.2(5) of Jesse Geneson's *Prompt-to-Problems in Graph Theory*. We use the paper's convention that landmarks and objects are vertices of a finite connected graph and all edge weights are positive. [Problem source](https://doi.org/10.13140/RG.2.2.18774.92486)
The source is an author-uploaded preprint. Its Section 4 describes the ten sample problems as generated with an LLM and selected by the author, with novelty and correctness requiring independent validation.

Write $m(w)$ for the weighted metric dimension of a connected simple graph $G=(V,E)$ at weights $w\in\Omega=\mathbb R_{>0}^E$. A landmark set $S\subseteq V$ resolves the graph if for each distinct pair $u,v$ there is an $s\in S$ with $d_w(s,u)\ne d_w(s,v)$. Define $W(G)=\{w\in\Omega:m(w)=m(\mathbf1)\}$, where $\mathbf1$ is the all-unit weighting. A one-vertex graph has dimension zero throughout. The rest of the discussion assumes at least two vertices.

## Invariance under all positive weightings

The graphs for which $m(w)$ is independent of $w$ are exactly the paths. An end vertex of a path resolves it under all positive edge lengths. For the converse, fix a source $s$. For any simple paths $P,Q$ from $s$ to distinct vertices $u,v$, their edge incidence vectors differ. Indeed, the edge set of a nontrivial simple path determines its two endpoints, so sharing this set and the starting vertex would force their terminal vertices to agree. This also covers comparisons with a path of length zero.

Every $d_w(s,u)$ is the minimum length of a simple $s$–$u$ path. If $d_w(s,u)=d_w(s,v)$, some pair of such paths has equal length. Thus all such ties lie in a finite union of proper hyperplanes of the form
$$
(\mathbf 1_P-\mathbf 1_Q)\cdot w=0.
$$
This holds simultaneously for every source. Off that union, every vertex is itself a resolving set and $m(w)=1$. For a specific weighting with this property, number the edges and give them distinct powers of two. Different edge sets then have different lengths.

If an unweighted graph is resolved by one vertex $s$, its distance layers from $s$ are singletons. Each two consecutive layers are joined along a shortest path, and an edge can never join layers differing by more than one. It follows that the graph is a path. Every nonpath therefore has $m(\mathbf1)\ge2$ and also has positive weightings with $m(w)=1$.

Weights can increase the dimension above the unweighted value. Take a four-vertex path and a new vertex adjacent to its four vertices. The unweighted dimension is two, witnessed by the two ends of that path. Giving weight one to the four edges incident to the new vertex and weight three to the path edges makes the weighted metric equal to that of the four-leaf unit star. This metric has dimension three, because every pair of leaves omitted from a landmark set is unresolved. The distinct-powers weighting on the same graph gives dimension one.

## Stability cones and continuity

Take the finite hyperplane arrangement comparing lengths of simple paths with a common origin, including paths with different destinations. On each relatively open cell in the positive orthant, the orders of all such lengths, including ties, are fixed. For each vertex pair and each possible landmark, the equality or inequality of the two distances is therefore fixed. Every cell has a constant collection of resolving sets and constant metric dimension. This gives an exact finite procedure to construct $W(G)$ as a union of relatively open rational polyhedral cones.

There is also a description using closed cones. For a candidate landmark $s$ and vertices $u,v$, choose simple paths $P$ from $s$ to $u$ and $Q$ from $s$ to $v$. The corresponding tie region is given by $\ell_w(P)=\ell_w(Q)$ and by requiring $\ell_w(P)$ and $\ell_w(Q)$ to be at most the length of every competing path with the same endpoints. The distance tie set is the union of these cones over pair choices, intersected with $\Omega$. For a set $S$, the failure set is the intersection of the tie sets for all $s\in S$, followed by the union over distinct $u,v$. Thus $S$'s failure set is a finite union of closed rational polyhedral cones relative to $\Omega$. The superlevel set $\{w:m(w)\ge k\}$ is the intersection of the failure sets over all $S$ of size $k-1$, so has the same form. Here we use $1\le k\le |V|$, for which if there is a smaller resolving set it extends to one of size $k-1$. The exact level sets are differences of consecutive superlevel sets.

Each $d_w(s,u)$ is continuous as a minimum of finitely many linear functions. A resolving set at $w$ has, for each pair, a nonzero distance difference at some landmark. By continuity and finiteness the same set still resolves throughout a neighborhood of $w$. Hence $m$ is upper semicontinuous. Since the complement of the proper hyperplanes is dense and has $m=1$, continuity holds exactly at points with $m=1$. In particular $W(G)$ has empty interior and measure zero for every nonpath.

A dimension change can occur while each shortest path remains the same. In a three-leaf star with spoke lengths $(1,1,1)$ the dimension is two. At $(1,1+t,1+2t)$ for any $t>0$ the center resolves by itself. Every vertex pair has the same unique simple and shortest path throughout. The relevant comparison was between shortest paths to different destinations.

## Exact thresholds for a perturbation box

Fix input weights $w$. For $S\subseteq V$, write $F(S)$ for its failure set in $\Omega$. Set
$$
\rho(S)=\inf_{x\in F(S)}\|x-w\|_\infty,
$$
using $+\infty$ for an empty failure set. Then $S$ resolves for every positive perturbation in the closed radius-$\varepsilon$ box exactly when that box misses $F(S)$. If $S$ resolves at $w$, $\rho(S)>0$ by the continuity argument above.

For rational $w$, there is an exact finite linear-programming procedure to compute the threshold and test whether it is attained. Use the finite union of cones for $F(S)$ described above. For each cone $K$ defined by the selected path-length equalities and competing-path inequalities, first require $x_e\ge1$ for all edges. Homogeneity makes this feasible exactly when $K$ contains a positive point. For each surviving cone solve the linear program minimizing $r$ subject to $x\in K$, $x_e\ge0$, $r\ge0$, and $|x_e-w_e|\le r$ for all edges. A positive point in $K$ exists by the first step, so every nonnegative feasible $x$ is the limit of positive feasible points by mixing it with that positive point. The second linear program therefore computes the infimum over positive $x$. To test attainment, fix the optimal $r$, add $x_e\ge t$ for all edges, and check whether a positive $t$ is feasible. Take the smallest infimum over the cones and record attainment if any minimizing cone attains it. All these computations use rational linear constraints.

For the dimension threshold, let $\mathcal B(w)$ be the collection of minimum resolving sets at $w$ and set
$$
\varepsilon_*=\max_{S\in \mathcal B(w)} \rho(S).
$$
The robust dimension equals $m(w)$ when $\varepsilon<\varepsilon_*$ and strictly exceeds it when $\varepsilon>\varepsilon_*$. If $\varepsilon_*<\infty$, equality at the boundary holds exactly when at least one maximizing set has no positive failure point at its infimum. This follows because every robust set at any nonnegative radius must already resolve at $w$. If $\varepsilon_*=\infty$, the robust dimension equals $m(w)$ at every finite radius. More generally the same finite cone tests on every candidate set compute the robust dimension at any prescribed rational radius. In particular every finite positively weighted graph is robustly resolvable by a minimum set under sufficiently small perturbations.

## Which landmark sets have infinite robustness radius?

A nonempty set $S$ fails for some positive weighting if and only if there are distinct vertices $u,v$ and disjoint connected vertex sets $A,B$ such that $u\in A$, $v\in B$, $S\cap(A\cup B)=\varnothing$, and every component of $G-(A\cup B)$ meeting $S$ contains a vertex adjacent to both $A$ and $B$. This condition depends only on the graph and $S$. Its absence is equivalent to $\rho(S)=+\infty$ for every starting weighting.

For necessity, suppose $u,v$ are unresolved at $S$. Let $A$ be the vertices strictly closer to $u$ and $B$ the vertices strictly closer to $v$. Each of these sets is connected. For example, every vertex on a shortest $u$–$a$ path with $a\in A$ is strictly closer to $u$ than to $v$, by the triangle inequality. The remaining vertices are equidistant from $u,v$, including all of $S$. In a component of the remaining graph choose $z$ minimizing its common distance. The predecessor $a$ of $z$ on a shortest $u$–$z$ path is strictly closer to $u$ than to $v$ or is equidistant. The first alternative is thus forced, since an equidistant predecessor would be in the same component and have strictly smaller common distance. This gives an adjacent vertex in $A$, and the shortest $v$–$z$ path gives an adjacent vertex in $B$.

For sufficiency let $n=|V|$. Select unit-weight spanning trees inside $A$, inside $B$, and in every component of $G-(A\cup B)$ meeting $S$. In each such component choose one vertex $z$ adjacent to both $A$ and $B$ and select edges $az,bz$ with $a\in A,b\in B$. Set their weights to $3n-d_{T_A}(u,a)$ and $3n-d_{T_B}(v,b)$, using the two unit trees. All remaining edges have weight $10n$. The weights are positive. The direct tree-and-bridge paths from $u$ and from $v$ reach $z$ at distance $3n$. Any path using an unselected edge costs at least $10n$, and any path that first crosses from $A$ to $B$ via a different selected component uses two bridge edges, costing at least $2(3n-(n-1))>3n$. Within the selected subgraph every entry to this component is at $z$. It follows that the distance to each of its landmarks from either root is $3n$ plus the tree distance from $z$. Thus $u,v$ are unresolved at every landmark in $S$.

As a check, for a star with $b$ leaves of positive lengths $a_1,\ldots,a_b$ the robust dimension at radius $\varepsilon$ is
$$
\max\bigl(1,b-\alpha_\varepsilon\bigr),
$$
where $\alpha_\varepsilon$ is the maximum number of leaves with pairwise length differences strictly greater than $2\varepsilon$. Two leaves left outside $S$ are vulnerable precisely when their spoke lengths can be made equal within the allowed radius. If no outside pair can tie, any nonempty choice of the remaining leaves resolves across the box, and the center alone works when all leaf pairs are immune. For example spoke lengths $(1,2,4)$ give robust dimension one below radius $3/2$ and two at or above that radius.

## Reproduction

The companion Lean file proves the graph-theoretic implication used in the invariance characterization. Its theorem `WeightedMetric.path_of_injective_distance` takes a connected unweighted graph and an injective distance map from one vertex, and concludes that the graph is isomorphic to a path. The remaining statements are proved in this manuscript.

Run the companion checker with Python 3.10 or newer. It checks the explicit weighted examples, validates the positive integer weight construction against independent shortest paths on small graphs, and compares the star formula with exhaustive landmark and perturbation enumeration on a rational grid. The arguments above establish the general results. Earlier work uses weighted shortest-path metric dimension for source detection. [Weber, Kaibel and Sager](https://doi.org/10.1007/s11081-023-09869-x)
