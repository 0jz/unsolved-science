# Sharp vertex and edge minima for P-gadgets

A P-gadget is a finite graph with a designated set $P$ of $z\geq 2$ ports. The graph has a perfect matching, and deleting any two ports leaves a graph with a perfect matching whenever it is nonempty. Deleting any subset of at least three ports must leave no perfect matching whenever the remainder is nonempty. These are conditions P1–P4 of Gutin and Kim. Their Conjecture 3.1 asks whether the XP-gadget minimizes the numbers of vertices and edges. [Gutin–Kim, §3](https://arxiv.org/abs/0805.3901v3) · [Bang-Jensen–Gutin, Conjecture 16.4.1](https://www.math.ucdavis.edu/~saito/data/digraphs/bang-jensen-gutin_digraph-book.pdf)

For every $z\geq5$, XP attains both minima, $2z-2$ vertices and $3z-5$ edges. The minima at $z=2,3$ are also given by these formulas. The literal empty-remainder exception in P4 allows $K_4$ with all four vertices designated as ports. At $z=4$ the published axioms therefore give minima of 4 vertices and 6 edges, both attained by $K_4$. Under the matching convention that the empty graph has an empty perfect matching and P4 forbids a perfect matching even on an empty remainder, XP attains both minima for every $z\geq2$.

## The internal matching deficiency

Suppose $z\geq3$, and assume that a matching covering all but four ports is prohibited. For the published axioms this holds as soon as $z\geq5$, and also for $z=4$ if at least one auxiliary vertex is present. For $z=3$ every use of the four-port assertion below is impossible already because there are only three ports.

Let $I=V(G)\setminus P$ and let $H=G[I]$. Take any two ports out of $G$, and choose a perfect matching $M$ of the remaining graph. No edge of $M$ joins two ports. Otherwise discard that edge, leaving a perfect matching after four port deletions. Therefore every one of the remaining $z-2$ ports is matched to a different internal vertex. Within $H$, the restriction $M_H$ leaves exactly these $z-2$ internal vertices unmatched.

The matching $M_H$ is maximum in $H$. If it is not, the symmetric difference with a larger matching contains an augmenting path in $H$. Its ends are two of the internally unmatched vertices and hence are matched to distinct ports in $M$. Removing the two incident port edges and switching along the augmenting path gives a perfect matching after four port deletions. This is prohibited. Thus the matching deficiency of $H$ is
$$
k=z-2.
$$
In particular $|I|\geq z-2$, giving at least $2z-2$ vertices. The argument holds for every $M$ after any two port deletions.

## Projecting onto a bipartite graph

Choose a Tutte–Berge set $S\subseteq I$ for $H$, so the number $d$ of odd components of $H-S$ satisfies
$$
d=|S|+k.
$$
For any maximum matching of $H$, an odd component needs at least one unmatched vertex or an edge to $S$. At most $k$ components can use the first option and at most $|S|$ can use the second. Since $d=|S|+k$, there is equality throughout. All vertices of $S$ are matched to distinct odd components, and every remaining odd component has exactly one unmatched vertex. All even components are matched internally.

Create a simple bipartite graph $B$ with the $d$ odd components on the left and $S\cup P$ on the right. Join an odd component to a right vertex when $G$ has an edge from that vertex into the component. Each edge of $B$ can be realized by a distinct edge of $G$, so $|E(B)|$ is at most the number of original edges of this form.

Deleting any two ports from $B$ leaves a perfect matching. Indeed, choose $M$ after deleting the same two ports from $G$. Its restriction to $H$ is maximum, so it matches each element of $S$ into a distinct odd component. The remaining components each have one $M_H$-unmatched vertex, matched in $M$ to a different remaining port. The projection of these $d$ edges is a perfect matching of $B$ after the chosen deletions.

## A bipartite edge lower bound

Suppose a bipartite graph has left part $D$ and right part $S\cup P$, and deleting any two distinct elements of $P$ always leaves a perfect matching. Put $k=|D|-|S|=|P|-2$, and assume $k>0$.

A left vertex of degree at most two has a neighbor in $S$. Otherwise its at most two neighbors can be deleted by choosing two ports, leaving it isolated. A left vertex $u$ of degree one with neighbor $s\in S$ can be removed together with $s$. In every tested deletion their edge is forced in a perfect matching. The smaller graph retains the matching property and the same value of $k$.

If $u$ has degree two, choose its neighbor $s\in S$ and let $x\ne s$ be its other neighbor. Remove $u$ and $s$. For each other left vertex $v$ formerly adjacent to $s$, insert an edge $vx$ if absent. This never increases the edge count. For any pair of deleted ports, choose a perfect matching before the removal. If it contains $us$, simply discard $us$. Otherwise it contains $ux$, so $x$ is present. The matching also contains $vs$ for a left vertex $v\ne u$. Replace the two edges by $vx$. Thus the smaller graph again has the required matching property with $k$ unchanged.

Each step removes one left vertex. Because $|D|=|S|+k$ and $k>0$, at termination at least $k$ left vertices remain and each has degree at least three. This proves that the original bipartite graph had at least $3k$ edges.

## The remaining edge and attainment

At least one edge of $G$ is outside the types represented in $B$. To see this, consider $H-S$. A component with more than one vertex contains an internal edge, which is outside those types. If all components are singleton, every internal vertex outside $S$ is in an odd component. In this case, if all edges were of the projected type, $G$ would be bipartite with sides of size $d$ and $|S|+z=d+2$. This contradicts its perfect matching. Consequently
$$
|E(G)|\ \geq\ |E(B)|+1\ \geq\ 3k+1=3z-5.
$$

The XP-gadget has ports $a,b,x_1,\ldots,x_{z-2}$, with auxiliary vertices $y_1,\ldots,y_{z-2}$. Its edges are $ab$ and $x_i y_i,a y_i,b y_i$ for every $i$. A perfect matching uses $ab$ and every $x_i y_i$. With two ports deleted, match each affected $y_i$ to an available one of $a,b$, and keep every unaffected $x_i y_i$. If both deleted ports are $a,b$, only the unaffected edges are needed. Deleting at least three ports leaves fewer ports than the number of auxiliary vertices, each of which can only match to a port. Hence those deletions are prohibited by the matching condition. XP realizes both bounds.

At $z=2$ at least two vertices and one edge are required, and XP attains these. The argument above gives the bound for $z=3$, where neither a port-port edge nor an internal augmenting path with two ends can occur after a pair of port deletions. At $z=4$ in the written definition, a graph with no internal vertices must be $K_4$, as every pair of complementary ports must form an edge. A graph with internal vertices satisfies the four-port prohibition and therefore needs at least 6 vertices and 7 edges. This completes both the literal and the intended versions.

## Source of the matching barrier

Tutte–Berge is the classical maximum-matching formula $k=\max_{S\subseteq I}(\operatorname{odd}(H-S)-|S|)$. The only part required here is existence of a set attaining equality. It also follows directly from Tutte’s perfect matching theorem. For $k\geq2$, append $k-2$ mutually adjacent universal vertices to $H$. This enlarged graph has even order and no perfect matching, since such a matching would leave at most $k-2$ internal vertices unmatched by its restriction to $H$. Any Tutte violating set must contain all new vertices, since otherwise the remainder is connected and has at most one odd component, and the empty set cannot violate the inequality in the even-order connected case. Thus some $S\subseteq I$ satisfies $\operatorname{odd}(H-S)-|S|>k-2$. The difference has parity $k$, so it is at least $k$. It cannot exceed $k$ by the odd-component counting argument for a maximum matching. For $k=1$, $H$ has odd order and a near-perfect matching, so it has exactly one odd component and $S=\varnothing$ suffices.

## Lean verification scope

The file PrintedFourPortException.lean checks all port deletions and perfect matchings for the stated $K_4$ exception directly in the kernel. BipartiteCompression.lean proves the quantified edge lower bound used in the proof by formalizing redirection and induction on the finite left part. It models robustness as existence of a saturating injection after every deletion of at most two ports. This holds in the projected graph because any deletion of fewer ports can be extended to two. PortVertexBound.lean checks the general vertex lower bound under the no-four-deletion condition. The internal augmenting-path and Tutte–Berge projection arguments connecting the original graph to this finite lemma are provided in the written proof.
