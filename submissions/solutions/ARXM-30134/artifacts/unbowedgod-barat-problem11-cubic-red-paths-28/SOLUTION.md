# Red paths of length at most 28 in cubic graphs

**ARXM-30134 · Problem 1.1 (János Barát), [arXiv:2411.10046v1, p. 2](https://arxiv.org/pdf/2411.10046v1#page=2)**  
**Submission handle** `unbowedgod`

**Theorem.** Every finite simple cubic graph $G$ has a vertex partition $V(G)=R\sqcup B$ with the following three properties.

1. Each vertex of $B$ has at most one neighbor in $B$.
2. Each vertex of $R$ has a neighbor in $R$.
3. Every simple path in $G[R]$ has at most 28 edges.

This answers Problem 1.1 by replacing the original ban on 3-edge red paths with a ban on 29-edge red paths. The theorem applies in particular to 3-connected cubic graphs. The proof uses the extremal coloring and neutral switches of [Barát and Blázsik, arXiv:2609.30893v1, §3](https://arxiv.org/pdf/2609.30893v1), who gave an 88-edge bound for subcubic graphs and described a 52-edge bound in Remark 28. Here cubicity guarantees two switch candidates per internal core vertex. Combining that fact with their rainbow-matching approach allows blocks of eight vertices. The argument below uses the Aharoni–Berger–Meshulam matching theorem.

## 1. An extremal red-blue partition

Call a partition *feasible* when it satisfies conditions 1 and 2. Such a partition exists by taking every vertex red. Fix one maximizing the number of red–blue edges, called the cut size.

Let the *core* be the subgraph induced by red vertices with at least two red neighbors. If a core vertex has three core neighbors, moving it to blue gives it no blue neighbors, preserves red support at its neighbors, and increases the cut by three. Hence the core has maximum degree two.

Call a core vertex $v$ *internal* when it has two core neighbors $p,q$. Let $x$ be its third neighbor. If $x$ is blue and has no blue neighbor, move $v$ to blue. The two old red core neighbors retain red support, the two blue vertices adjacent along $vx$ have blue degree one, and the cut increases by one. If instead blue $x$ has a blue neighbor $w$, its third neighbor $z$ must be red by feasibility and cubicity. Exchange the colors of $v$ and $x$. The new blue vertex $v$ has only red neighbors. The new red vertex $x$ has red neighbor $z$, and $p,q$ retain red neighbors. The cut gains $vp,vq,xw$ and loses $xz$, increasing by two. In both cases maximality is contradicted. Thus $x$ is red and outside the core, so $v$ is its unique red neighbor. Write $x_v=x$.

The two other neighbors of $x_v$ are distinct blue vertices by simplicity and cubicity. Let $y$ be either one. Exchange the colors of $v$ and $y$. The new blue vertex $v$ has no blue neighbors. The new red vertex $y$ supports $x_v$, and the core neighbors of $v$ retain red support. If $y$ had $b$ blue neighbors, the cut changes by $3-(3-b)+b=2b$. Maximality forces $b=0$. Call such $y$ a *switch candidate* for $v$.

A switch candidate cannot serve two distinct internal vertices $v,w$. Otherwise move $v,w$ to blue and their common candidate $y$ to red. Their two private leaves $x_v,x_w$ gain red support from $y$. Any remaining core vertex losing one red neighbor retains a red neighbor. If it loses both $v,w$, it is itself internal and retains its private leaf. The new blue vertices have no old blue neighbors and have at most one new blue neighbor each. Thus the partition is feasible. The cut increases by $6-3=3$ if $v,w$ are nonadjacent and by $4-3=1$ if they are adjacent. This contradicts maximality. Consequently all switch candidates belonging to different internal vertices are distinct.

## 2. Selecting separated switches

For each old red component $C$, define its *terminal region* $T_C$ by deleting all its internal core vertices and their private leaves. A red component with empty core is a single edge. If the core is nonempty, it is connected, since a leaf cannot be an interior vertex of a path between core vertices. A cyclic core has empty terminal region. A core path with at least two vertices has a terminal region consisting of its two endpoints and the red leaves at those endpoints. A one-vertex core has a terminal region consisting of the core vertex and its red leaves.

A terminal region is incident with at most eight distinct blue vertices. At an endpoint of a core path with at least two core vertices, let $s\in\{1,2\}$ be the number of its red leaves. The endpoint has at most $2-s$ blue neighbors, and each leaf has two, for at most $2+s\le4$ incidences on that end. The two ends together have at most eight. A single core vertex with $s\in\{2,3\}$ red leaves yields at most $(3-s)+2s\le6$ incidences. A red edge component has four such incidences.

Besides $x_v$, the other two neighbors of a switch candidate $y$ are red because $y$ has no blue neighbors. They cannot be internal core vertices, which have only red neighbors. They cannot be private leaves of any other internal vertex, since a switch candidate can serve only one. They therefore belong to one or two nonempty terminal regions.

Partition parts of each core into disjoint blocks of eight internal vertices as follows.

- On a core path with $n<8$ internal vertices use no block. For $8\le n<16$, use one block with $\lfloor(n-8)/2\rfloor$ uncovered vertices to its left and $\lceil(n-8)/2\rceil$ to its right. For $n\ge16$, write $n=8t+r$ with $0\le r<8$. Use $t$ blocks, with one at each end of the internal sequence and the $r$ uncovered vertices placed in one gap between blocks.
- On a core cycle of length $m<8$, use no block. For $m\ge8$, write $m=8t+r$ with $0\le r<8$. Place $t$ successive blocks around the cycle, leaving the $r$ uncovered vertices in one gap.

Construct an auxiliary edge-colored multigraph with a vertex for each nonempty terminal region. For every switch candidate of a center in a block, add an edge between the terminal regions containing the candidate's two external red neighbors. When both neighbors lie in the same region, connect that region to a fresh private dummy vertex. Parallel edges are allowed and every edge has the color of its block. Since each terminal region is incident with at most eight blue vertices, each candidate occurs only once, and the dummies have degree one, the maximum degree is at most eight. Every block gives exactly sixteen edges of its color.

Use the following form of the Aharoni–Berger–Meshulam theorem: a loopless edge-colored multigraph of maximum degree at most $D$ has a matching containing one edge of each color if every color class contains at least $2D$ edges. In the fractional-matching formulation, for each nonempty subfamily $I$ of classes the weight $1/D$ on each of their edges is feasible and has total weight at least $2|I|>2(|I|-1)$. See [Aharoni, Berger and Meshulam (2005)](https://doi.org/10.1007/s00039-005-0516-9) and the multigraph formulation and derivation in [Wdowinski, Theorems 1 and 14](https://arxiv.org/pdf/2401.06029). If there are no blocks take the empty selection. Otherwise the theorem with $D=8$ gives one candidate per block, and no terminal region is incident with two selected candidates.

## 3. Simultaneous recoloring and the path bound

Move every selected center to blue and every selected candidate to red. Three consecutive core vertices cannot all be selected, because a run of three vertices meets at most two blocks and there is just one selected center per block. Each new blue center had only red neighbors before recoloring, and its only possible blue neighbors now are selected core neighbors. It therefore has at most one blue neighbor. Old blue vertices acquire no blue neighbor. Each removed center's private leaf gains support from the selected switch, and that leaf in turn supports the switch. An unselected internal core vertex retains its private leaf, and a path endpoint retains at least one red leaf. All other red vertices retain their original red support. This establishes conditions 1 and 2 after the simultaneous recoloring.

First consider pieces induced by the old red vertices after removing the selected centers, before adding the switches. Each such piece is a path or cycle in the core with attached leaves, or a small star, an edge or an isolated private leaf. Every piece meeting an old terminal region has maximum path length at most 13. For an uncut core path with $n<8$ internal vertices, its $n+1$ core edges and at most two leaf edges give at most $n+3\le10$. For a core path with one block, there are at most four uncovered vertices at either end and at most seven unselected block vertices between a center and that end. Hence either terminal piece has at most eleven remaining internal vertices, one endpoint, and at most two leaf edges on a simple path, for at most 13 edges. In a path with at least two blocks the end blocks are flush with the ends of the internal sequence, so this count is at most $7+2=9$. Single-vertex cores and red edges contribute at most two edges per path.

For a piece lying between two chosen centers, there are at most seven surviving vertices from each block and at most seven from the uncovered gap. Thus there are at most 21 core vertices and at most $20+2=22$ edges on a simple path. This also bounds the pieces of a cycle with at least two blocks, including across the cyclic gap. An uncut cycle of length $m<8$ gives at most $(m-1)+2\le8$ edges on a path. A cycle with one block has $8\le m<16$, so its remaining $m-1$ core vertices yield at most $(m-2)+2=m\le15$ edges on a path. An empty run contributes no core piece. Every piece thus has maximum path length at most 22.

The selected switch vertices were isolated in the old blue subgraph, so there are no edges between them. Each connects to its own private leaf, now isolated in the old red pieces, and to one or two pieces meeting old terminal regions. The private leaf cannot also attach to another selected switch, because only one candidate is chosen for its center. A piece meeting a terminal region belongs to the single old red component defining that region. The matching ensures that no such piece attaches to two switches. Thus any new red component contains at most one switch. A path avoiding it has length at most 22. A path through it can use at most two incident edges and two subpaths in pieces of maximum path length 13. Its length is at most $13+2+13=28$. This proves the theorem.

## Verification

Run `python3 verify.py` in the work directory. The independent standard-library verifier enumerates every bounded offset and remainder in the path calculation. On an explicit 192-vertex cubic graph, it enumerates all simple red paths after each of 4,096 symmetry classes of switch choices, covering all 65,536 choices. It also enumerates all labeled cubic graphs of orders four and six and checks the core and switch properties in their extremal colorings.

```text
Block arithmetic PASS: terminal 13, unjoined 22, through a switch 28 edges
Cubic example PASS: 192 vertices, 4096 symmetry classes, maximum path 33 before / 15 after
Small graphs PASS: 71 labeled cubic graphs, 426 extremal colorings checked for core and switch properties
```

`Solution.lean` formalizes the simultaneous recoloring implication under the neighborhood hypotheses established in the proof and proves the unbounded natural-number versions of the path inequalities. The full graph theorem is established by the written proof, which supplies the extremal-coloring argument, block placement, and the application of the published rainbow-matching theorem.

The repository checker was run with Python 3.14 and Lean 4.36.0.

```sh
TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1 python3.14 ../../unsolved-science/tools/lean_check.py "$PWD/Solution.lean"
```

```text
[PASS] Solution.lean
   - axiom audit passed on 18 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
```
