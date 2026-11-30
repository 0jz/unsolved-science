# Local multiset dimension of bicyclic graphs with intersecting cycles

Farhan, Klavžar, Kuziak and Yero ask for the local multiset dimension of bicyclic graphs with intersecting cycles in §7.3, Problem 17 of their survey. This reproduces Open Problem 3.1 of Alfarisi, Susilowati, Dafik and Fadekemi. [2026 survey](https://arxiv.org/html/2607.10311v1#S7.SS3), [original question](https://wseas.com/journals/mathematics/2023/a165106-1749.pdf).

The new part here is the classification of theta cores with arbitrary attached trees, including the exact test for dimension two and its running time. For background, Alfarisi, Susilowati and Dafik studied cycle amalgamations, of which the figure-eight is the two-cycle case. The author’s institutional summary describes their results for cycles of equal parity and for mixed parity, with examples involving more than two cycles. We include a direct figure-eight argument for completeness. [Cycle amalgamation paper](https://doi.org/10.1063/5.0181077), [Susilowati’s summary](https://unair.ac.id/dimensi-multiset-lokal-pada-graf-amalgamasi-siklus/).

The bipartite equivalence and the upper bound obtained by extending a local basis of the leafless core were proved by Simanjuntak, Hasan and Anggarawan in Theorems 8 and 13, restated as Theorems 5.4 and 5.11 of the survey. We recall the short arguments because they are used in the theta classification. [Original theorems](https://arxiv.org/html/2507.15071v1), [Survey theorems](https://arxiv.org/html/2607.10311v1#S5.SS1).

A finite connected simple bicyclic graph has one more edge than vertex. The profile of a vertex relative to a set of landmarks is the unordered multiset of its distances to the landmarks. A set locally resolves the graph if the endpoints of every edge have distinct profiles. The local multiset dimension is the smallest cardinality of such a set.

## Exact answer

Remove leaves repeatedly to obtain the core. Let `h_p` be the greatest distance from a core vertex `p` to a vertex in the tree attached at `p`, with `h_p=0` if no tree is attached. The dimension depends only on the core and these heights.

- **Figure-eight core.** The dimension is 1 if both cycle lengths are even and 2 otherwise.
- **Theta core.** Let `U,V` be the branch vertices, and let `a ≤ b ≤ c` be the lengths of their three internally disjoint paths. If `a,b,c` have the same parity, the dimension is 1. Otherwise apply the following test. The dimension is 2 if the test succeeds and 3 if it fails.

For each pair `p,q` of distinct core vertices, write `d` for core distance, `D=d(p,q)`, and `F(x)=d(x,p)-d(x,q)`. Give each core edge `xy` either orientation and put `Δ_p=d(y,p)-d(x,p)`, `Δ_q=d(y,q)-d(x,q)`.

1. Discard `(p,q)` if any core edge has `Δ_p=Δ_q=0`.
2. For each core edge with `Δ_p=-Δ_q ≠ 0`, forbid the integer `-[F(x)+F(y)]/2`.
3. Also forbid every integer `k` with `|k| ≥ D+1` and `k ≡ D+1 (mod 2)`.
4. The test succeeds if some retained pair has an integer `k ∈ [−h_q,h_p]` that is not forbidden.

This is an explicit formula from the three path lengths and the heights, using the distance formulas below. It is evaluable in `O(n+γ^2)` time, where `n` is the order and `γ` is the order of the core. A successful test gives a basis by taking depths `max(k,0)` and `max(-k,0)` at `p` and `q`, respectively. The proof below gives a basis when the test fails.

## Reduction to the core and the two-landmark test

Leaf removal leaves a connected core with minimum degree two and with edge excess one. Since the sum of `deg(v)-2` over its vertices is two, it has either one branch vertex of degree four or two branch vertices of degree three. Following degree-two paths yields two cycles meeting at one vertex, three paths joining two branch vertices, or two vertex-disjoint cycles joined by a path. The last case has no intersecting cycles. The removed edges form trees rooted at individual core vertices, since a removed cycle or a removed path joining two core vertices would have survived. Core distances therefore agree with distances in the graph. If all landmarks are in the core, every attached-tree edge changes all distances by one in the same direction, so a basis of the core also resolves the graph.

A connected graph with an edge has dimension 1 precisely when it is bipartite. For any single landmark, absence of equidistant adjacent vertices would give a bipartition by distance parity. Conversely, in a bipartite graph the ends of each edge have opposite distance parities relative to any landmark.

Now suppose the core is nonbipartite. Any two landmarks projecting to the same core vertex fail, since that vertex is equidistant from the endpoints of some core edge. For distinct projections `p,q`, let the selected depths be `s,t`. The distance multiset at a core vertex `x` is

~~~text
{d(x,p)+s, d(x,q)+t}.
~~~

On an edge the increments are in `{-1,0,1}`. Two such profiles can agree coordinate by coordinate exactly when both increments are zero. They can also agree by swapping the two coordinates. If the increments are nonzero, swapping requires opposite increments and vanishing sum of the differences of the coordinates at the two ends. Conversely these conditions imply a swap, since the coordinate sums are already equal. The resulting equation is `2(s-t)=-F(x)-F(y)`. The right side is even since opposite increments change `F` by two. This proves steps 1 and 2.

An edge of an attached tree automatically resolves if the two landmarks lie on its same side, since both distances change in the same direction. The remaining edges lie on the path from `p` to the first landmark or the path from `q` to the second. For an edge on the first path, whose endpoints have depths `j,j+1` from `p`, the profiles are

~~~text
{s-j, t+D+j}, {s-j-1, t+D+j+1}.
~~~

They agree precisely when `s − t = D + 2j + 1`. On the second path the same calculation gives `t − s = D + 2j + 1`. For every feasible pair `s,t`, a nonnegative integer `j` satisfying either equation lies on the indicated path. For example `s − t = D + 2j + 1` implies `j<s`. This proves step 3. Every depth from zero through `h_p` occurs on the path to a farthest vertex. The achievable differences are exactly the integers from `-h_q` to `h_p`. This proves step 4 and the claimed witness construction.

## Three or fewer core landmarks

### Figure-eight

Write `U` for the common vertex. Take one neighbor of `U` from each cycle as landmarks. On either cycle, the distance to the other cycle's landmark is the distance to `U` plus one. Consider the two unshifted distances to `U` and its chosen neighbor in the current cycle. If the cycle is even, these two distances have opposite parities at every vertex, so after adding one to the distance to `U`, their difference is even. The edge increments are both nonzero, and a swap would require the difference at each endpoint to be `1` or `-1`. Thus there is no collision.

For an odd cycle of length `2m+1`, along the longer arc from `U` to the chosen neighbor the two unshifted distances at index `i`, `0 ≤ i ≤ 2m`, are `min(i,2m+1-i)` and `min(2m-i,i+1)`. Their horizontal steps are at edges `i=m` and `i=m-1` respectively. On the other edges of that arc the increments have the same sign. Hence neither a simultaneous tie nor a swap occurs on the longer arc. On the direct edge between the adjacent vertices the shifted profiles are `{1,1}` and `{0,2}`. Thus the two selected vertices resolve both cycles and all attached trees.

### Theta with both branch vertices as landmarks

Index points on a path of length `L` from `U` by `i=0,…,L`. The distances to `U,V` are

~~~text
u_i = min(i, a + L − i)
v_i = min(L − i, a + i)
~~~

Let `α=(L-a)/2` and `β=(L+a)/2`. On the real interval `[α,β]`, these two distance functions are `i,L-i`. To its left they both increase by one per unit and to its right they both decrease by one per unit. If an integer edge straddles a half-integer endpoint of that interval, one of the two distances is unchanged and the other changes by one in the direction of the nearby exterior interval.

Suppose a third landmark `W` is not in the interior of the path under consideration and has `δ=d(V,W)-d(U,W) ≠ 0`. Its distance is

~~~text
w_i = min(d(U,W)+i,d(V,W)+L-i)
~~~

with peak at `γ₀=(L+δ)/2`. By the triangle inequality, `|δ| ≤ a`, so `γ₀ ∈ [α,β]`. Every edge outside or straddling the central interval changes the sum `u_i+v_i+w_i`. On an exterior edge the two branch terms change by two with the same sign, and on a straddling edge the third term has the same sign as the change in the branch sum or is zero. For a central edge this sum changes unless `w_i=w_{i+1}`. On such an edge a collision would, after removing the common `W` entry, require `{i,L-i}={i+1,L-i-1}`, which requires `i+1/2=L/2`. The tie in `w_i` occurs at `i+1/2=γ₀ ≠ L/2`. Hence `U,V,W` resolves every edge of such an external path.

If `a ≥ 3`, take `W` at position 1 on a shortest `U,V` path. Here `δ=a-2 ≠ 0`, and the other paths resolve by the preceding argument. On the shortest path the branch sum is constant and the third distance `|i-1|` changes on every edge, so this triple resolves the entire core.

The same external-path argument applies when `a=2` and `c ≥ 4`, by choosing `W` at position 1 on a longest path, or when `a=1` and a secondary path has odd length `L ≥ 3`, by choosing `W` at position 1 on that odd path. In either case its path length `L` satisfies `L ≥ a+2`, and `d(U,W)=1`, `d(V,W)=1+a`. On its own path, for `i ≥ 1`,

~~~text
w_i = min(i-1,1+a+L-i),
~~~

with peak at `β+1`. On the first edge the branch sum rises by two and `w_i` decreases by one. On all later exterior edges the branch sum changes by two. On central edges `w_i` increases by one, and on a straddling edge at `α` both the branch sum and `w_i` increase. There is no straddling edge at `β` for `a=1` and odd `L`, since `β` is integral. For `a=2` and odd `L=2m+1`, a straddling edge at `β` has endpoints `m+1,m+2` and profiles `{m+1,m,m}` and `{m+1,m-1,m+1}`, which are distinct. This exhausts the edges of the path containing `W`.

### Theta with a = 1 and two even secondary paths, and the small cores

Let the even paths have lengths `2k` and `2ℓ`, and choose their first interior vertices as the two landmarks `S,T`. If at least one length is at least four this pair resolves. To see it on the path containing `S`, length 2 gives two edges distinguished by the zero distance to `S`. If the length is `2k ≥ 4`, the first edge has profiles `{1,1}` and `{0,2}`. For indices `i ≥ 1`, the distance to `S` is `min(i-1,2k+2-i)`, with peak at `k+3/2`.

- If `2ℓ ≥ 4`, the distance to `T` is `min(i+1,2k+2-i)`, with peak at `k+1/2`. The horizontal steps are on consecutive edges. No edge has equal profiles, since either the increments have the same sign or exactly one increment vanishes.
- If `2ℓ=2`, the distance to `T` is `1+min(i,2k-i)`. The only edge with opposite nonzero increments after the first edge is at `i=k`. Its profiles are `{k-1,k+1}` and `{k,k}`.

This also handles the other secondary path by interchanging the landmarks. The edge `UV` has profile `{1,1}` at `U` and has at least one entry 2 at `V`.

The remaining nonbipartite theta cores are `(1,2,2),(2,2,3),(2,3,3)`. In each of these use `U` and the first interior vertices of the two paths of equal length. For completeness, the table lists the sorted profiles in order `U,V`, then the internal vertices of the paths in increasing order of index, processing paths in the order of the displayed length tuple.

| Lengths | Sorted profiles in vertex order |
| --- | --- |
| `(1,2,2)` | `(0,1,1),(1,1,1),(0,1,2),(0,1,2)` |
| `(2,2,3)` | `(0,1,1),(1,1,2),(0,1,2),(0,1,2),(1,2,2),(2,2,2)` |
| `(2,3,3)` | `(0,1,1),(2,2,2),(1,2,2),(0,1,2),(1,2,3),(0,1,2),(1,2,3)` |

On all other edges of the original graph, the core landmarks distinguish the endpoints by the tree argument. This establishes the upper bound of three in every case.

## Evaluation in quadratic time

After leaf peeling, compute all heights by traversing the attached trees and trace the core paths once. For a core vertex `p` at position `j` of a path of length `B`, the formulas for its distances to `U,V` are `min(j,a+B-j)` and `min(B-j,a+j)`. For any path `P` of length `L`, the distance to its position `i` is the minimum of `d(p,U)+i` and `d(p,V)+L-i`, with `|i-j|` also included if `p` lies on `P` at position `j`. These formulas consider the direct path and the routes through either branch vertex.

For a fixed pair of projected vertices, partition each path at the floors and ceilings of the breakpoints of the two distance functions. Each is the minimum of two affine functions and possibly one absolute value, so there are a bounded number of breakpoints. They can be obtained from the crossings of the lines of slopes `1,-1` and the vertex of the absolute value. Every resulting interval of length at least two has constant slopes on all its integer edges. An interval of length one is evaluated by its endpoints. When slopes are opposite, `F` changes by two per edge and the forbidden integers form one step-two interval. When both increments vanish there is an immediate discard, and otherwise there are no forbidden integers on that interval. The bridge conditions add up to two step-two intervals after intersecting with `[-h_q,h_p]`. The uncovered integers can be found by merging the forbidden intervals separately by parity. This takes constant time per projected pair on a word RAM with `O(log n)`-bit integers, giving the stated `O(n+γ^2)` time.

As a small example, the `(1,2,2)` theta has dimension three. Its branch vertices are adjacent twins, and the two internal vertices are twins. A two-landmark set would need one branch vertex and one internal vertex, but these selected vertices are adjacent and both have profile `{0,1}`. Attaching one leaf to `U` lowers the dimension to two, with the new leaf and `V` as a basis.

## Reproduction

Run `python verify.py` with Python 3.10 or newer. The program evaluates the parity-interval test on every simple theta core with sorted path lengths at most ten, each with seven attachment profiles. It also checks one attached graph for every pair of figure-eight cycle lengths from three through ten. An independent breadth-first-search calculation verifies the proposed bases and exhaustively rules out smaller bases on these graphs. The general result is proved above. `PairCollision.lean` checks the two-landmark collision identity and the attainable depth interval in Lean 4.

Run `python audit_pair_test.py` to reproduce a separate audit of the pair test on 150 sampled theta cores with path lengths up to 55 and attachment heights up to 40. The audit uses breadth-first search and checks every feasible offset for up to 50 sampled projected pairs per core.
