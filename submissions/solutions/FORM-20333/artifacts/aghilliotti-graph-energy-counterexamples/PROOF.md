# Counterexamples to the graph energy conjecture of Aouchiche, Caporossi and Hansen

Conjecture 5.13 of *Open problems on graph eigenvalues studied with AutoGraphiX* is false. In its case $r=5,n=34$, the graph obtained by moving one of the five hexagon attachments to an interior vertex of the four-vertex path has strictly greater energy than the proposed maximizer. Counterexamples also exist at order $6r+4$ for every $r\ge256$, and at every conjectured order $n\ge6r+4$ for every $r\ge400$. [Conjecture 5.13, p. 196](https://doi.org/10.1007/s13675-012-0001-9), [Authors' GERAD report](https://www.gerad.ca/en/papers/G-2012-27)

For a tuple $(a_1,a_2,a_3,a_4)$ of nonnegative integers, let $G(a_1,a_2,a_3,a_4)$ be formed from the four-vertex path and $r=\sum_i a_i$ disjoint hexagons. For each $i$, attach $a_i$ of the hexagons to path vertex $i$ by one bridge each, using one vertex of each hexagon. The graph is connected and bipartite, with $6r+4$ vertices and $7r+3$ edges. Its cycle rank is $r$. Its energy is the sum of absolute values of adjacency eigenvalues.

## An exact counterexample on 34 vertices

In the proposed graph the tuple is $(3,0,0,2)$, up to path reversal. The counterexample tuple is $(2,1,0,2)$. Both have 34 vertices and 38 edges.

Let $H(x)=(x^2-4)(x^2-1)^2$ denote the characteristic polynomial of a hexagon and $R(x)=x(x^2-1)(x^2-3)$ that of the five-vertex path obtained by deleting its attachment vertex. For $x$ with $H(x)\ne0$, eliminating the hexagons in $xI-A$ by the Schur complement gives
$$
\det(xI-A)=H(x)^r\det\left(
  \operatorname{diag}\left(x-a_i\frac{R(x)}{H(x)}\right)_{i=1}^4-A(P_4)
\right).
$$
The formula for each diagonal correction follows from the cofactor formula for the diagonal entry of the inverse hexagon block. Multiplying through gives a polynomial identity. Applying the tridiagonal determinant recurrence yields:
$$
\begin{aligned}
\chi_{G(3,0,0,2)}(x)&=(x^2-4)^3(x^2-1)^9\,U(x),\\
\chi_{G(2,1,0,2)}(x)&=(x^2-4)^2(x^2-1)^7\,V(x),
\end{aligned}
$$
where
$$
\begin{aligned}
U(x)&=x^{10}-17x^8+103x^6-263x^4+246x^2-16,\\
V(x)&=x^{16}-23x^{14}+215x^{12}-1051x^{10}+2878x^8-4378x^6\\
    &\qquad +3406x^4-1080x^2+64.
\end{aligned}
$$

Let $D=10^6$. In the table, a row with value $j$ denotes the interval $(j/D,(j+1)/D)$, and the two signs are the exact signs at its endpoints.

| Polynomial | $j$ | Endpoint signs |
|:--|--:|:--:|
| $U$ | 264878 | $-,+$ |
| $U$ | 1524098 | $+,-$ |
| $U$ | 1695123 | $-,+$ |
| $U$ | 2316100 | $+,-$ |
| $U$ | 2523727 | $-,+$ |
| $V$ | 275006 | $+,-$ |
| $V$ | 784929 | $-,+$ |
| $V$ | 1239163 | $+,-$ |
| $V$ | 1494186 | $-,+$ |
| $V$ | 1700539 | $+,-$ |
| $V$ | 2097760 | $-,+$ |
| $V$ | 2289920 | $+,-$ |
| $V$ | 2450299 | $-,+$ |

The intervals for each polynomial are disjoint. Each contains a positive root by the intermediate value theorem. Since $U$ and $V$ are even, the negative intervals contain the corresponding negative roots. These roots exhaust their respective degrees, so each interval contains exactly one root and all roots are simple. With the exact $\pm1,\pm2$ factors this gives
$$
\frac{46647852}{D}<E(G(3,0,0,2))<\frac{46647862}{D}
  <\frac{46663604}{D}<E(G(2,1,0,2))<\frac{46663620}{D}.
$$
Thus the counterexample beats the conjectured maximizer strictly. This example makes no minimality claim.

## Infinitely many counterexamples

For order $6r+4$, compare the conjectured attachment to the two endpoints of $P_4$ with the attachment of the $r$ hexagons as evenly as possible across all four path vertices. Here “as evenly as possible” gives each vertex either $\lfloor r/4\rfloor$ or $\lceil r/4\rceil$ hexagons.

The energy of a real symmetric matrix equals its trace norm, the sum of its singular values. We use the trace norm triangle inequality and the fact that suppressing all off-diagonal blocks of a block partition cannot increase the trace norm. For the latter, average conjugates by all diagonal matrices which act on each block by an independent sign. This leaves just the diagonal blocks and preserves the norm of every conjugate.

First consider a hub with $k$ attached hexagons after suppressing edges of the base path. The subspace of vectors on hexagons whose sum across copies is zero gives $k-1$ copies of the hexagon adjacency spectrum. On its orthogonal complement, unit-normalized symmetric vectors on the copies give a single hexagon with a new neighbor at the attachment vertex, joined by an edge of weight $\sqrt{k}$. Indeed the $k$ unit attachments combine into one coupling by $\sqrt{k}$. Denote the resulting seven-vertex symmetric matrix by $B_k$. Its energy satisfies
$$
2\sqrt{k}+2+2\sqrt{3}\ \le\ E(B_k)\ \le\ 2\sqrt{k}+8.
$$
For the lower bound, suppress edges from the attachment vertex to its two cycle neighbors by pinching the weighted edge and the remaining five-vertex path into separate blocks. A weighted single edge has energy $2\sqrt{k}$ and the five-vertex path has energy $2+2\sqrt{3}$. For the upper bound, apply the triangle inequality to the weighted edge and the hexagon separately. A hexagon has energy $8$.

The conjectured graph has only two occupied hubs. Each gives energy at most $8(k-1)+2\sqrt{k}+8=8k+2\sqrt{k}$ after suppressing the base path. For their attachment counts $a,b$ we have $a+b=r$ and $\sqrt{a}+\sqrt{b}\le\sqrt{2r}$ by Cauchy–Schwarz. Reintroducing the base path contributes at most its trace norm $2\sqrt{5}$. Hence the conjectured energy is at most
$$
8r+2\sqrt{2r}+2\sqrt{5}.
$$
The evenly distributed graph has four occupied hubs. Suppressing its base path and applying the lower estimate at the four hubs gives total energy at least
$$
8r+8\sqrt{\lfloor r/4\rfloor}-24+8\sqrt3
\ \ge\ 8r+4\sqrt{r-3}-24+8\sqrt3.
$$
Using $\sqrt2<3/2$, $\sqrt3>5/3$, $\sqrt5<9/4$, and $\sqrt r-\sqrt{r-3}\le3/\sqrt r$, the difference between the lower and upper bounds is strictly greater than
$$
\sqrt r-\frac{12}{\sqrt r}-\frac{91}{6}.
$$
For $r\ge256$ this is at least $16-12/16-91/6=1/12>0$.

For arbitrary order $n=6r+t$, $t\ge4$, distribute the hexagons as evenly as possible among vertices $1,2,t-1,t$ of the base path. In both graphs suppress the edges of the base path incident to these four vertices. This has removed at most four edges, and the remaining middle path with $t-4$ vertices contributes the same energy in both graphs. Suppressing these edges cannot increase the energy of the competitor, by pinching into the hubs and the middle path. For the conjectured graph, reintroducing these edges increases energy by at most $8$ by the triangle inequality. The argument above now uses $8$ in place of $2\sqrt5$ and shows that the difference is strictly greater than
$$
\sqrt r-\frac{12}{\sqrt r}-\frac{56}{3}.
$$
For $r\ge400$ this is at least $20-12/20-56/3=11/15>0$.

## Reproduction and scope

The companion Python checker generates both finite graphs, checks connectivity, bipartiteness and cycle rank, and computes the characteristic polynomial by exact integer matrix arithmetic. It verifies the stated factors, evaluates each root bracket using exact rational arithmetic, and proves the strict interval ordering. The companion Lean file independently checks the bracket endpoint signs, disjointness and strict energy interval ordering in exact integer arithmetic. The infinite family has the separate analytic proof above.

Li, Shi, Wei and Li studied the distinct tricyclic conjecture in the same source and obtained results for a substantial subclass. The examples above concern Conjecture 5.13 at cycle ranks at least five. [Tricyclic results](https://arxiv.org/abs/1312.0204)
