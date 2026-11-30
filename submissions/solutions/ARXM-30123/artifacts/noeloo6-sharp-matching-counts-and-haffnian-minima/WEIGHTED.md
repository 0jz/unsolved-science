# The cubic haffnian and a growing uniform-minimizer range

For a symmetric $N$-by-$N$ matrix $B$ with zero diagonal, let $H_k(B)$ be the sum over unordered $k$-edge matchings of the product of their edge entries. Let $\mathcal D_N$ consist of nonnegative such matrices with all row sums one. For even $N$, Friedland’s perfect-matching polytope is a subset of $\mathcal D_N$. The uniform matrix $U$ with off-diagonal entries $u=1/(N-1)$ belongs to both, since it is the average of all perfect-matching matrices. [Friedland, §6](https://arxiv.org/abs/1112.5632) · [Earlier local minimum and quadratic case](https://arxiv.org/abs/1102.2542)

**Cubic theorem.** At every even order $N\ge8$, the unique global minimizer of $H_3$ on $\mathcal D_N$ is $U$. Its value is $15\binom N6/(N-1)^3$. At $N=6$ a feasible matrix has value below the uniform one, so this is the exact order threshold for the cubic uniform-minimizer assertion on the perfect-matching polytope.

**General theorem.** Put $s=k-2$ with $2\le k\le N/2$. When $N>8s^2+8s-4$, $H_k$ is strictly convex on $\mathcal D_N$. Its unique minimizer is $U$, with value $N!/[2^k k!(N-2k)!(N-1)^k]$. A quantitative stability bound appears below. This includes every fixed $k$ once the order is sufficiently large.

## Exact expansion at the uniform matrix

Write $A=B-U$, $E=\sum_{i<j}a_{ij}^2$, and $R_i=\sum_j a_{ij}^2$. The row sums of $A$ and its total edge sum vanish. For any symmetric zero-diagonal matrix $C$ with edge sum $w$ and row sums $d_i$, counting unordered pairs of disjoint edges gives

$$2H_2(C)=w^2-\sum_i d_i^2+\sum_{i<j}c_{ij}^2.$$

Consequently $H_2(A)=E/2$. Delete vertices $i,j$ and put $a=a_{ij}$. The residual edge sum is $a$, the residual row sum at $t$ is $-a_{it}-a_{jt}$, and the residual edge square sum is $E-R_i-R_j+a^2$. Substitution gives

$$2H_2(A-\{i,j\})=4a^2-2(R_i+R_j)-2(A^2)_{ij}+E,$$

where deletion means the principal submatrix. Multiply by $a_{ij}$ and sum over unordered edges, counting each triple three times. All row-only terms vanish. This gives

$$6H_3(A)=4\sum_{i<j} a_{ij}^3-\operatorname{tr}(A^3).$$

In the expansion of $H_3(U+A)$ the linear part vanishes by symmetry. Each two-edge matching on $A$ leaves exactly $\binom{N-4}{2}$ choices for the last uniform edge. The exact gap is therefore

$$H_3(B)-H_3(U)=\tfrac12u\binom{N-4}{2}E+\tfrac16\left(4\sum_{i<j}a_{ij}^3-\operatorname{tr}(A^3)\right).$$

Since $a_{ij}\ge-u$, the edge cubic sum is at least $-uE$. On the all-ones orthogonal complement, $A=B+uI$. The largest eigenvalue there is at most $1+u$, since the symmetric stochastic matrix $B$ has operator norm one. In particular $\operatorname{tr}A^3\le2(1+u)E$. At $N\ge10$, $(N-4)(N-5)/(4(N-1))\ge5/6$ and $u\le1/9$. The gap is at least $(5/6-1/3-u)E\ge7E/18$.

For $N=8$ use the zero trace on the $d=N-1$ dimensional orthogonal complement. If $d$ real numbers of sum zero have maximum $M$, their cubic sum is at most $M(d-2)/(d-1)$ times their squared sum. For nonzero data write $S$ for the sum of positive entries, $P$ for their squared sum, $Q$ for the squared sum of the negative entries, and $V$ for the sum of absolute cubes of the negative entries. There are at most $d-1$ negative entries. Cauchy–Schwarz gives $Q\ge S^2/(d-1)$, $V\ge Q^2/S\ge QM/(d-1)$. Also $P\le MS\le(d-1)Q$. The positive cubic sum is at most $MP$, and these inequalities give $(d-1)(MP-V)\le(d-2)M(P+Q)$. The zero vector is immediate. Taking $d=7$, $M\le8/7$ in the gap gives

$$H_3(B)-H_3(U)\ge\left(3/7-2/21-20/63\right)E=E/63.$$

The earlier six-vertex witness divides the vertices into two triples and averages all nine perfect matchings using exactly one crossing edge. Cross edges get weight $1/9$ and within-triple edges $1/3$. The nine perfect matchings with one crossing and the six with three crossings give $H_3=9(1/9)(1/3)^2+6(1/9)^3=29/243$, below $3/25$ at $U$ by $4/6075$. This example is due to the cited submission. The precise minimum on the six-vertex polytope is not determined here. [Earlier certificate](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30123/jakeybakeypants-six-vertex-haffnian.json)

## Global convexity from the matching-covered vertices

Now let $A$ be any symmetric zero-diagonal direction with zero row sums, and let $B\in\mathcal D_N$. Continue to use $E,R_i$ for the edge and row square sums of $A$. For an $s$-matching $L$, let $B_L$ be its edge-product, $T$ its $2s$ covered vertices and $R$ its complement. Differentiating the matching polynomial twice gives

$$D^2H_k(B)[A,A]=2\sum_L B_L H_2(A_R).$$

Applying the two-edge identity to $A_R$ and dropping its nonnegative squared total edge sum gives

$$2H_2(A_R)\ge E-(2s+1)\sum_{v\in T}R_v.$$

Indeed, the removed squared edge mass is at most $\sum_{v\in T}R_v$. For $i\in R$, the residual row sum is $-\sum_{v\in T}a_{iv}$. Its square is at most $2s\sum_{v\in T}a_{iv}^2$ by Cauchy–Schwarz.

For $s\ge1$ sample a size-$s$ matching proportionally to $B_L$. Each size-$(s-1)$ matching blocks at most $2(s-1)$ units of edge weight, because every covered vertex has weighted degree one. The total edge weight is $N/2$. Counting extensions and their $s$ possible last edges gives

$$sH_s(B)\ge(N/2-2s+2)H_{s-1}(B).$$

This also proves positivity when the right-hand factor is positive, by induction from $H_0=1$. The sum of $B_L$ over matchings covering $v$ is at most $\sum_{u} b_{vu}H_{s-1}(B)=H_{s-1}(B)$ by deleting the edge at $v$. With $D=N/2-2s+2$ we obtain $\Pr(v\in T)\le s/D$. Averaging the residual bound, using $\sum_v R_v=2E$, therefore yields

$$D^2H_k(B)[A,A]\ge H_s(B) E\left(1-2s(2s+1)/D\right).$$

The right side is strictly positive for nonzero $A$ under the theorem’s threshold. For $s=0$ the two-edge identity gives $D^2H_2(B)[A,A]=E$ directly. Averaging $B$ over all simultaneous permutations of its vertices gives $U$, so strict convexity gives uniqueness. More explicitly, define $b_s=\prod_{j=0}^{s-1}(N/2-2j)/s!$ with $b_0=1$. Iterating the extension bound gives $H_s(B)\ge b_s$ on the whole domain. The first derivative at $U$ vanishes along every zero-row-sum direction by permutation symmetry. Integration of the second derivative on the segment from $U$ to $B$ gives

$$H_k(B)-H_k(U)\ge\tfrac12 b_s\left(1-2s(2s+1)/D\right)\sum_{i<j}(B_{ij}-U_{ij})^2.$$
