# Algebraic collisions of subgraph centrality in directed graphs

**Answer to Deniskin and Benzi, Problem 1.** There is a strongly connected, loopless simple digraph with 512 vertices, all of indegree and outdegree 32, and vertices e and f for which
$$[e^{tL}]_{ee}-[e^{tL}]_{ff}=\tfrac23t^3(1-t).$$
Their subgraph centralities coincide at the algebraic parameter $t=1$. They have different numbers of closed walks of length 3 (difference 4), so they are noncospectral in the authors' sense. Here L is the ordinary 0–1 adjacency matrix. A smaller weighted witness on eight vertices and a construction prescribing arbitrary algebraic collisions follow below. [Problem 1, §3](https://arxiv.org/pdf/2111.06944)

For Problem 2, a separate construction gives arbitrarily many strict crossings on connected simple undirected graphs. The minimum number of vertices for each crossing count remains open. [Undirected construction and bounds](Undirected.md)

## A weighted witness on eight vertices

Start with the integer matrix
$$N=\begin{pmatrix}0&1&-1&0\\1&0&-1&1\\0&1&0&0\\0&0&1&0\end{pmatrix}.$$
It satisfies $N^4=0$. Compare its first two positions (indexed 0 and 1). The differences of their diagonal entries in $I,N,N^2,N^3$ are $0,0,1,-1$. Define
$$H=\begin{pmatrix}N&-N\\-N&N\end{pmatrix},\qquad A=2J+H,$$
where J is the eight-by-eight all-ones matrix. Every row and column sum of H vanishes. On vectors $(v,v)$ it acts by zero; on $(v,-v)$ it acts as $2N$. The J term contributes equally to both diagonal entries because it annihilates H on either side. Consequently
$$[e^{tA}]_{00}-[e^{tA}]_{11}=\tfrac12[(e^{2tN})_{00}-(e^{2tN})_{11}]=t^2-\tfrac23t^3.$$
The matrix $A-2I$ has zero diagonal and strictly positive integer off-diagonal weights. Its heat difference is the last polynomial times $e^{-2t}$. It vanishes at $t=3/2$, although the diagonal entries of its square differ by 2. Its restriction to the antisymmetric subspace contains a nontrivial Jordan block.

## Removing weights and obtaining equality at one

Construct a directed multigraph C with two clones $i_+,i_-$ for each index i of A. For $i\ne j$ put $A_{ij}$ parallel arcs from each clone of i to each clone of j. Put $2A_{ii}$ parallel arcs from each clone of i to its twin. There are no self-loops. This multigraph has 16 vertices and is regular of degree 32 in each direction.

Use its directed line graph L. Its vertices are the individual arcs, including distinct copies; there is exactly one directed edge from arc a to arc b if the head of a is the tail of b. This graph is simple and loopless, since C has no loops. It has $16\cdot32=512$ vertices. It is strongly connected since C is, and regular since C is. Choose one arc e from $0_+$ to $0_-$ and another f from $1_+$ to $1_-$.

Write C also for its adjacency matrix. On vectors constant within clone pairs it acts as $2A$. On the antisymmetric vector supported on the clones of i it acts as the scalar $-2A_{ii}$. The twin-to-twin entry of its exponential is therefore
$$[e^{sC}]_{i_-,i_+}=\tfrac12[(e^{2sA})_{ii}-e^{-2sA_{ii}}].$$
For i=0 and 1 the diagonal entries of A agree, so the difference of these twin entries equals $2s^2-\tfrac83s^3$.

For an arc $a:u\to v$ and integer $k\ge1$, $(L^k)_{aa}=(C^{k-1})_{vu}$. Closing a walk at the specified arc amounts to choosing its intervening $k-1$ arcs from v back to u. Hence the derivative of the heat difference in L equals the twin-entry difference in C. Integrating from zero gives $\tfrac23t^3(1-t)$ exactly. The coefficient of $t^3/3!$ is 4. L is nondiagonalizable: a diagonalizable matrix gives only a finite sum of pure exponentials, whereas a nonconstant polynomial cannot have that form (for example apply the square-free characteristic differential operator associated with its distinct eigenvalues).

## Prescribing an entire polynomial

For any nonzero $P\in\mathbb Q[t]$ divisible by $t^3$, there is a loopless, strongly connected, simple regular digraph whose heat difference for two vertices equals $M P(t)$ for a positive integer M. In particular one can prescribe any finite collection of positive algebraic collision parameters by using the product of their minimal polynomials times $t^3$. Their conjugates occur as well.

Write $P=\sum_{r=3}^D c_rt^r$. Let $m_1=0$ and choose $m_{r-1}=M r!c_r/4^{r-2}$ for $3\le r\le D$, clearing denominators with M. To realize these as diagonal moments, use the nilpotent shift $T e_i=e_{i+1}$ on indices $0,\ldots,D-1$, with the last basis vector sent to zero. Replace the first row of the identity by $(1,m_1,\ldots,m_{D-1})$ to obtain S. Its first column is still $e_0$, and its inverse is integral. Set $N=STS^{-1}$ and append a zero row and column as a separate control index b. Then $(N^k)_{00}-(N^k)_{bb}=m_k$ for $1\le k<D$, and the higher moments vanish.

Build H as above and take $A=qJ+H$ with integer $q>\max_{ij}|N_{ij}|$. This keeps all entries positive and both row and column sums constant. The diagonals at 0 and b agree by $m_1=0$. The same clone and line constructions give heat difference
$$\tfrac14\int_0^t\sum_{k=1}^{D-1}m_k\frac{(4s)^k}{k!}\,ds
 =\sum_{r=3}^D m_{r-1}\frac{4^{r-2}}{r!}t^r=MP(t).$$

## Why algebraic collisions are detectable

For a rational adjacency matrix B, use its spectral projectors and nilpotent parts over its splitting field to write a diagonal heat difference as $\sum_\lambda e^{\lambda t}p_\lambda(t)$ with algebraic polynomial coefficients. Explicitly the coefficient on $t^j$ in $p_\lambda$ is the diagonal-entry difference of $(B-\lambda I)^j E_\lambda/j!$, where $E_\lambda$ is the generalized eigenspace projector. If all polynomials vanish, all closed-walk counts agree. Otherwise compute the monic gcd G of the nonzero polynomials. It has rational coefficients: field automorphisms permute the eigenvalues and the associated polynomials and thus preserve their monic gcd.

For any nonzero algebraic t, Lindemann–Weierstrass gives linear independence over the algebraic numbers of the exponentials of the distinct algebraic numbers $\lambda t$. Equality of the centralities is therefore equivalent to $G(t)=0$. This also works with algebraic adjacency weights when the gcd is taken over the splitting field. For rational weights the nonzero algebraic collisions form a finite set closed under conjugation. Conversely the construction realizes every such finite conjugation-invariant set of nonzero algebraic numbers, with exactly those nonzero zeros, even for simple regular digraphs. Take a polynomial over the rationals with that root set, then multiply by $t^3$. The criterion is restricted to algebraic parameters; the example itself gives the heat difference for every real or complex parameter. [Authors’ diagonalizable result and use of Lindemann–Weierstrass](https://arxiv.org/pdf/2111.06944)

## Verification

Run `python check.py` using the standard library. It builds all 512 vertices, checks simplicity, regularity and reachability, and independently counts rooted walks at lengths zero through seven. The differences are $0,0,0,4,-16,0,0,0$. The all-length identity follows from nilpotency and the two decompositions above. Supply `--polynomial '0,0,0,1,-1'` to generate an integer transfer matrix for a polynomial without materializing its graph. Lean verifies the four-by-four nilpotency and moments and the polynomial evaluation. [Exact construction and walk counter](check.py) · [Lean certificate](JordanWitness.lean)

## Stronger version of the known directed infinite-crossing counterexample

Prior submission #88 settled Problem 3 using a disconnected weighted example. It also proved the comparison in Problem 4. For Problem 3, infinitely many strict reversals persist in a **loopless strongly connected simple 10-regular digraph on 14 vertices**. [Prior submission by rynkatze](https://github.com/Okidoki9903/unsolved-science/pull/88)

On two separate copies of the cyclic group of order seven take arcs with increments $\{1,2,4\}$ and $\{1,2,3\}$, respectively. Add both directions of every edge between the copies. Choose one vertex from each copy. The two-dimensional space of vectors constant on each copy has quotient with diagonal 3 and off-diagonal 7; it contributes equally to the two heat diagonals. On each copy's zero-sum space the cross-arcs act as zero. Thus the heat difference is exactly the difference of the two original circulant heat diagonals. The first rooted walk counts through length four in the original components are respectively $(1,0,0,6,12)$ and $(1,0,0,6,16)$, so the difference is nonzero.

Each component is a regular tournament. Its circulant adjacency is normal and its Hermitian part is $(J-I)/2$. Each nonconstant Fourier eigenvector therefore has eigenvalue with real part $-1/2$. None of those eigenvalues is real: a rational eigenvalue of an integer matrix is an integer, ruling out $-1/2$. After multiplication by $e^{t/2}$, the heat difference is a nonzero real trigonometric polynomial with no constant term, since each heat diagonal is one seventh of the trace. Its mean is zero and both signs recur for arbitrarily large positive times. Indeed the orbit of its finite collection of phases has compact torus closure; positive-time tails are dense there and every nontrivial character appearing has Haar mean zero. A nonzero continuous real function with zero mean takes both signs on this closure. The heat curves thus cross infinitely often.
