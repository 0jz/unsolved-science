# Arbitrarily many strict centrality crossings on simple undirected graphs

In Problem 2, Deniskin and Benzi ask whether simple graphs can be constructed with many values at which two vertices exchange rank. They report examples with at most three such crossings. For every k, two specified vertices in an explicit Cartesian product of complete bipartite graphs have at least k strict rank reversals. The product is itself connected, simple and bipartite. The construction gives upper bounds on the smallest witness size. Its optimal size remains open. [Source, §3](https://arxiv.org/pdf/2111.06944)

## One factor

In $K_{b,2b}$ fix a vertex u in the part of size b, and v in the part of size 2b. Put $C=\cosh(\sqrt{2}bt)$. Their centralities are $1+(C-1)/b$ and $1+(C-1)/(2b)$. This follows by splitting into the span of the two normalized part indicators, on which adjacency is the two-by-two matrix with off-diagonal $\sqrt2 b$ and zero diagonal, and its orthogonal complement, where adjacency is zero. The ratio is
$$R_b(t)=2(b+C-1)/(2b+C-1).$$
The ratio increases from one to two. At different b the change occurs at different times.

In a Cartesian product the adjacency matrix is the sum of commuting coordinate adjacencies acting on separate tensor factors. The matrix exponential is their tensor product, so rooted heat diagonals multiply. An integer exponent $e$ on $R_b$ is realized by $|e|$ copies, reversing the chosen pair in the copies if e is negative. All centralities are positive.

## Construction for every k

Set $m=k+1$, $B=[16(m+1)]^4$, and $b_i=B^i$ for $1\le i\le m$. Give the last scale exponent $e_m=1$ and every earlier scale exponent $e_i=2(-1)^{m-i}$. At sample times
$$t_j=\frac{1}{\sqrt2\, B^{j-1/2}},\qquad 1\le j\le m,$$
the factors with $i\ge j$ have nearly reached two, while the others are close to one. Here are explicit margins.

If $i<j$, then $x=\sqrt2 b_i t_j\le1/\sqrt B$. From $\cosh x-1\le x^2$ for $0\le x\le1$ and $\log(1+u)\le u$, one gets $0\le\log R_{b_i}(t_j)\le1/(2B)$. For $i\ge j$, $x\ge\sqrt B$, so
$$0\le\log(2/R_{b_i})\le b_i/(\cosh x-1)\le4B^m e^{-\sqrt B}<1/(16m).$$
The last bound uses $\sqrt B>m\log B+\log(64m)$, which follows from $\log y\le y$ and the chosen B. Both approximation errors are below $1/(16m)$.

The log ratio on the product therefore differs from $\log(2)\sum_{i\ge j}e_i=(-1)^{m-j}\log2$ by less than $2m/(16m)$. The signs alternate. Continuity and analyticity imply a strict rank reversal in each of the m−1 disjoint open intervals between consecutive times. The product has exactly $3^{2m-1} B^{m^2}$ vertices. This is a construction by finite graphs for every requested k.

## A four-crossing certificate

For k=4, much smaller scales already work. Take $b=(1,4,16,64,256)$ and exponents $(2,-2,2,-2,1)$. Put $z=e^{\sqrt2 t}$. At $z=26/25,8/7,8/5,3,8$, the ratio is successively above, below, above, below, and above one. All five comparisons are exact rational evaluations since $C=(z^b+z^{-b})/2$. The product has 84,537,841,287,168 vertices; the five comparisons use only its five scale parameters. Run `python crossings.py` to reproduce the signs without building the graph. [Exact checker](crossings.py)

## Upper bound from the first different walk count

For noncospectral vertices of a simple undirected graph let s be the number of nonzero terms in their heat difference $f(t)=\sum_{i=1}^s c_i e^{\lambda_i t}$, with distinct real exponents. Let h be the first length at which their rooted walk counts differ. The zero at the origin has multiplicity h. A nonzero sum of s exponentials with distinct real exponents has at most s−1 real zeros counted with multiplicity: divide by its first exponential and differentiate, use Rolle's theorem with repeated roots, and induct on s. Thus there are at most $s-1-h$ positive interlacing parameters. Since $h\ge2$ and $s\le d$, the source's $d-1$ bound for positive parameters cannot be attained by a noncospectral pair in a simple undirected graph. On bipartite graphs f is even, giving the stronger bound $\lfloor(s-1-h)/2\rfloor$.
