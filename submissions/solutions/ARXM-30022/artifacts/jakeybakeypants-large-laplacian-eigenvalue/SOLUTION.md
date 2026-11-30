# ARXM-30022 · A quadratic-form proof of the σ = 1 classification

Let $G=(V,E)$ be a finite simple undirected graph of order $n\ge1$, with $m$ edges, degrees $d_u$, and combinatorial Laplacian $L=D-A$. Put $a=2m/n$. Define $\sigma(G)$ as the number of eigenvalues of $L$ at least $a$, counted with multiplicity.

**Classification.** For $n=1$, the unique graph $K_1$ has $\sigma=1$. For $n=2$, exactly $K_2$ has $\sigma=1$. For $n\ge3$,
$$
 \sigma(G)=1\quad\Longleftrightarrow\quad
 G\cong K_{1,m}\sqcup(n-m-1)K_1
 \quad\text{with}\quad m=1\ \text{or}\ 2m>n.
$$
Writing $r=n-m-1$, the allowed isolate counts are $r=n-2$ or $0\le r\le\lceil n/2\rceil-2$, as in Das and Mojallal, Theorem 4.2.

For the singleton $L=[0]$ and $a=0$, so the sole eigenvalue is counted by the inclusive comparison. One can write $K_{1,0}=K_1$, but the singleton belongs to the $n=1$ clause. Order zero is excluded because $2m/n$ is undefined. At order two, the spectra are $(0,0)$ for $2K_1$ at threshold $0$, and $(2,0)$ for $K_2$ at threshold $1$.

## Quadratic forms and the second degree

Write $\mu_1\ge\mu_2\ge\cdots\ge\mu_n$ for the eigenvalues. The trace is $2m$, so $\mu_1\ge a$. For $n\ge2$, $\sigma=1$ is therefore equivalent to $\mu_2<a$. The energy identity
$$
 Q_L(x)=x^{\mathsf T}Lx=\sum_{uv\in E}(x_u-x_v)^2
$$
follows by expanding the squares. Dropping edges only decreases the form. A two-dimensional plane on which $Q_L(x)\ge c\|x\|^2$ gives $\mu_2\ge c$, with strict inequality if the form inequality is strict for every nonzero vector of the plane. Indeed, the plane contains a nonzero vector perpendicular to a first eigenvector, whose Rayleigh quotient is at most $\mu_2$.

For linearly independent $u,y$, let $M=L-cI$, $P=u^{\mathsf T}Mu$, $Q=y^{\mathsf T}My$, and $B=u^{\mathsf T}My$. If $P>0$ and $PQ>B^2$, then the form of $M$ is positive on every nonzero vector of the plane. This follows from
$$
 P\bigl(P\alpha^2+2B\alpha\beta+Q\beta^2\bigr)
  =(P\alpha+B\beta)^2+(PQ-B^2)\beta^2.
 \tag{1}
$$
Write $e_v$ for the coordinate vector at $v$.

Choose a vertex $v$ of maximum degree $D$, and write $d=\max_{u\ne v}d_u$. We first show $\mu_2\ge d$ when $d\ge2$. Take $w\ne v$ of degree $d$. If $v,w$ are nonadjacent the coordinate plane spanned by $e_v,e_w$ gives the bound, as it has diagonal entries $D,d$ and zero off-diagonal entry. If they are adjacent, choose exactly $k=d-1$ other neighbors for each. Let $R$ be the union of the two sets of chosen neighbors and $\ell=|R|$, so $1\le\ell\le 2k$. Use vectors with values $p+h,p-h$ at $v,w$, value $-2p/\ell$ on $R$, and zero elsewhere. These vectors form a two-dimensional plane. The squared norm is $2h^2+2(1+2/\ell)p^2$. The edge $vw$ and the $2k$ chosen edges contribute $(4+2k)h^2+2k(1+2/\ell)^2p^2$. Subtracting $d$ times the norm squared leaves
$$
 2h^2+2(1+2/\ell)(2k/\ell-1)p^2\ge0.
 \tag{2}
$$
Thus $d\ge a$ rules out $\sigma=1$ when $d\ge2$.

## The case $a>d\ge2$

Set $g=D-d$, $t=a-d$, and $M=L-aI$. Because $D\le n-1$ and the other degrees are at most $d$,
$$
 1\le g\le n-1,\qquad n\ge4,\qquad 0<t\le g/n<1.
 \tag{3}
$$
In particular $e_v^{\mathsf T}Me_v=g-t>0$. Put $S=\{w\in V\setminus\{v\}:d_w=d\}$, $s=|S|$, $T=V\setminus(S\cup\{v\})$, $j=|T|$, and $b=n-1-D$. Thus $b$ counts the nonneighbors of $v$ other than $v$. Put $C=\sum_{u\in T}(d-1-d_u)\ge0$. The degree sum gives
$$
 nt=D-d-\sum_{u\in T}(d-d_u)=s-b-d-C.
 \tag{4}
$$
In particular $s>b+d$.

**There is an edge within $S$.** Let $w,z$ be its endpoints and set $y=e_w-e_z$. With $u=e_v$, the coefficients in (1) are $P=g-t$, $Q=2(1-t)$, and $B=A_{vz}-A_{vw}$, so $B^2\le1$. By (3),
$$
 PQ\ \ge\ \frac{2(n-1)g(n-g)}{n^2}
 \ \ge\ \frac{2(n-1)^2}{n^2}\ >\ 1.
$$
For the second inequality, $g(n-g)-(n-1)=(g-1)(n-g-1)\ge0$. For the last, $2(n-1)^2-n^2=n(n-4)+2>0$. Thus (1) proves $\mu_2>a$.

**The set $S$ is independent and some $w\in S$ is nonadjacent to $v$.** More than $d$ vertices in $S$ are adjacent to $v$, by $s-b>d$. Retain the edges from $v$ to any $d$ of them. All $d$ neighbors of $w$ lie in $T$, so retaining its incident edges gives a second star disjoint from the first. Each star $K_{1,d}$ has the eigenvector with value $d$ at the center and $-1$ at each leaf, of eigenvalue $d+1$. The two vectors, extended by zero, give a plane on which the retained edges contribute $(d+1)\|x\|^2$. Since $d+1>a$, again $\mu_2>a$.

**The set $S$ is independent and all of $S$ is adjacent to $v$.** All $b$ nonneighbors of $v$ lie in $T$. Each vertex of $S$ has $d-1$ neighbors in $T$, and $j-b$ vertices of $T$ are adjacent to $v$. Consequently
$$
 s(d-1)\le \sum_{u\in T}d_u-(j-b)\le j(d-2)+b.
 \tag{5}
$$
If $d=2$, this gives $s\le b$, contrary to (4). If $j\le s$, (5) also gives $s\le b$. Hence $d\ge3$ and $j>s$. By (4), $nt<s$ and $n=1+s+j>2s$, so $t<1/2$. Moreover $g=s+j-b-d>j$. The integer inequalities $g>j>s>b+d\ge3$ give $g\ge6$, hence $g-t>4$.

Let $X=\{u\in T:d_u\le d-2\}$. Every member contributes at least one to $C$, so $|X|\le C<s$ by (4). At most $|X|(d-2)$ edges from $S$ go to $X$. The number going to $T\setminus X$ is therefore at least
$$
 s(d-1)-|X|(d-2)=s+(s-|X|)(d-2)>s.
$$
Some $w\in S$ thus has two distinct neighbors $p,q\in T\setminus X$, each of degree $d-1$. With $u=e_v$ and $y=2e_w-e_p-e_q$, direct evaluation gives
$$
 P=g-t>4,\qquad
 Q=6-6t-2A_{pq}>1,\qquad
 B=-2+A_{vp}+A_{vq}\in[-2,0].
$$
In $Q$, the diagonal contributes $-2-6t$, the $wp,wq$ off-diagonal entries contribute $8$, and the $pq$ off-diagonal term is $-2A_{pq}$. Thus $PQ>4\ge B^2$, and (1) proves $\mu_2>a$.

## The case $d\le1$ and the converse

Suppose $n\ge3$. An edgeless graph has all $n$ eigenvalues counted. If every edge of a nonempty graph meets $v$, the graph is a star with isolates. If there is an edge missing $v$, its endpoints both have degree one, so it is disjoint from every other edge. When $m\ge2$, retain that edge and any other edge. The difference vectors on the endpoints give a plane on which the retained edges contribute $2\|x\|^2$. Since $a\le((n-1)+(n-1))/n<2$ by the degree bound, this graph has $\sigma\ge2$. When $m=1$, the graph is $K_2$ with isolates. All graphs with $\sigma=1$ therefore have the claimed shape.

For a star with $m\ge1$ edges and $r=n-m-1$ isolates, the eigenvalues are $m+1$ once, $1$ with multiplicity $m-1$, and $0$ with multiplicity $r+1$. A basis comes from the vector with value $m$ at the center and $-1$ at the leaves, the leaf-supported vectors with sum zero, the constant vector on the star, and the isolate coordinate vectors. Here $0<a=2m/n\le m<m+1$ since $n\ge2$. If $m=1$, only the first eigenvalue qualifies. For $m\ge2$, only the first qualifies exactly when $1<a$, or $2m>n$. Equality counts the eigenvalue $1$. For the isolate formulation, $2m>n$ is equivalent to $m\ge\lfloor n/2\rfloor+1$, or $r\le\lceil n/2\rceil-2$.

## Integer certificates

For an input graph, the companion Python program constructs a certificate and checks it using integer arithmetic. The graph JSON has a positive integer `n` and an `edges` array of pairs of distinct vertices numbered from zero through `n-1`. For example, save `{"n":4,"edges":[[0,1],[1,2],[2,3]]}` as `graph.json`.

```sh
python3.12 -B verify.py graph.json > certificate.json
python3.12 -B verify.py graph.json --verify certificate.json
```

For the excluded graphs the certificate gives two integer vectors. Linear independence is checked by the Gram determinant. The verifier then checks both diagonal entries and the determinant of the restriction of $nL-2mI$ to their span, which proves that $\mu_2\ge 2m/n$. In the adjacent-degree construction, take the two basis vectors with $(h,p)=(1,0)$ and $(h,p)=(0,\ell)$ to clear denominators in (2). For a star with at least two leaves and average degree at most one, use the top eigenvector and the difference of two leaf coordinates. For a graph with $\sigma=1$, the certificate identifies the singleton or a center incident to every edge and verifies the threshold using the spectrum above. The proof supplies a witness for every order.

## Attribution

- Das and Mojallal proved the classification. This proof uses their second-degree set and degree-sum approach from Section 3. Two quadratic forms replace the characteristic-polynomial sign calculations in Lemma 3.2 and the Appendix. Applying the degree count to the entire graph incorporates disconnected graphs in the same argument. [Das and Mojallal, Theorem 4.2, arXiv:1711.06906v2](https://arxiv.org/abs/1711.06906v2)
- The earlier conjecture of Allem, Cafure, Dratman, Grippo, Safe and Trevisan already listed the singleton and the star families explicitly. [Allem et al., Conjecture 1, arXiv:1710.01710](https://arxiv.org/abs/1710.01710)
- The bound $\mu_2\ge d$ is due to Li and Pan. Equation (2) gives a self-contained two-vertex version of the compression in Brouwer and Haemers, Lemma 2. [Li and Pan, *Linear and Multilinear Algebra* 48 (2000), 117–121](https://doi.org/10.1080/03081080008818663), [Brouwer and Haemers, working paper 2008-27](https://pure.uvt.nl/ws/files/959833/2008-27.pdf)
