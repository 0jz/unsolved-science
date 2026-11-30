# The minimum Euler Sombor index of a tree with fixed independence number

Let $T$ be a tree on $n$ vertices with independence number $\alpha$. Write $d_v$ for the degree of $v$, and put $k=n-\alpha$. Its Euler Sombor index is

$$
 EU(T)=\sum_{uv\in E(T)} H(d_u,d_v),\qquad H(x,y)=\sqrt{x^2+xy+y^2}.
$$

Sekar et al. determine the maximum at fixed independence number and ask for the minimum in Problem 5.2. We give a formula for the minimum and characterize every tree attaining it. [Sekar et al., Section 5, Problem 5.2](https://doi.org/10.61091/ars167-04)

The matching number of a tree is $n-\alpha$, so results with that parameter are relevant. A 2025 preprint abstract by Das, Mondal and Pal announces extremal results for fixed matching number. The extent of overlap with the characterization below is unverified. Rather and Ali treat the maximum for fixed matching number in Section 6. [Das, Mondal and Pal, preprint](https://doi.org/10.2139/ssrn.5153080) · [Journal version](https://doi.org/10.46793/match.95-3.14525) · [Rather and Ali](https://doi.org/10.46793/match.97-3.24626)

## The minimum

For $n\ge2$ the feasible values are $1\le k\le\lfloor n/2\rfloor$. Define

$$
 f(x)=H(x,1),\qquad \delta(x)=H(x,2)-f(x),\qquad
 G(x)=(x-1)f(x)+H(x,2).
$$

**Theorem.** Suppose $k\ge2$ and $n\ge2k+1$. Let $q=\lfloor(n-1)/k\rfloor$, $t=n-1-kq$, and $E=\min\{k-2,tq\}$. The minimum equals

$$
 \boxed{(k-t)G(q)+tG(q+1)+E\,\delta(q+1)+(k-2-E)\delta(q).}
$$

The following construction gives all minimizers.

1. Take a tree $S$ on $k$ vertices. Assign $t$ vertices the value $q+1$ and the others the value $q$. Denote the assigned values by $a_i$.
2. Put $s_i=\deg_S(i)-1$. Require $s_i\le a_i-1$ at every vertex and $\sum_{i:a_i=q+1}s_i=E$.
3. Subdivide every edge of $S$ once. Attach $a_i-\deg_S(i)$ leaves to original vertex $i$.

For $n=2k$ and $k\ge2$, the unique minimizer is the path $P_n$, with index $2\sqrt7+(n-3)\sqrt{12}$. For $k=1$ the only tree is the star, with index $(n-1)H(n-1,1)$. The one-vertex tree has $k=0$ and index zero.

If only $\alpha\ge1$ is prescribed, a nontrivial tree has $\alpha+1\le n\le2\alpha$. Take the least of the displayed values over these orders and all equality families at the minimizing orders. For $\alpha=1$, also include the singleton with index zero.

## 1. A minimum cover and its matching

A minimum vertex cover has size $k$ because its complement is a maximum independent set. For $n\ge3$ choose a minimum cover $C$ containing no leaves. If a minimum cover contains a leaf, it omits its neighbor. Replace the leaf by that neighbor. The neighbor has degree at least two, so repeated replacements give the required cover.

By Kőnig's theorem, the tree has a matching $M$ of size $k$. For completeness, this equality follows by induction on forests. In a component containing an edge, choose a leaf and its neighbor. A largest matching can use their edge by switching the neighbor's partner. If both vertices were unmatched, their edge would enlarge the matching. A smallest cover can use the neighbor and omit the leaf. Removing both vertices therefore reduces each optimum by one. Edgeless forests have both optima zero.

Every edge of $M$ uses exactly one vertex of $C$, since the $k$ disjoint edges must all meet $C$. In particular $n\ge2k$. In the following transformations we preserve a cover and a matching of size $k$. This preserves $\alpha$.

## 2. Vertices outside the cover

For $x,y>0$ we have

$$
 H_y(x,y)=\frac{x+2y}{2H(x,y)},\qquad
 \frac12<H_y(x,y)<1,\qquad H_{xy}(x,y)=-\frac{3xy}{4H(x,y)^3}<0.
$$

The derivative bounds follow by squaring $H(x,y)<x+2y<2H(x,y)$. By symmetry they also hold for $H_x$.

Suppose a minimizing tree has a vertex $v\notin C$ of degree $d\ge3$. Choose any leaf $w$. At most one edge at $v$ points toward $w$, and at most one belongs to $M$. Choose another edge $vy$ and replace it by $wy$. This reconnects the two components of $T-vy$. Since $y\in C$, the cover survives, and $M$ survives as well. Each of the $d-1$ retained edges at $v$ saves more than $1/2$. The replaced edge also saves weight because $d>2$. The original edge at $w$ costs less than one extra. These edges are distinct since $v,w\notin C$. Thus $EU$ falls strictly, a contradiction.

Every vertex outside $C$ therefore has degree one or two. For $k\ge2$, delete the leaves and suppress each remaining vertex outside $C$, joining its two neighbors. The resulting tree $S$ has vertex set $C$. Each link of $S$ represents either a direct edge or a path through one degree-two vertex. Write $e$ for the number of direct links and $a_i=d_T(i)$ for $i\in C$. Counting edges at their cover endpoints gives

$$
 \sum_{i\in C}a_i=n-1+e,\qquad a_i\ge2.
$$

## 3. Removing every direct link when $n>2k$

Suppose $e>0$. Take a vertex $v\in C$ of largest degree $a$. The degree sum exceeds $2k$, so $a\ge3$.

First choose a size-$k$ matching with an unmatched leaf. Every unmatched vertex lies outside $C$. Such a vertex exists since $n>2k$. If it has degree two, start there and follow an edge to a cover vertex. Follow that vertex's matching edge to a vertex outside $C$. At each degree-two outside vertex continue along its other edge. The alternating path cannot revisit a vertex in a tree. Every cover vertex has a matching partner, so the path ends at an outside leaf. Switching the matching along this even path leaves its final leaf unmatched and preserves the matching size.

Let $w$ be the unmatched leaf and let $x$ be its neighbor, of degree $b\le a$. If $x\ne v$, choose an edge $vz$ outside the branch from $v$ toward $x$, with $vz\notin M$. At most two edges are excluded. Replace $vz,xw$ by $xz,vw$. The branch at $z$ now attaches to $x$, and the leaf $w$ attaches to $v$. This gives a tree with the same degrees, cover, matching and number of direct links. In particular, $z$ may itself be a leaf. The increase in weight is at most $(a-b)/2$, since it equals

$$
 H(b,d_z)+H(a,1)-H(a,d_z)-H(b,1)
 =\int_b^a\bigl(H_x(h,1)-H_x(h,d_z)\bigr)\,dh .
$$

For $x=v$ the same bound holds with zero cost.

Now detach $w$ from $v$. This saves more than $f(a)+(a-1)/2$, by the strict derivative bound on the remaining $a-1$ edges. Use $w$ to subdivide any direct link. No direct link belongs to $M$, and $w$ is unmatched. Thus both the cover and the matching survive. The endpoint degrees $p,h$ of the link after detachment lie between $2$ and $a$. For $p\ge2$ we have $H(p,2)<p+3/2$ by squaring. Also $H(p,h)\ge5(p+h)/6$, since
$$
 36H(p,h)^2-25(p+h)^2=7(p-h)^2+4(p^2+h^2)\ge0.
$$
Thus subdivision costs
$$
 H(p,2)+H(h,2)-H(p,h)<3+\frac{p+h}{6}\le3+\frac a3\le a+1.
$$
The last inequality uses $a\ge3$. After the preliminary exchange, detachment saves more than $f(a)+(b-1)/2\ge f(a)+1/2>a+1$. Here $b\ge2$, and $f(a)^2=(a+1/2)^2+3/4$. The net decrease proves $e=0$.

## 4. Which degrees and which trees attain equality?

With every link subdivided, put $s_i=\deg_S(i)-1$. The possible data are exactly the integers satisfying

$$
 a_i\ge2,\quad \sum_i a_i=n-1,\quad
 0\le s_i\le a_i-1,\quad \sum_i s_i=k-2.
$$

Indeed the positive integers $s_i+1$ sum to $2k-2$ and form a tree degree sequence. For example, take a Prüfer sequence with each label $i$ occurring $s_i$ times. For $k=2$ use the single edge. Subdivision and the specified leaf attachments produce $n$ vertices, since there are $\sum_i a_i=n-1$ edges. The original vertices form a cover. For every nonempty subset $Y$ of these vertices, the forest on $Y\cup N(Y)$ has at least $2|Y|$ edges and at most $|Y|+|N(Y)|-1$. Hence $|N(Y)|\ge|Y|+1$, and Hall's theorem supplies a matching saturating the cover. This proves feasibility in the original class.

Counting the $s_i+1$ edges from $i$ to subdivision vertices and its remaining leaf edges gives the exact objective

$$
 EU(T)=\sum_i\bigl(G(a_i)+s_i\delta(a_i)\bigr).
$$

For $x\ge1$ we have $f''(x)=3/(4f(x)^3)$ and $H_{xx}(x,2)=3/H(x,2)^3$. Therefore

$$
 G''(x)=2f'(x)+(x-1)f''(x)+H_{xx}(x,2)>1.
$$

Integrating $H_y$ from one to two gives $1/2<\delta(x)<1$. The mixed derivative gives $\delta'(x)<0$ and

$$
 |\delta'(x)|\le\int_1^2\frac{3h}{4x^2}\,dh=\frac{9}{8x^2}.
$$

Suppose two assigned degrees satisfy $a\ge b+2$. Transfer one unit of degree from $a$ to $b$. The decrease in $\sum G$ exceeds one, by integrating $G'(a-1+h)-G'(b+h)>1$ for $0\le h\le1$. Keep the two values $s_a,s_b$ at their respective vertices unless $s_a=a-1$. In that case transfer one unit of $s_a$ to $s_b$ as well. This respects both new capacities, so the new data are feasible.

Write $\varepsilon=1$ if an $s$-unit moved and $0$ otherwise. The change in the remaining cost is

$$
 s_a[\delta(a-1)-\delta(a)]+s_b[\delta(b+1)-\delta(b)]
       +\varepsilon[\delta(b+1)-\delta(a-1)].
$$

The middle term is nonpositive. The first is at most $9/[8(a-1)]$ by the derivative bound and $s_a\le a-1$. The last is less than $1/2$. Since $a\ge4$, the total increase is less than $7/8$. Thus every minimizer has balanced degrees, namely $t$ copies of $q+1$ and $k-t$ copies of $q$.

At those degrees $\sum_iG(a_i)$ is fixed. Each of the $t$ larger vertices can carry $q$ units of $s_i$. Since $\delta(q+1)<\delta(q)$, the minimum assigns exactly $E$ units to larger vertices. The remaining capacity suffices because $\sum_i(a_i-1)=n-1-k\ge k-2$. The realization argument above constructs a tree for every such allocation. Substitution gives the stated minimum and both directions of the equality characterization.

## 5. Boundary cases

For $n=2k$ and $k\ge2$, the path has a perfect matching. The inequality $H(x,y)\ge\sqrt3(x+y)/2$ follows from $(x-y)^2\ge0$, so $EU(T)\ge(\sqrt3/2)\sum_v d_v^2$. A path has squared degree sum $4n-6$. Every other tree satisfies

$$
 \sum_v d_v^2-(4n-6)=\sum_v(d_v-1)(d_v-2)\ge2
$$

because some degree is at least three. The path exceeds its own lower bound by $2\sqrt7-3\sqrt3<\sqrt3$. Every other tree therefore has strictly larger index. The star and one-vertex assertions follow directly from covers of size one and zero. These examples and the construction also prove the claimed range of feasible parameters.

For $k=2$ and $n\ge5$ the unique minimizer has two balanced cover vertices joined through one degree-two vertex. For $n=4$ it is $P_4$. For $k=3$ and $n\ge7$, $S$ is a three-vertex path and its middle vertex receives a largest assigned degree. For $n=6$ it is $P_6$. More generally, if $n-1\ge k^2$, each larger vertex has capacity at least $k-2$. All nonleaves of $S$ must then receive a largest assigned degree.

## Reproducing the checks

Run the following command in this artifact directory with Bash or Zsh and [uv](https://docs.astral.sh/uv/).

```sh
uv run --no-project --python 3.12 --with networkx==3.6.1 python verify.py {1..19}
```

The program visits all 522,959 nonisomorphic trees of orders 1 through 19. It computes each tree's independence number by dynamic programming. It compares sums of square roots using integer bounds and checks the formula and the complete set of minimizing tree shapes in all 91 parameter classes. For example, when $n=12$ and $\alpha=7$, the unique minimizer consists of three paths of lengths $3,3,5$ meeting at one vertex.

[EdgeCost.lean](EdgeCost.lean) verifies the unit degree increment, the cost of subdividing a link, and the cost of swapping a branch with a free leaf. The structural argument and the characterization for arbitrary order are given in the mathematical proof above.
