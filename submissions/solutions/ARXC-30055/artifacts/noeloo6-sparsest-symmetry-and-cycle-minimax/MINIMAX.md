# Do paired cycle signs minimize the spectral radius?

After Proposition 3.27, Belardo, Cioabă, Koolen and Wang ask whether assigning opposite signs to pairs of equal-length odd cycles minimizes the signed adjacency spectral radius. The proposition describes the cycles without specifying their intersections. Two natural intersection patterns give different answers. All signs below are products around entire cycles, which determine switching classes in these cacti. [Survey, §3.4](https://arxiv.org/abs/1907.04349)

## A family for which every balanced assignment is suboptimal

For odd $L\ge3$, take a central cycle of length $L$. At each of its $L$ vertices attach one new cycle of the same length, sharing only that vertex. There are exactly $L+1$ simple cycles, an even number. Up to switching and simultaneous negation, **the unique spectral-radius minimizer signs the center positive and all $L$ outer cycles negative**. Thus even the best division into opposite-sign pairs is strictly suboptimal.

Write $p_j(x)=\det(xI-A(P_j))$ for the path polynomial, with $p_0=1$, $p_1=x$ and $p_{j+1}=xp_j-p_{j-1}$. For $x>2$ every eliminated path block is positive definite. The Schur complement at the attachment vertex of one length-$L$ petal subtracts

$$g_s(x)=2\frac{p_{L-2}(x)+s}{p_{L-1}(x)},\qquad s\in\{-1,1\}.$$

Indeed, after switching the path to positive edges its attachment column has endpoint entries $1,s$. The inverse path resolvent has both end diagonal entries $p_{L-2}/p_{L-1}$ and corner entry $1/p_{L-1}$ by cofactor expansion. The function $g_s$ is strictly decreasing because it is a quadratic form in $(xI-A(P_{L-1}))^{-1}$. In particular $g_+-g_-=4/p_{L-1}>0$.

Normalize the center to have positive cycle sign by negating the whole signing when necessary. Switch its edges to all positive. Let $r$ be the solution of $r-g_-(r)=2$ above $5/2$. Such a solution exists and is unique. For $L=3$, $g_-(x)=2/(x+1)$, so $x-g_-(x)<2$ at $5/2$. For $L\ge5$, the two path ends are nonadjacent. The vector $v$ with entries $1,-1$ at the ends has $v^Tv=2$, $v^TA(P_{L-1})v=0$. Cauchy–Schwarz for the positive definite matrix $H=xI-A(P_{L-1})$ gives $g_-(x)=v^TH^{-1}v\ge (v^Tv)^2/(v^THv)=2/x$. Monotonicity and the limit as $x\to\infty$ give the assertion. With all outer signs negative, the central Schur complement at $r$ is $2I-A(C_L)$, positive semidefinite with kernel containing the all-ones vector. Thus the largest eigenvalue is $r$.

For the negative end of the spectrum, negate the signing. The outer cycles become positive. The negative central cycle has largest eigenvalue $2\cos(\pi/L)$, obtained from the antiperiodic Fourier modes. We show

$$r-g_+(r)=2-4/p_{L-1}(r)>2\cos(\pi/L).$$

For $L\ge3$, concavity of sine on $[0,\pi/6]$ gives $2-2\cos(\pi/L)=4\sin^2(\pi/(2L))\ge9/L^2$. The path polynomial is increasing above 2 since its roots lie strictly below 2. At $5/2$ its value is $(2^L-2^{-L})/(3/2)$. This exceeds $4L^2/9$ at $L=3$ and grows by a factor greater than 2 at each step, while $((L+1)/L)^2<2$ for $L\ge3$. The displayed strict inequality follows. The negative spectral endpoint therefore has smaller absolute value than $r$.

Changing any outer sign from negative to positive subtracts $g_+(r)-g_-(r)>0$ from the corresponding central diagonal. The quadratic form evaluated on the constant vector becomes strictly negative. The new signed adjacency has an eigenvalue above $r$. This proves optimality and uniqueness for every stated $L$. For $L=3$ the nine-vertex optimum is exactly $(1+\sqrt{17})/2$.

## Cycles with a common hub

If $2k$ odd cycles have just one common hub and are otherwise disjoint, opposite signs within each equal-length pair **do** minimize the spectral radius. For $x$ beyond the largest spectral radius of the paths left after deleting the hub, the scalar Schur complements for the signing and its negative are $F(x)-D(x)$ and $F(x)+D(x)$, where

$$F(x)=x-\sum_{\ell}\frac{2m_\ell p_{\ell-2}(x)}{p_{\ell-1}(x)},\qquad D(x)=\sum_{\ell}\frac{2s_\ell}{p_{\ell-1}(x)}.$$

Here $m_\ell$ counts petals of length $\ell$ and $s_\ell$ is the sum of their cycle signs. Both Schur complements are strictly increasing in this interval, by the resolvent derivative. $F$ tends to negative infinity at its left endpoint (the unsigned end-diagonal resolvent at a longest path has a nonzero Perron projection), and tends to positive infinity at the right. Let $r$ be its unique zero. For paired signs $D=0$, so $r$ is the spectral radius. For any assignment at least one of the two Schur complements at $r$ is nonpositive. This gives a spectral radius at least $r$, with equality exactly when $D(r)=0$. With a single length this requires equal numbers of positive and negative cycles. If the intended intersection pattern is a disjoint union of cycles, each odd cycle already has spectral radius two under either sign.

## The sharp obstruction in the book-graph family

For Problem 3.26 the earlier catalog contribution of k-sandhu shows failure on every book $B_m$ with $m\ge29$. A book consists of an edge with $m$ common neighbors. We determine its optimum for every $m\ge1$. Switch the central edge and one incidence at every page positive. Let $t$ be the sum of the $m$ remaining signs. The two central coordinates see the Gram matrix with diagonals $m$ and off-diagonals $t$. Eliminating the pages gives the Schur numerator

$$(x^2-m)^2-(x+t)^2=(x^2-x-m-t)(x^2+x-m+t).$$

For $m\ge2$ multiply by $x^{m-2}$ to obtain the characteristic polynomial. For $m=1$ cancel the common factor $x$ in the numerator. The spectral radius is $(1+\sqrt{1+4(m+|t|)})/2$. Its minimum occurs exactly when $|t|=m\bmod2$. The unsigned radius is $(1+\sqrt{1+8m})/2$.

For the strict target $\rho_\sigma<2\sqrt{\rho_G-1}$ the book family fails **precisely when $m=1,15$ or $m\ge17$**. Equality occurs at $m=1$. The exact interval comparisons in `check.py` handle $2\le m\le17$. For $m\ge18$ put $y=\sqrt{\rho_G-1}$. Then $2m=y^2(y^2+1)$, hence $y>7/3$. Even the optimum for $|t|=0$ exceeds $2y$ since $m-(4y^2-2y)=y(y^3-7y+4)/2>0$. The cubic is positive at $7/3$ and increasing thereafter. This recovers the submitted book obstruction and sharpens its range. For a tree, all signs switch to positive. Its spectral radius $u\ge1$ satisfies $u^2-4(u-1)=(u-2)^2\ge0$, recovering the earlier strict-target obstruction for nontrivial trees. [Earlier accepted submission](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXC-30055/k-sandhu-signed-spectral-radius-refutation.json)
