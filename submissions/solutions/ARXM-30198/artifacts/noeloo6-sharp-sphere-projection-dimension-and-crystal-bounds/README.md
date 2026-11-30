# Exactly two extra coordinates for an open projection onto a sphere

For every $n\ge2$ there is an embedding of the closed ball $D^{n+k}$ in $S^n\times\mathbb R^k$ whose projection to $S^n$ is open **if and only if $k\ge2$**. For $S^1$ no such embedding exists in any finite fiber dimension. We obtain the upper bound by moving a single fixed-size cap using just two parameters, regardless of the dimension of the sphere. The construction also gives an explicit quadratic modulus of openness.

Problem 14 asks for $(n,k)=(2,2)$. The earlier catalogue solution by unbowedgod established this case using a variable-radius cap family and a complete Lean formalization. The lower bound, higher-dimensional construction and openness estimate here extend that answer. Separate work on Problem 5 below gives sharp bounds for two classes of crystallographic groups. [Petrunin, Problems 5 and 14](https://arxiv.org/abs/2510.11908) · [Earlier four-ball solution](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30198/unbowedgod-open-projection-problem14-lean4.json) · [Maximal finite subgroups](CRYSTALS.md)

## A cap with two parameters

Regard $S^n$ as the unit sphere in $\mathbb R^{n+1}$. Let $N$ be its third coordinate vector and let
$$h(z)=(z_1,z_2,\sqrt{1-|z|^2},0,\ldots,0),\qquad z\in D^2.$$
The parameter ranges over the closed upper hemisphere of a fixed two-sphere. Put
$$ W=\{(p,z)\in S^n\times D^2:p\mathbin{\cdot}h(z)\ge-1/2\}.$$
Each cap fiber in the $p$ coordinate is a closed $n$-ball. The entire family is a product: for $h=h(z)$ the orthogonal map
$$R_h(x)=2\frac{\langle x,N+h\rangle}{\langle N+h,N+h\rangle}(N+h)-x$$
depends continuously on $z$, carries $N$ to $h$, and is its own inverse. The denominator is at least two. Thus $(p,z)\mapsto(R_{h(z)}p,z)$ identifies the cap at $N$ times $D^2$ with $W$. Stereographic projection from $-N$ takes the cap at $N$ to a closed Euclidean ball. A product of two closed balls is a closed ball, for example by radial rescaling between the Euclidean unit ball and the ball for the maximum of the two Euclidean norms. Inclusion of $W$ gives the embedding.

Fix $(p,z)\in W$. At $h=h(z)$ choose a horizontal unit vector $u\in\mathrm{span}(e_1,e_2)$ perpendicular to $h$. For $0<\rho<1$ put $c=1-\rho^2/2$ and $s=\sqrt{1-c^2}$. The two points $h_\pm=ch\pm su$ are still in the closed upper hemisphere and have chord distance $\rho$ from $h$. Their horizontal projections $z_\pm$ satisfy $|z_\pm-z|\le\rho$. At least one choice has
$$p\cdot h_\pm\ge c(p\cdot h)\ge -c/2=-1/2+\rho^2/4.$$
For that choice every $p'\in S^n$ with $|p'-p|<\rho^2/4$ remains in the cap at $z_\pm$. Consequently every relative neighborhood of $(p,z)$ in $W$ projects to a neighborhood of $p$, including at either boundary of the product. Surjectivity also follows directly: choose a horizontal equatorial vector perpendicular to the horizontal part of $p$. All arguments use the ordinary subspace topology on the closed balls.

The square-root dependence of the required parameter displacement is attained in this construction when $n\ge3$. At $z=0$, take $p=-N/2+\sqrt3\,e_4/2$. For $0<\delta<1/4$ perturb it to $p_\delta=-(1/2+\delta)N+\sqrt{1-(1/2+\delta)^2}\,e_4$. Its distance from $p$ is $O(\delta)$ by bounded differentiation. Feasibility at $z'$ requires $\sqrt{1-|z'|^2}\le 1/(1+2\delta)$, hence $|z'|^2\ge 1-(1+2\delta)^{-2}\ge\delta$. Thus a bound linear in the base displacement cannot hold uniformly for this cap family. For $k>2$ take the product with an extra closed $(k-2)$-ball; the product projection is open.

## Why one real fiber coordinate cannot suffice

Let $W\subset M\times\mathbb R$ be compact and suppose the restricted projection $\pi:W\to M$ is an open surjection onto a Hausdorff space. Every vertical fiber is nonempty and compact. Its minimum $m(p)$ depends continuously on $p$. Indeed $\{m<a\}$ is the image of the relatively open subset where height is below $a$, and $\{m\le a\}$ is the image of the compact subset where height is at most $a$. Therefore $s(p)=(p,m(p))$ is a continuous section. If $W$ is a ball, composing a contraction with $s$ and $\pi$ contracts $M$. A connected closed manifold of positive dimension is noncontractible by its nonzero top homology with mod-two coefficients. This rules out $k=1$ for every such manifold. For $k=0$ the projection would identify the closed manifold with the ball. A nonempty compact open image in a connected closed manifold is automatically the whole target.

More generally, any open map from a compact simply connected ball to a connected closed manifold lifts to its connected universal cover. The lift is open: near each preimage point, restrict to a chart sheet on which the covering map is a homeomorphism, and use openness of the original map on that restriction. Its image is therefore compact, open and closed, so equals the whole universal cover. A compact covering of a manifold has finitely many sheets since its fiber is closed and discrete. Thus **finite fundamental group is necessary** for any number of extra coordinates. This rules out $S^1$ and all positive-dimensional tori.

## Verification

The Lean file checks the quantitative cap bound, the algebra of the Householder map, the example obstructing a linear modulus, the two minimum-height image identities, and the counting arithmetic for the crystallographic argument. The topology and the general fixed-torus argument are proved in the written text. The independent Python verifier checks sample affine cyclic actions and their fixed sets using exact arithmetic. [Lean certificate](GalleryBounds.lean) · [Exact verifier](check.py)
