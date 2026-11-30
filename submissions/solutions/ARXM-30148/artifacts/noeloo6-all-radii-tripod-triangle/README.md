# An explicit maximal-distance minimizer at every covering radius

Question 1.3 in Teplitskaya's collection asks for the set of maximal-distance minimizers for an explicit compact target. Fix $a>0$ and $a/\sqrt3<b<a$. Take the three segments joining $F=(0,a/\sqrt3)$ to $A=(-a,0)$, $B=(a,0)$ and $C=(0,b)$. For this **fixed connected target**, the shortest connected covering network changes from a tripod to a two-segment path, then to a single segment, and finally to a point. We give every optimizer for every radius. We also determine exactly when the trimmed tripod optimizes the boundary or the interior of an equilateral triangle, the three-sided polygon mentioned in the question. [Teplitskaya, §1.1, Question 1.3](https://arxiv.org/pdf/2511.18217)

A competitor is a nonempty compact connected planar set $S$. Its cost is $\mathcal H^1(S)$ and it must have $M\subseteq\{z:d(z,S)\le r\}$. The statements below include $r=0$ by continuity of the constructions and the same direct lower bounds.

## All minimizers for the fixed tripod

Write $f=a/\sqrt3$. For $0\le r<a$, put $t=\max(0,\min(f,b-r))$ and $J=(0,t)$. For each terminal $P\in\{A,B,C\}$ draw the shortest segment joining $J$ to its closed radius-$r$ disk. This segment ends at the metric projection of $J$ onto the disk and is a point whenever $J$ is already inside. The union is the **unique** minimizer. Its length is
$$2(\sqrt{a^2+t^2}-r)+(b-t-r)_+.$$

| Radius | Shape | Junction height $t$ |
| --- | --- | --- |
| $0\le r<b-f$ | Three arms meeting at $120^\circ$, each leaf shortened by $r$ | $f$ |
| $b-f\le r<b$ | Two segments meeting on the lower boundary of the top disk | $b-r$ |
| $b\le r<a$ | Horizontal segment from $(-a+r,0)$ to $(a-r,0)$ | $0$ |
| $r\ge a$ | All singleton sets whose point lies in the intersection of the three disks | At $r=a$ only the origin qualifies |

**Why three terminal disks give a lower bound.** Choose points in $S$ in those disks. A finite-length continuum contains an injective rectifiable arc between any two of its points. Join the first two points by such an arc and connect the third to its first meeting with that arc. This gives a junction $z$ and three subarcs with disjoint interiors, allowing zero-length arms if points coincide. Their total length is at least
$$G(z)=\sum_{P=A,B,C}(\|z-P\|-r)_+.$$
Conversely the straight segments from any $z$ to the three disks give a connected set of length at most $G(z)$. Thus the minimum for the three terminals equals $\min G$. When equality holds in the arc bound, the positive-length subarcs are straight and their ends are nearest points of the disks. Any point outside their compact union would require additional positive length to reach it. These observations give uniqueness of the network whenever the minimizing junction is unique. [Alberti and Ottolini, Proposition 3.4](https://cvgmt.sns.it/media/doc/paper/3362/alberti-ottolini-Golab-v4.4.pdf) · [Generalized Fermat–Torricelli problems for three disks](https://arxiv.org/abs/1210.3142)

**Where the junction lies.** The convex function $G$ is reflection symmetric, so projecting onto the symmetry axis by averaging cannot increase it. Clipping the axial height to $[0,b]$ also cannot increase any terminal distance. On this interval the objective for $r<a$ is
$$2\sqrt{a^2+y^2}-2r+(b-r-y)_+.$$
The derivative of the first term is $2y/\sqrt{a^2+y^2}$, strictly increasing for $y\ge0$ and equal to one at $f$. This proves the formula for $t$, including both transition radii.

For uniqueness when $t>0$, the two basal terms have supporting gradients $(J-A)/\|J-A\|$ and $(J-B)/\|J-B\|$. The axial component of their sum is $2t/\sqrt{a^2+t^2}$ and the horizontal components cancel. The top term admits the opposite supporting gradient. Its magnitude is one when the top disk is missed and can be any value in $[0,1]$ in the downward direction at its bottom boundary. These supports sum to zero. Any other minimizer must attain equality in both basal supports. By equality in the Euclidean projection inequality it lies on both lines $AJ$ and $BJ$, whose intersection is $J$. For $t=0$ the independent lower bound from the two basal disks is $2(a-r)$, and equality forces precisely their shortest joining segment. For $r\ge a$, the origin belongs to all three disks. A length-zero continuum is a singleton, and a disk covering the three terminals covers their convex hull.

**Why the network covers the whole target.** In the three-arm regime the omitted leaf portions have length $r$. In the two-arm regime $F$ is within $r$ of $J$, because $f-t=r-(b-f)$. The whole segment $FC$ is within $r$ of $J$. Each basal arm of the target has one endpoint within $r$ of $J$ and the other endpoint within $r$ of the corresponding new leaf. A segment plus a closed disk is convex, so it covers that entire target arm. In the horizontal regime the same argument applies using $0\le f<b\le r$. Thus the lower bound from three terminals is attained for the entire continuum.

## Sharp tripod range for an equilateral triangle

Let $M$ now be the closed equilateral triangle of circumradius $R$, or just its boundary. Let $O$ be its center. For
$$\frac{\sqrt3}{4}R\le r<R,$$
the unique minimizing network is the union of the three radial segments of length $R-r$ from $O$ towards the vertices. Its length is $3(R-r)$. For $r\ge R$, all minimizers are singletons in the intersection of the three vertex disks. For $0\le r<\sqrt3 R/4$, the radial tripod fails to cover an edge midpoint and the vertex lower bound is strict. This last assertion identifies the sharp endpoint of the tripod regime. The minimizing shape below that endpoint is a separate question.

**Vertex lower bound and rigidity.** The three inward unit gradients at $O$ for the distances to the three vertices sum to zero. For $r<R$ all three disk-distance terms are active there. The supporting-plane argument above proves the minimum $3(R-r)$ and uniqueness of the junction, since two radial lines already intersect only at $O$. Equality among connected covering networks therefore forces precisely the stated tripod.

**Edge midpoint and coverage.** Normalize $R=1$ and put one vertex at $(1,0)$, with the adjacent vertex at $(-1/2,\sqrt3/2)$. Their midpoint $D=(1/4,\sqrt3/4)$ has perpendicular projection $(1/4,0)$ on the first radial arm when $r\le3/4$. Its distance to that arm is then exactly $\sqrt3/4$. When $3/4<r<1$ its distance to the arm is at most $\|D\|=1/2<r$ because $O$ belongs to the arm. For every $r\ge\sqrt3/4$ with $r<1$, the tube of the first arm thus contains $O$, its own vertex and $D$. By convexity it covers their triangular sector. The six congruent sectors cover even the filled triangle. Conversely, for $r<\sqrt3/4$ the two neighboring rays are both at distance $\sqrt3/4$ from $D$. The third ray is opposite to $OD$ and stays at distance at least $1/2$. The unique vertex optimizer cannot cover $D$, so by existence of a minimizing continuum the optimum for either triangular target strictly exceeds the vertex bound. At $r=0$ the filled triangle has infinite cost.

The Lean file verifies the support inequality for a unit vector, cancellation of three balanced supports, and the squared midpoint-distance certificate. The reduction to a junction, the equality cases and coverage are proved above. [Lean certificate](Calibration.lean)
