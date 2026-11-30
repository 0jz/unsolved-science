# The division-point locus of two ellipses

Fix a common point $A$ of two distinct, nondegenerate real ellipses. A line through $A$ meets them a second time at $M_1$ and $M_2$. For fixed $k>0$, which points $X$ divide $M_1M_2$ internally with $|M_1X|=k|XM_2|$? This answers Florentin Smarandache's Open Problem 9.1, including the case where one ellipse is a circle. We require genuine second points and a segment of positive length. [Problem statement, pp. 10–11](https://arxiv.org/pdf/1003.2153v4#page=11)

## Membership test

Use $A$ as origin. Write ellipse $i$ as $q_i(x)+\ell_i(x)=0$, where $q_i$ is a positive definite homogeneous quadratic form and $\ell_i$ a nonzero linear form. Such equations follow by translating the usual ellipse equations to $A$ and choosing their signs. Write

$$
C(u)=\ell_1(u)q_2(u)+k\ell_2(u)q_1(u),\qquad
F(x)=(1+k)q_1(x)q_2(x)+C(x).
$$

Call a nonzero direction $u$ admissible when

$$
\ell_1(u)\ne 0,\qquad \ell_2(u)\ne 0,\qquad
\ell_1(u)q_2(u)\ne\ell_2(u)q_1(u).
$$

- **Away from $A$**, $x$ belongs exactly when $F(x)=0$ and $x$ is an admissible direction.
- **At $A$**, membership holds exactly when $C(u)=0$ for some admissible real direction. This is a binary cubic test. Check its real roots at $(1,t)$ and the vertical direction $(0,1)$. If $C$ vanishes identically, test whether any direction is admissible. The tests above then exclude only the zeros of three binary forms unless one of them is identically zero.

When the ellipses meet transversely at $A$, the construction always attains $A$. The odd continuous function $C$ on the unit circle has a zero. At such a zero, vanishing of either linear form would force both to vanish, which their independence precludes. The two nonzero second parameters then have opposite signs because their positively weighted sum vanishes.

## Proof and parametrization

On the line $x=t u$, the equation of ellipse $i$ becomes $t(t q_i(u)+\ell_i(u))=0$. Its second parameter is therefore $t_i=-\ell_i(u)/q_i(u)$. The three admissibility conditions say exactly that $t_1,t_2$ are nonzero and distinct. Internal division gives

$$
x=\frac{t_1+k t_2}{1+k}u
=-\frac{C(u)}{(1+k)q_1(u)q_2(u)}u .
$$

Conversely this point on each admissible secant has the required distance ratio, regardless of the signs of the two roots. For a proposed $x\ne0$ the only candidate line is the one of direction $x$. Taking $u=x$ makes its target parameter $1$, giving exactly $F(x)=0$ after multiplication by the positive denominator. For $x=0$, taking target parameter $0$ instead gives the cubic test. This treats the possible base point and the points removed by tangency or coincident endpoints.

## Degree of the curve

If the quadratic forms are proportional, normalize the ellipse equations so that $q_1=q_2=q$. The nonzero locus lies on
$$
q(x)+\frac{\ell_1(x)+k\ell_2(x)}{1+k}=0,
$$
with the same membership tests. Completing the square gives an ellipse if the displayed linear part is nonzero. If it vanishes, all admissible directions give the origin.

If the forms are nonproportional, the carrier $F=0$ is an irreducible real quartic. Indeed, $q_1$ and $q_2$ are nonproportional positive definite binary quadratics, hence irreducible and relatively prime in $\mathbb R[x,y]$. Modulo $q_1$, the cubic $C$ reduces to $\ell_1q_2$. Modulo $q_2$ it reduces to $k\ell_2q_1$. Thus $\gcd(q_1q_2,C)=1$. Homogenizing $F$ gives $(1+k)q_1q_2+zC$. Its degree in $z$ is one, so in any factorization one factor must be independent of $z$ and divide both coefficients. That factor is constant. Any factorization of $F$ would homogenize to one of this polynomial. The radial formula above parametrizes the quartic rationally, with inverse direction $[x:y]$ away from the origin. Only finitely many directions fail admissibility here, because none of the three defining forms vanishes identically.

## Example with a circle

Take $q_1=x^2+y^2$, $\ell_1=-2x$, $q_2=2x^2+y^2$, $\ell_2=-3y$ and $k=1$. Direction $(2,1)$ has second parameters $4/5$ and $1/3$, yielding the midpoint $(17/15,17/30)$. Direction $(1,-1)$ has parameters $1$ and $-1$, yielding the common base point. The quartic also contains $(1,0)$, where the second conic is tangent to the candidate line at the origin, and $(1,1)$, where the other intersections coincide. Both points fail the membership test.

## Verification and scope

The Lean file proves the line-root factorization and both membership equivalences over the reals. It checks the geometry along a line from its actual conic equations, including the three exclusions. The degree argument and the transverse-base-point corollary are mathematical proofs in this note. Problem 9.2 on spheres has a separate submission by aghilliotti. [Lean source](EllipseLocus.lean) · [Problem 9.2 submission](https://github.com/Okidoki9903/unsolved-science/pull/391)
