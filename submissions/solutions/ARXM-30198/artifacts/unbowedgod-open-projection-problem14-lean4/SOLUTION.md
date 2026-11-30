# Problem 14 · Open projection

**Theorem.** There is a topological embedding of the closed unit ball
$D^4$ in $S^2\times\mathbb R^2$ whose composite with projection onto
$S^2$ is open. This answers Problem 14, “Open projection,” on page 9 of
[A gallery of open problems in geometry that keep me puzzled and amused](https://arxiv.org/abs/2510.11908v2).

## Construction

Use $\mathbb R^3=\mathbb R^2\times\mathbb R$ for the sphere, with
north pole $N=(0,0,1)$ and south pole $S=(0,0,-1)$. Write
$d(p,q)=\arccos(p\cdot q)$ for spherical distance. For $z\in D^2$,
let $t=\|z\|$. For $0<t\le 1$, set $v=z/t$ and define

$$
h(z)=(\sin(\pi t)v,\cos(\pi t)),\qquad h(0)=N.
$$

In particular $h(z)=S$ on the unit circle. Define the dimensionless
radius $r(t)$ and the region $W$ by

$$
r(t)=(1-t)(t+1/4),\qquad
W=\{(p,z)\in S^2\times D^2: d(p,h(z))\le \pi r(\|z\|)\}.
$$

For $0\le t\le1$ we have $0\le r(t)\le25/64<1$, since
$r(t)=25/64-(t-3/8)^2$. The radius is positive for $t<1$.

## The region is a closed four-ball

For $z\ne0$ let $R_z$ be the rotation in the plane spanned by
$N,(v,0)$ sending $N$ to $\cos(\pi t)N+\sin(\pi t)(v,0)$ and
fixing the orthogonal line. Put $R_0=\mathrm{id}$. This family is
continuous in $z$, including at the origin, because
$\|R_z-\mathrm{id}\|_{\mathrm{op}}=2|\sin(\pi t/2)|$.
For $a\in\mathbb R^2$ let

$$
E(a)=
\begin{cases}
(\sin(\pi\|a\|)\,a/\|a\|,\ \cos(\pi\|a\|)), & a\ne0,\\
N, & a=0 .
\end{cases}
$$

This is continuous, and for each $0\le b<1$ it is a bijection from
$\{\|a\|\le b\}$ onto the spherical cap of radius $\pi b$ about $N$.
The colatitude determines $\|a\|$, and for $0<\|a\|<1$ the horizontal
unit direction determines $a/\|a\|$.

Write $D^4=\{(w,z):\|w\|^2+\|z\|^2\le1\}$. An explicit map onto
$W$ is

$$
F(w,z)=(R_z E(\lambda(t)w),z),\qquad
\lambda(t)=(t+1/4)\sqrt{(1-t)/(1+t)} .
$$

For $t<1$, the positive number $\lambda(t)$ satisfies
$\lambda(t)\sqrt{1-t^2}=r(t)$, so $F$ gives a bijection on the
fiber over $z$. For $t=1$, both fibers are singletons, with $w=0$
and $p=S$, respectively. The formula is continuous everywhere. Since
the domain is compact and the target is Hausdorff, the continuous
injection $F$ is a topological embedding. The projection is surjective
because $F(0,z)=(h(z),z)$ and $h(D^2)=S^2$.

## The projection is open

For each $(p,z)\in W$ and each neighborhood $V$ of $z$ in
$\mathbb R^2$, we will find $z'\in V$ with $\|z'\|<1$ and
$d(p,h(z'))<\pi r(\|z'\|)$. For this fixed $z'$, the strict
inequality holds for all $p'$ in some open neighborhood of $p$.
A relatively open neighborhood of $(p,z)$ in $W$ contains
$W\cap(U\times V)$ for some open neighborhoods $U,V$. Its projection
therefore contains a neighborhood of $p$.

Write $p=(\sin(\pi s)u,\cos(\pi s))$ with $s\in[0,1]$ and
$u\in S^1$, with arbitrary $u$ at a pole. Suppose first that
$0<t<1$, $0<s<1$ and $u\ne v$. Change $v$ by an arbitrarily
small amount toward $u$ along a shortest circle arc, keeping
$t$ fixed. This strictly increases

$$
p\cdot h(tv)=\cos(\pi s)\cos(\pi t)+
             \sin(\pi s)\sin(\pi t)\,(u\cdot v).
$$

Indeed, both sine factors are positive and the cosine of the
shorter azimuthal angle increases. At $v=-u$, either semicircle
can be used. Strict decrease of $\arccos$ makes the cap
inequality strict.

In the other cases choose a radial direction as follows. At $t=0$
use direction $u$. At $t>0$ keep direction $v$, which already
equals $u$ if $p$ is away from the poles and $t<1$. At $t=1$,
membership in $W$ forces $p=S$. For either pole the choice of
azimuth is immaterial. Along the chosen ray the cosine difference
formula gives distance $\pi|s-\tau|$ from $p$ to the center at
radius $\tau\in[0,1]$. In particular the original cap inequality is
$L(t)\le s\le U(t)$, where

$$
L(t)=t-r(t)=t^2+t/4-1/4,\qquad
U(t)=t+r(t)=1/4+7t/4-t^2.
$$

To make it strict we need $L(\tau)<s<U(\tau)$. The relevant
factorizations are

$$
\begin{aligned}
L(b)-L(a)&=(b-a)(b+a+1/4),\\
U(b)-U(a)&=(b-a)(7/4-b-a),\\
U(t)-1&=(1-t)(t-3/4).
\end{aligned}
$$

- If $t<1$ and both inequalities are strict, take $z'=z$.
- If $t<1$ and $s=L(t)$, then $t>0$ because $s\ge0$ and
  $L(0)=-1/4$. Take $\tau<t$ sufficiently close to $t$. Strict
  increase of $L$ on $[0,1]$ gives $L(\tau)<s$. Continuity and
  $U(t)>L(t)$ give $s<U(\tau)$.
- If $t<1$ and $s=U(t)$, then $t\le3/4$ since $s\le1$.
  Take $\tau>t$ sufficiently close to $t$, with $\tau<7/8$.
  The factorization gives $U(\tau)>s$, and continuity preserves
  $L(\tau)<s$.
- If $t=1$, then $s=1$. For every $3/4<\tau<1$ we have $U(\tau)>1$
  and $L(\tau)<L(1)=1$.

In the last three cases, points of radius $\tau$ on the chosen ray
converge to $z$ as $\tau\to t$. This proves the local property
throughout $W$. Therefore the projection $W\to S^2$, and hence
the composite $D^4\to S^2$ through $F$, is open.

## Verification

Run these commands from the workspace root.

~~~sh
python3 work/ARXM-30198/verify.py
python3 unsolved-science/tools/lean_check.py work/ARXM-30198/Solution.lean
~~~

The Python verifier searches a dyadic parameter grid and checks the
algebraic identities over the rationals by comparing entire polynomials.
It reported

~~~text
PASS: exact parameter search selected offset 1/4
PASS: exact radius, scale, strip, and endpoint inequalities
PASS: exact sphere, rotation, and local azimuth identities
~~~

Lean formalizes the construction, the strict cap approximation, and the
open projection, including the boundary cases. The final theorem
**OpenProjection.exists_open_projection** asserts an embedding of the
closed coordinate four-ball into the coordinate sphere times the plane,
with open first coordinate. The repository checker on Lean 4.36.0
reported

~~~text
[PASS] ./Solution.lean
   - axiom audit passed on 169 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
~~~

## References

- A. Petrunin, *A gallery of open problems in geometry that keep me
  puzzled and amused*, Problem 14, [arXiv:2510.11908v2](https://arxiv.org/abs/2510.11908v2).
- ε-δ, original [MathOverflow question 54568](https://mathoverflow.net/questions/54568/open-map-d%E2%81%B4-%E2%86%92-s%C2%B2).
