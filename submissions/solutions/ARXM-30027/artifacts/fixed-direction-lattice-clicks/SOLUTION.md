# Two polygonal arcs with identical lattice clicks

This answers the fixed-direction clause of Problem 1, Question 1 in the Levi section of the survey (printed page 7). Even the multiplicity of each click at every positive spacing and every translation distance fails to determine an arc up to Euclidean congruence. The survey also asks about supplying data for all rotations of the curve. That is a separate inverse problem. [Source, arXiv:2110.10750v2](https://arxiv.org/pdf/2110.10750v2#page=7)

## Model and counterexample

For a curve \(C\), use the square lattice \(\varepsilon\mathbb Z^2\) and move \(C\) by \((t,0)\). At translation distance \(t\) the recorder emits one click for each lattice site on the translated curve. Thus the set of sites contributing a click is

\[
H_C(\varepsilon,t)=\{(m,n)\in\mathbb Z^2:(\varepsilon m-t,\varepsilon n)\in C\}.
\]

Let \(C_f\) and \(C_g\) be the graphs \(y\mapsto(f(y),y)\) and \(y\mapsto(g(y),y)\) on \([-5,5]\), where

\[
f(y)=\min(y,3-2y),\qquad
g(y)=f(y)+\max(y-3,0)-\max(-y-3,0).
\]

These are compact, simple polygonal arcs. In each graph the second coordinate identifies the parameter. The first graph has a corner at height \(1\). The second has corners at heights \(-3,1,3\).

Define \(r(y)=y\) for \(|y|\le3\) and \(r(y)=-y\) otherwise. Direct substitution gives \(g(y)=f(r(y))\). At \(y=\pm3\), \(f(3)=f(-3)=-3\), so the outer reflections meet the middle graph continuously.

For fixed \(\varepsilon>0\), keep the column \(m\) of each site and replace its row \(n\) by \(-n\) if \(|\varepsilon n|>3\). This is an involution on lattice sites. Because \(r\) preserves \(|y|\), it preserves the allowed height interval. The identity \(g(y)=f(r(y))\) sends exactly the sites in \(H_{C_g}(\varepsilon,t)\) to those in \(H_{C_f}(\varepsilon,t)\). Each of these hit sets is finite because the translated arcs are bounded and the lattice has positive spacing. The site bijection proves equality of multiplicities even when several sites click at once.

## Noncongruence

The first arc is contained in two lines, \(x=y\) and \(x=3-2y\). The second arc contains

\[
(-7,-5),\ (-5,-4),\ (-2,-2),\ (0,0),\ (-1,2).
\]

The signed double area is nonzero for every one of their ten triples. If the second arc lay in an affine image of the first, at least three of the five points would have preimages on the same line. Their signed double area would then be zero, since an affine map multiplies signed double area by the determinant of its linear part. This contradiction rules out every affine containment, including equality under a rigid motion.

## Lean verification

`Solution.lean` defines the curves and the lattice hit sets over the real numbers. `hitEquiv` proves the site bijection for arbitrary spacing and translation. `no_affine_containment` checks the ten determinants and proves the obstruction. `fixed_direction_counterexample` combines the geometric and observational statements.

From the repository root, run:

```sh
python3.14 tools/lean_check.py --require-compile \
  submissions/solutions/ARXM-30027/artifacts/fixed-direction-lattice-clicks/Solution.lean
```
