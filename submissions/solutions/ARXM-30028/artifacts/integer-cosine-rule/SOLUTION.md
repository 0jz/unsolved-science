# An integer cosine rule for ordered lattice triangles

Problem 1 in §1.3 of [*Open problems in geometry of continued fractions*](https://arxiv.org/html/1712.01450v1#S1.SS3) asks for an integer cosine rule. For a noncollinear lattice triangle \(ABC\), let \(a,b,c\) be the integer lengths of \(BC,AC,AB\), respectively. Let \(s,t\) be the integer sine and cosine of the ordered angle \(BAC\), with \(AB\) as the first ray.

The forward rule is

\[
a=\gcd(bt-c,bs).
\]

Here the gcd is nonnegative and takes the absolute values of its arguments. For the reverse problem, even supplying the sine can leave multiple cosines. The same rule and a coprimality test give the exact set of possible cosines.

## Normal coordinates and proof

Translate \(A\) to the origin and write the displacement vectors \(AB=cu\), \(AC=bv\) with \(u,v\) primitive. For an integral displacement vector \((x,y)\), its integer length is \(\gcd(x,y)\). Dividing both coordinates by this gcd gives a primitive vector in the same direction. An integral change of basis with determinant \(\pm1\) preserves the common divisors of the coordinates because the matrix and its inverse have integer entries.

Bézout coefficients for \(u\) give a first row taking \(u\) to \(1\). A perpendicular second row takes \(u\) to \(0\) and can be signed so that its value on \(v\) is positive. Subtracting a multiple of the second row from the first reduces the first coordinate of \(v\) modulo the positive second coordinate. Thus the rays become \((1,0)\) and \((r,s)\), where \(s>0\), \(0\le r<s\), and \(\gcd(r,s)=1\).

These are the Hermite coordinates for the integer trigonometric invariants in [*Multidimensional integer trigonometry*, §1.2.4](https://arxiv.org/html/2302.02720v3). The positive coordinate \(s\) is the integer sine. When \(s>1\), the cosine equals \(r\). When \(s=1\), the reduced residue is \(0\) and Remark 1.17 gives integer cosine \(1\).

In these coordinates the displacement \(BC\) is \((br-c,bs)\). Its length is the gcd of the two entries. The sine-one convention leaves the formula valid because \(\gcd(-c,b)=\gcd(b-c,b)\).

## Exact reverse criterion

Fix \(b,c>0\) and \(s>0\). If \(s>1\), the possible integers \(t\) are exactly those satisfying

\[
1\le t<s,\qquad \gcd(t,s)=1,\qquad \gcd(bt-c,bs)=a.
\]

If \(s=1\), the only candidate is \(t=1\), which occurs exactly when \(a=\gcd(b,c)\). Necessity follows from the normal form and the rule. For sufficiency, take \(A=(0,0)\), \(B=(c,0)\), and \(C=(br,bs)\), using \(r=t\) for \(s>1\) and \(r=0\) for \(s=1\). The coprimality and positivity conditions give the prescribed primitive rays, side lengths, and angle data.

For \(a=b=c=1\) and prime \(s=p\), the gcd conditions exclude precisely residues \(0\) and \(1\). Thus all \(p-2\) cosines \(2,\ldots,p-1\) occur with the same data. In particular, \(A=(0,0)\), \(B=(1,0)\), \(C=(2,5)\) and the triangle with \(C=(3,5)\) both have three unit lengths and sine \(5\) at \(A\). Their cosines are \(2\) and \(3\). In both triangles the determinant has absolute value \(5\), so the other two integer sines also agree by the integer sine formula.

## Prior work and scope

[*Elementary notions of lattice trigonometry*, Theorem 1.15](https://www.mscand.dk/article/download/15058/13053/34559#page=10) already reconstructs the third side and the remaining angles from two lengths and the included integer tangent, with coordinates that imply the forward gcd formula after adopting the same ray order. The paper asks the broader cosine-rule question in Appendix C, Problem 2. The contribution here formalizes the forward equation, characterizes all compatible cosines when the sine is supplied, and proves that the direct three-side cosine formula is impossible, including an unbounded prime-sine family. This is the scope of the claim for Problem 1.

Lean proves the arbitrary-displacement statement in `LatticeCosine.arbitrary_triangle`, exact compatibility in `LatticeCosine.realizable_iff`, failure of a single-valued converse in `LatticeCosine.no_cosine_from_lengths_and_sine`, and the prime-sine family in `LatticeCosine.unit_lengths_prime_sine`. The identification with the LLS definition uses the cited Hermite normal-form characterization.

From the repository root, verify with Lean 4.36.0 using

```sh
python3.14 tools/lean_check.py --require-compile submissions/solutions/ARXM-30028/artifacts/integer-cosine-rule/Solution.lean
```
