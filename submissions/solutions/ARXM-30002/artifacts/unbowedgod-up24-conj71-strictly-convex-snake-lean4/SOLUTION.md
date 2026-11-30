# A strictly convex counterexample to UP24 Conjecture 7.1

**ARXM-30002 · unbowedgod**

Conjecture 7.1 of *Open Problems UP24* asserts that the snake polynomial for a continuous, nonnegative, even, convex majorant has a nonnegative expansion in the first-kind Chebyshev basis. The following degree-six counterexample has a positive, strictly convex majorant. [UP24 §7](https://arxiv.org/html/2504.04845v1#S7)

Take
$$
  \mu(x)=3354+3354x^2+15960\max(0,|x|-2/5)
$$
and
$$
  P(x)=254375x^6-325600x^4+90863x^2-3354.
$$

The majorant is positive, even and continuous. The hinge is convex because it is the maximum of the three affine functions $0,x-2/5,-x-2/5$. Adding $3354x^2$ gives strict convexity.

## Snake conditions

Both functions are even, so it suffices to prove the corridor bound on $[0,1]$.

For $0\le x\le 2/5$, put $z=4/25-x^2$. The exact differences are
$$
\begin{aligned}
\mu-P &= (2-5x)(5x+2)(10175z^2+8140z+2853/25),\\
\mu+P &= x^2(254375z^2+244200z+48633).
\end{aligned}
$$
For $2/5\le x\le 1$, put $z=x-2/5$. The differences are
$$
\begin{aligned}
\mu-P &= (1-x)(5x-2)(50875z^4+152625z^3+148555z^2+50061z+22796/5),\\
\mu+P &= (5x-4)^2(10175z^4+32560z^3+35816z^2+(78144/5)z+48633/25).
\end{aligned}
$$
Each displayed factor is nonnegative on the indicated interval. The zeros give the seven strictly decreasing alternation points $1,4/5,2/5,0,-2/5,-4/5,-1$, with contact signs $+,-,+,-,+,-,+$. The corridor and alternating contacts are the two defining conditions from §7.

## Negative Chebyshev coefficient

The expansion is
$$
 P=-\frac{8485}{16}T_0+\frac{59833}{32}T_2
      +\frac{111925}{16}T_4+\frac{254375}{32}T_6.
$$
Distinct degrees give uniqueness of the expansion. Equivalently, the linear functional $q\mapsto [x^0]q+\tfrac12[x^2]q+\tfrac38[x^4]q+\tfrac5{16}[x^6]q$ takes value one on $T_0$ and zero on $T_1,\ldots,T_6$, so it directly forces the negative constant coefficient.

## Prior work and verification

The trureturing formalization had already refuted the original conjecture with a degree-six snake for a piecewise-linear convex majorant. Its write-up explicitly leaves strictly convex majorants open. The witness here strengthens that resolution by exhibiting a positive strictly convex majorant with different alternation points. [Prior verified counterexample](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Analytic/Chebyshev/SnakeChebyshevExpansionRefutation.html)

`Solution.lean` proves the exact degree, global strict convexity and positivity of the majorant, the corridor inequalities, the ordered contacts, and impossibility of a nonnegative expansion in Mathlib's first-kind Chebyshev polynomials. Its main theorem is `UP24Snake.conjecture_7_1_counterexample`. The independent `verify.py` uses rational polynomial division and Bernstein coefficient tests over both entire intervals, and computes the Chebyshev coefficients via the three-term recurrence.

Run from the root of an Unsolved Science checkout, substituting the paths to the artifacts.

```sh
python3.14 tools/lean_check.py --require-compile path/to/Solution.lean
python3.14 path/to/verify.py
```
