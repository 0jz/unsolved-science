# ARXM-30192 — A counterexample to Problem 37

George Csordas and Tamás Forgács ask whether the sequence
$$
\gamma_k=\frac{k^2+k+1}{k!}
$$
is complex zero decreasing. Under their Definition 4, multiplying each coefficient of a real polynomial by the corresponding $\gamma_k$ must never increase the number of nonreal zeros counted with multiplicity. The answer is **no**. [Problem 37](https://arxiv.org/html/1505.00355#S5)

## Degree-94 witness

Use the generalized Laguerre polynomial
$$
r(x)=\sum_{i=0}^{47}(-1)^i\binom{48}{i+1}\frac{x^i}{i!}.
$$
Let $u_k=[x^k]r(x)^2$, $\lambda_k=k!/(k^2+k+1)$, and $D=\sum_{k=0}^{94}\lambda_k u_k$. The two factorial denominators from the Laguerre coefficients combine with $k!$ to give
$$
D=\sum_{i=0}^{47}\sum_{j=0}^{47}
\frac{(-1)^{i+j}\binom{48}{i+1}\binom{48}{j+1}\binom{i+j}{i}}
{(i+j)^2+i+j+1}.
$$
Exact arithmetic gives $-4<D<-3$. Set
$$
p(x)=\sum_{k=0}^{94}\lambda_k u_k x^k-D,\qquad q(x)=r(x)^2-D.
$$
The multiplier at index zero equals one, so the coefficient substitution sends $p$ to $q$, including the constant term. By construction $p(1)=D-D=0$. The square term is nonnegative at every real $x$, and $-D>0$ makes $q(x)$ strictly positive on the real line. The leading coefficient of $q$ is $(1/47!)^2$. The leading coefficient of $p$ is that number multiplied by the positive $\lambda_{94}$. Both polynomials therefore have degree 94. The fundamental theorem of algebra gives 94 nonreal zeros for $q$ and at most 93 for $p$, which violates Definition 4.

## Prior literature

Definition 4 and Problem 37 supply the definition and question. Example 34 establishes the multiplier-sequence property for these same coefficients. That property concerns inputs whose roots are all real. This witness has both real and nonreal roots. [Csordas and Forgács, arXiv:1505.00355v2](https://arxiv.org/abs/1505.00355v2)

Craven and Csordas use reciprocal moments as a necessary condition for positive complex zero decreasing sequences on p. 423. Their Example 1.8 treats the sequence $k^2+k+1$. The polynomial above applies the reciprocal-square test to the factorial-damped sequence in Problem 37. This submission claims a checked counterexample. [Craven and Csordas, Complex Zero Decreasing Sequences, Methods and Applications of Analysis 2 (1995), 420–441](https://www.intlpress.com/site/pub/files/_fulltext/journals/maa/1995/0002/0004/MAA-1995-0002-0004-a004.pdf)

## Reproducing the exact arithmetic

The finite certificate uses integer coefficients throughout. The vector `root` represents $R=47!r$. It takes $M=\prod_{k=0}^{94}(k^2+k+1)$ and forms the integer image polynomial $Q=M R^2+c$, where $c=-M(47!)^2D>0$. Its input polynomial $P$ is the coefficientwise inverse transform of $Q$. Thus $P$ and $Q$ are the same positive scalar multiple of $p$ and $q$ above.

The certificate checks the sign of $c$, the nonzero leading coefficients, the exact identity $P(1)=0$, and the cross-multiplied coefficient identities
$$
(k^2+k+1)[x^k]P=k![x^k]Q\qquad(0\le k\le94).
$$
The integer identities establish the coefficient substitution at every degree because the remaining coefficients are zero. The exact root, strict positivity, and degree checks then give the comparison by the fundamental theorem of algebra above. The verifier independently checks the displayed rational sum for $D$. Run it with Python 3.12 using `python3.12 verify.py` from this directory.
