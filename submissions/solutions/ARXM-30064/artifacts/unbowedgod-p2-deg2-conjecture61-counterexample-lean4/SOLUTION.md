# ARXM-30064 · A counterexample to Conjecture 6.1

**Contributor** `unbowedgod`

Conjecture 6.1 of Benedetto, Ingram, Jones, Silverman and Tucker's arithmetic dynamics survey predicts that for every degree-\(d\) endomorphism of projective \(N\)-space in characteristic zero, the number of distinct points of exact period \(n\) eventually equals
\[
\sum_{m\mid n}\mu(n/m)(d^m+1)^N.
\]
The conjecture fails in dimension two at arbitrarily large prime periods. It still fails if the term \((d^m+1)^N\) is changed to the projective fixed-point intersection degree \(1+d^m+\cdots+d^{Nm}\). [Survey, Conjecture 6.1 and its multiplicity footnote](https://arxiv.org/html/1806.04980v2#S6.Thmtheorem1)

## The morphism

Over \(\mathbb Q\), take
\[
F([X:Y:Z])=[X^2+XZ:Y^2:Z^2].
\]
The three homogeneous quadratics have no common projective zero. A common zero would first force \(Y=Z=0\), then \(X=0\). They therefore define a degree-two morphism. Work over \(\overline{\mathbb Q}\) to count distinct points.

Write \(G(x)=x+x^2\) and \(D=2^n\) for \(n\ge1\). On the chart \([x:y:1]\), the map \(F^n\) sends \((x,y)\) to \((G^{\circ n}(x),y^D)\). The monic polynomial \(G^{\circ n}\) has degree \(D\). Moreover, \(G^{\circ n}(x)-x\) is divisible by \(x^2\). For the induction, if \(G^{\circ n}(x)=x+x^2R_n(x)\), then
\[
G^{\circ(n+1)}(x)-x=x^2\bigl(R_n(x)+(1+xR_n(x))^2\bigr).
\]
It follows that \(G^{\circ n}(x)=x\) has at most \(1+(D-2)=D-1\) distinct roots. The equation \(y^D=y\) has at most \(D\) roots, giving at most \((D-1)D\) distinct fixed points on the affine chart.

On the line at infinity, \([x:1:0]\) maps to \([x^D:1:0]\) under \(F^n\), and \([1:0:0]\) is fixed. The line at infinity contributes at most \(D+1\) points. Hence the total number of distinct fixed points of \(F^n\), and in particular its number of exact period-\(n\) points, is at most \(D^2+1\).

## Failure at unbounded periods

Let \(n=p\) be any prime with \(p\ge 3\), so that \(D\ge8\). The printed Möbius sum is \((D+1)^2-9=D^2+2D-8\). The sum obtained using the projective intersection degree is \((1+D+D^2)-(1+2+4)=D^2+D-6\). Both exceed \(D^2+1\). Since primes are unbounded, the same degree-two morphism contradicts eventual equality.

For context, the projective intersection degree comes from intersecting the graph of an endomorphism with the diagonal in \(\mathbb P^N\times\mathbb P^N\). The diagonal has class \(\sum_{i=0}^N H_1^{N-i}H_2^i\), and its restriction to the graph replaces \(H_2\) by \(d^mH_1\). In this example the deficit in distinct points persists because the double fixed root \(x=0\) occurs over every fixed \(y\)-coordinate in the affine chart.

## Attribution and verification

The survey's footnote gives \(x^2+1/4\) as a one-variable example of a double fixed root. Its translation by \(1/2\) is \(G\) above. The argument uses that same parabolic fixed point in one coordinate and a squaring map in the other coordinate to force an unbounded sequence of failures. The cited 2019 journal version retains the same Conjecture 6.1 and footnote. [Journal version](https://www.ams.org/journals/bull/2019-56-04/S0273-0979-2019-01665-6/S0273-0979-2019-01665-6.pdf)

`Solution.lean` represents the projective plane by its three disjoint normalized charts. It verifies the homogeneous formula on those representatives, absence of base points, the iterated polynomial identities, the cardinal bounds and the two strict inequalities at arbitrarily large prime periods. `verify.py` checks exact counts at primes \(3,5,7\) using integer coefficient arithmetic and modular square-freeness certificates. Lean proves the unbounded-period statement.
