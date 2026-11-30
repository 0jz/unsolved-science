# ARXM-30035 — The sharp supremum of Qi and Guo's τ

Qi and Guo's Open Problem 3, equation (19), asks for the maximum of
\[
\tau(n,t)=\frac{t-(t+n+1)(t/(1+t))^{n+1}}{n},
\qquad n\in\{1,2,\ldots\},\quad t>0.
\]
There is no maximum. Its supremum is
\[
\frac{r}{1+r+r^2}=0.2984256075\ldots,
\quad e^r=1+r+r^2,\quad 1<r<2.
\]
Here \(r\) is the unique **positive** root. The equation also has a root at zero.
Mohamed Bouali obtained the same supremum with parameter \(\ell=1/r\).
The 2018 preprint uses maximum terminology, while the 2020 journal version
states the supremum. The proof below uses a direct pointwise comparison.

[Qi and Guo, Open Problem 3](https://rgmia.org/papers/v7n1/minus-one.pdf) ·
[Bouali, 2018 preprint](https://arxiv.org/pdf/1804.09966) ·
[Bouali, 2020 journal article](https://doi.org/10.7153/mia-2020-23-05)

## Proof

**Strict upper comparison.** Put \(m=n+1\) and \(y=m\log(1+1/t)\).
For every \(m\ge 2\), the inverse \(t=1/(e^{y/m}-1)\) exists for every
\(y>0\), and \((t/(1+t))^m=e^{-y}\). Define
\[
F(y)=\frac{1-(1+y)e^{-y}}{y},
\qquad g(z)=\frac1z-\frac1{e^z-1}.
\]
Substitution and subtraction give
\[
F(y)-\tau\left(m-1,\frac1{e^{y/m}-1}\right)
=\frac{1-e^{-y}}{m-1}\bigl(g(y/m)-g(y)\bigr).
\]
For \(z>0\), the function \(D(z)=e^{z/2}-e^{-z/2}-z\) has \(D(0)=0\) and
\(D'(z)=(e^{z/2}-1)^2/(2e^{z/2})>0\). Thus \(e^z-1>ze^{z/2}\), and
\[
g'(z)=-\frac1{z^2}+\frac{e^z}{(e^z-1)^2}<0.
\]
By the mean value theorem \(g(y/m)>g(y)\), so the comparison is strict
for every admissible pair.

**Sharpness.** Fix \(y>0\) and take \(t_m=1/(e^{y/m}-1)\) for integers
\(m\ge2\). Exactly,
\[
\tau(m-1,t_m)
=\frac{m}{m-1}\left[
\frac{1-e^{-y}}y\frac{y/m}{e^{y/m}-1}-e^{-y}
\right].
\]
Differentiability of the exponential at zero gives
\(z/(e^z-1)\to1\) as \(z\to0\) through positive values, so these admissible
values tend to \(F(y)\).

**Optimization of the limit.** The derivative is
\[
F'(y)=-\frac{e^{-y}}{y^2}\left(e^y-1-y-y^2\right).
\]
The quotient \((e^y-1-y-y^2)/y^2=-1/2+\sum_{k=3}^\infty y^{k-2}/k!\)
is strictly increasing for \(y>0\), since comparison term by term is
nonnegative and the \(k=3\) term increases strictly. At \(y=1\) the numerator
is negative because \(e<3\). Indeed \(1/k!\le 2^{1-k}\) for \(k\ge2\) by
multiplying factors at least 2 and the \(k=3\) inequality is strict. The
geometric majorant for that tail sums to 1. At \(y=2\) the numerator is
positive because \(\sum_{k=0}^{4}2^k/k!=7\) and the omitted terms are positive.
Continuity gives precisely one positive root \(r\), with \(1<r<2\).
The derivative sign gives a unique global maximum of \(F\) at \(r\).
Substitution of \(e^r=1+r+r^2\) yields \(F(r)=r/(1+r+r^2)\).
The strict comparison makes this an upper bound that no admissible pair
attains. Sharpness at \(y=r\) makes it the least upper bound.

## Exact symbolic verifier

Run with Python 3.12 and SymPy 1.14.0.

~~~sh
python3.12 verify.py
~~~

| Proof step | Exact checks in the verifier |
| --- | --- |
| Strict upper comparison | Inverse substitution, exponential power via logarithms, difference identity, and factorizations of the derivative sign tests |
| Sharpness | Rational identity isolating the exponential difference quotient |
| Optimization of the limit | Derivative, Taylor coefficient formula, exact root-bracket constants, and root-value substitution |

The verifier reduces symbolic identities to zero and checks rational constants
exactly. The prose supplies the positivity, mean value theorem, series
comparison, continuity and limit arguments connecting those checks to the
universal claim. The decimal is illustrative. It is not used by the proof or
verifier.
