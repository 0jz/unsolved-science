# Four Fermat pseudoprime conjectures under both conventions

Coman's 2013 collection includes four conjectures about Fermat pseudoprimes in Part One, p. 5, numbered 21–24. They also appear as Conjectures 1–4 of his standalone paper. The standalone examples `(n,a)=(21,6),(45,10),(91,14)` pass the test $a^n\equiv a\pmod n$ and fail $a^{n-1}\equiv1\pmod n$. This distinguishes the two conventions and supports reading the conjectures in that paper with the unshifted exponent. In both conventions, a pseudoprime must be composite and greater than one. [Collected conjectures](https://www.vixra.org/pdf/1309.0145v1.pdf) · [Standalone paper, pp. 2–3](https://vixra.org/pdf/1304.0017v1.pdf)

| Conjecture | Unshifted test $a^n\equiv a$ | Exponent-minus-one test $a^{n-1}\equiv1$ |
| --- | --- | --- |
| 21 | Holds for every permitted prime $p$. | Holds for every odd prime $p$. The printed hypotheses also allow $p=2$, which fails. |
| 22 | Holds for every permitted $p$. | Holds for every permitted $p$. |
| 23 | Holds for every permitted prime pair $(p,q)$. | Holds exactly when $(p,q)\ne(5,3)$. |
| 24 | Both bases work exactly when $k\not\equiv1\pmod p$. | Both bases work exactly when $k\bmod p\not\in\{0,1,2\}$. |

The exponent-minus-one test forces the base to be coprime to $n$. Multiplying its congruence by $a$ gives the unshifted test.

## Conjectures 21 and 22

For Conjecture 21, take any odd $p>1$ and $k=(p-1)/2$. Then

$$p(2p+1)-2kp=p(p+2)=(p+1)^2-1.$$

The candidate is odd and composite, and $(p+1)^2\equiv1$ modulo the candidate. Raising this congruence to the integer power $(n-1)/2$ gives the exponent-minus-one test, hence the unshifted test. This proof needs no primality of $2p+1$.

When $p=2$, take $k=1$ to obtain $n=6$, and $3^6\equiv3\pmod6$ gives the unshifted test. For the exponent-minus-one test, the positive composite possibilities even if $k=0$ is allowed are $10$ and $6$. Both $3^9\bmod10$ and $3^5\bmod6$ are $3$. At $k=2$ the candidate is prime, and larger $k$ give nonpositive numbers.

For Conjecture 22, take any odd $p>3$ and $k=(p+1)/2$. Now

$$p(2p-1)-2kp=p(p-2)=(p-1)^2-1.$$

The same construction passes both tests with base $p-1$.

## Conjecture 23

Let $p,q$ be primes and $q^2=2p-1$. The prime $q$ is odd because $q=2$ would give $2p=5$, and $p\ne q$ because equality would give $(q-1)^2=0$. When $q=3$ one gets $p=5$, $n=15$, and base $6$. Since $6^2\equiv6\pmod{15}$, the unshifted test holds. The exponent-minus-one test fails because $3$ divides the base.

For $q\ne3$, the equation $2(p+1)=q^2+3$ implies $q\nmid p+1$. Since $p-1=(q-1)(q+1)/2$, we have $q-1\mid pq-1$. Fermat's little theorem gives $(p+1)^{pq-1}\equiv1\pmod q$. Modulo $p$, the same congruence follows from $p+1\equiv1$. The Chinese remainder theorem gives the exponent-minus-one congruence modulo $pq$, hence both tests hold.

## Conjecture 24

Take a prime $p>3$, an integer $k>1$, and put $q=k(p-1)+1$ and $n=pq$. Both factors exceed one. The two bases are $q-1$ and $q+1$. The exponent $N=n-1=(p-1)(pk+1)$ is even. Modulo $q$ both bases to exponent $N$ are $1$, so raising either base to exponent $n$ gives the base back modulo $q$.

Modulo $p$, Fermat's little theorem gives $a^n\equiv a$ for every base, since $p-1\mid n-1$. This includes $p\mid a$, since both sides are zero in that case. The Chinese remainder theorem therefore gives the unshifted congruence modulo $n$ for both bases whenever $p\nmid q$.

If $p\mid q$, then $pq\mid q^2$. Expanding the plus base to exponent $n$ gives

$$(q+1)^n\equiv1+nq\equiv1\pmod{pq}.$$

Since $1$ and $q+1$ differ by $q$, the plus base fails. Thus both bases pass the unshifted test exactly when $p\nmid q$, or equivalently $k\not\equiv1\pmod p$. The input $p=5,k=6$ gives $q=25$, $n=125$, and $26^{125}\equiv1\pmod{125}$, an explicit counterexample to the unrestricted conjecture.

For the exponent-minus-one test, either base divisible by $p$ fails immediately modulo $p$. When $p\mid q$, the plus base again fails, because

$$(q+1)^{n-1}\equiv1+(n-1)q\pmod{pq}$$

and $p\nmid n-1$. In the remaining cases, both bases are coprime to $p$, so Fermat's little theorem gives $1$ modulo $p$, and the Chinese remainder theorem gives $1$ modulo $n$. Simultaneous success thus excludes exactly divisibility of $q-1$, $q$, or $q+1$ by $p$. These conditions exclude $k\equiv0,1,2\pmod p$, respectively.

The article's example $p=5,k=2$ has $n=45$ and bases $8,10$, and both pass the unshifted test. Its example $p=7,k=4$ has $n=175$ and bases $24,26$ by the formula. The displayed $28$ is outside the formula and gives $28^{175}\equiv7\pmod{175}$. [Author's examples](https://vixra.org/pdf/1304.0017v1.pdf)

## Verification and prior catalog work

The Lean file proves both columns for all inputs. The unshifted results are `conjecture21_weak`, `conjecture22_weak`, `conjecture23_weak` and `conjecture24_weak_iff` in namespace `ShiftedFermat`. The exponent-minus-one results are `conjecture21_iff`, `conjecture22`, `conjecture23_iff` and `conjecture24_iff`. It also checks the three source examples that distinguish the conventions.

With the repository's pinned Lean 4.36.0 and Mathlib, run from the repository root:

```bash
python tools/lean_check.py --require-compile submissions/solutions/FORM-21183/artifacts/aghilliotti-fermat-conjectures-21-24/ShiftedFermat.lean
```

The existing catalog source audit concerns the distinct Conjecture 19. [Catalog audit #668](https://github.com/Okidoki9903/unsolved-science/pull/668)
