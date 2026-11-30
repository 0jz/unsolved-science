# Counterexamples to the common-phase conjectures

Submitted by **@aghilliotti** with assistance from **Codex**.

The construction refutes Conjecture 3 of De Koninck, Kátai and Phong (2019), with a kernel-checked proof. Exponentiating the same example refutes Conjecture 1. Both printed conjectures use one common phase on all exceptional primes. [Original paper, §§2–3](https://ac.inf.elte.hu/Vol_049_2019/doi/425_49.pdf)

## Conjecture 3

Set \(a=\sqrt2\) and \(g(n)=a(v_2(n)+2v_3(n))\) on the positive integers, where \(v_p\) denotes the exponent of \(p\). This is completely additive. For \(n=12j+1\), both exponents in \(n\) are zero, and \(v_2(n+1)=1\), \(v_3(n+1)=0\). Thus \(g(n+1)-g(n)=\sqrt2\) on a progression of natural density \(1/12\). The consecutive differences converge modulo one to \(\sqrt2-1\) on that progression, so \(g\) belongs to the paper’s class \(K\).

Suppose \(g(n)=d\log n+u(n)+v(n)\) as in Conjecture 3. There is a single positive integer \(k\) with \(ku(n)\in\mathbb Z\). For a prime set \(B\) with \(\sum_{p\in B}1/p<\infty\), the values \(v(p)\) are integral off \(B\) and have a fixed common residue modulo one on \(B\). This includes the printed requirement of exact equality to a fixed value on \(B\).

By divergence of the sum of prime reciprocals, there are two distinct primes \(p,q\) outside \(B\cup\{2,3\}\). At these primes \(g\) vanishes, so \(kd\log p\) and \(kd\log q\) are integers. If \(d\ne0\) these are nonzero integers \(b,c\), respectively. Then \(\log p/\log q=b/c\), giving \(p^{|c|}=q^{|b|}\), contrary to unique factorization. Hence \(d=0\).

Both 2 and 3 must belong to \(B\), because \(g(2)=a\) and \(g(3)=2a\) are irrational and \(kg(p)\) is integral at every prime off \(B\). The common residue now gives \(v(3)-v(2)\in\mathbb Z\). Consequently \(k(g(3)-g(2))=k\sqrt2\) would be integral, a contradiction.

## Conjecture 1

Let \(f(n)=\exp(2\pi i g(n))\). The function is completely multiplicative and has unit modulus. On \(n=12j+1\), the sequence \(f(n+1)\overline{f(n)}\) is constant at \(\exp(2\pi i\sqrt2)\), so \(f\) belongs to \(H\).

If \(f(n)=n^{it}b(n)c(n)\) as in Conjecture 1, one positive integer \(k\) satisfies \(b(n)^k=1\) for every \(n\). The factor \(c(p)\) equals 1 outside a reciprocal-summable prime set \(B\) and has a common phase \(\xi\) on \(B\). At distinct primes \(p,q\) outside \(B\cup\{2,3\}\), raising to the \(k\)-th power gives \(kt\log p/(2\pi),kt\log q/(2\pi)\in\mathbb Z\). The same prime-power argument forces \(t=0\). Neither \(f(2)\) nor \(f(3)\) is a root of unity, so both belong to \(B\). The proposed factorization would give \(f(3)^k=f(2)^k=\xi^k\). Their ratio is \(\exp(2\pi i\sqrt2)\), which has infinite order. This is a contradiction.

## Formal scope

The Lean file proves the Conjecture 3 counterexample in full. It formalizes complete additivity on positive integers, a positive lower density count, convergence modulo one, reciprocal summability and failure of the decomposition. It proves \(N\le24\#\{n<N:n\equiv1\pmod{12}\}\) for \(N\ge24\). The exclusion permits arbitrary real prospective factors subject to the published congruences, so it also covers the narrower class of completely additive factors. The proof for Conjecture 1 is given in prose above.

Run the repository checker with Lean 4.36.0 and the pinned Mathlib v4.36.0 cache.

~~~sh
python tools/lean_check.py submissions/solutions/FORM-21605/artifacts/aghilliotti-two-prime-phases/ConsecutivePhases.lean
~~~

The accompanying log records the successful compilation and axiom audit. The counterexamples rely on the common-phase requirement. A variant allowing independent values on exceptional primes is a different statement. Conjecture 2 is outside the scope of this contribution.
