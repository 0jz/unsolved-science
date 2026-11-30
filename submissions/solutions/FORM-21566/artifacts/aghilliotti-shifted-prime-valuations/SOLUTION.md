# A prime valuation refutes Kátai–Phong Conjectures 3 and 4

Conjectures 3 and 4 of Kátai and Phong (2015, §3, p. 234) concern real-valued completely additive functions evaluated at two distinct positive shifts of every prime. Conjecture 3 asserts that if the functions agree modulo one on the shifted inputs, then all their values are integers. Conjecture 4 asserts that if the shifted values agree exactly, then the functions vanish identically. The published statements allow shifts with a common divisor. [Original paper](https://ac.inf.elte.hu/Vol_044_2015/233_44.pdf)

## Counterexample

Take shifts $a=3$ and $b=9$ and set $f_1(n)=f_2(n)=v_3(n)/2$ for $n\ge1$, where $v_q(n)$ denotes the exponent of $q$ in $n$. Unique factorization gives $v_3(mn)=v_3(m)+v_3(n)$, so both functions are completely additive.

For each prime $p\ne 3$, neither $p+3$ nor $p+9$ is divisible by $3$. Thus the shifted values both vanish. At $p=3$, the shifted inputs are $6$ and $12$, each with valuation $1$. Hence $f_1(p+3)=f_2(p+9)$ for every prime $p$. Exact equality also gives congruence modulo one. Both functions take the value $1/2$ at $n=3$, which violates both conjectures' conclusions.

For every odd prime $q$, the same construction works with $f_1=f_2=v_q/2$ and shifts $q,q^2$. For primes $p\ne q$, both shifted values vanish. At $p=q$, the shifted inputs are $2q$ and $q(q+1)$, each with $q$-valuation $1$.

## Verification and scope

`ShiftedPrimeValuations.lean` defines both published statements over the reals on positive integers and proves their negations as `ShiftedPrimeValuations.conjecture3_false` and `ShiftedPrimeValuations.conjecture4_false`. It also proves the shifted-value identity for every odd prime $q$. With the repository's pinned Lean 4.36.0 and Mathlib, run from the repository root:

```bash
python tools/lean_check.py --require-compile submissions/solutions/FORM-21566/artifacts/aghilliotti-shifted-prime-valuations/ShiftedPrimeValuations.lean
```

The local output is recorded in `Lean-check.txt`. Nelson's 2026 preprint addresses the separate Conjecture 6 from the same paper. This submission concerns precisely Conjectures 3 and 4. [Nelson, *Additive Relations and Betti Growth in Goldbach Rings*](https://arxiv.org/abs/2611.14580)
