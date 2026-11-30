# The base quantifier for prime palindromes

Fix an integer base $b ≥ 2$. Use the canonical digit expansion, with no leading zeros. The fixed-base question is whether, for every bound $N$, there is a prime $p>N$ with palindromic base-$b$ digits. The catalog's wording also permits asking for infinitely many primes simultaneously palindromic in all bases. Every integer $m ≥ 2$ has digits 10 in base $m$, so the simultaneous class is empty. At the other extreme, every positive integer is a one-digit palindrome in every base larger than itself. Allowing a new base for each prime makes the question automatic.

There is also an exact test in the two-digit range. Two equal digits of value $d$ give $d(b+1)$. If this is prime, its factor $b+1>1$ must equal the prime, whence $d=1$. Conversely, whenever $b+1$ is prime its base-$b$ digits are 11. In longer even lengths, symmetry pairs powers $b^i,b^{2k-1-i}$ with opposite residues modulo $b+1$. Thus every even-length palindrome is divisible by $b+1$, and the only possible even-length prime palindrome is the same 11. A fixed-base infinitude result would therefore need unbounded odd lengths.

Banks, Hart and Sakata fix the base before varying the integer in their distribution theorem. Their relative-density bound permits an infinite set of prime palindromes. [Almost all palindromes are composite](https://arxiv.org/abs/math/0405056)

`Digits.lean` verifies the digit obstruction at the integer's own base, the one-digit calculation, and the two-digit prime factor calculation. Run `python tools/lean_check.py path/to/Digits.lean` from the repository root. `python check.py` independently checks the even-length classification in bases 2 through 50 for primes below 20,000.
