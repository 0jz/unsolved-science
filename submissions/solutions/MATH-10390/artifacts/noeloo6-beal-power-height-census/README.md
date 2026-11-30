# Beal equations through a power height of 10¹⁸

For positive integer bases and exponents $x,y,z\ge3$, the equation $A^x+B^y=C^z\le10^{18}$ has **zero primitive solutions**. There are 1,787 distinct additive triples of power values $(a,b,c)$ with $a\le b$ in this range. Each has a common prime divisor. Different exponent representations of the same integer count once. This is a reproducible finite search for milestone MATH-10390.M1. [Exact result](result.json) · [Recorded computation](https://github.com/NOELOO6/unsolved-science-solutions/actions/runs/46354171712)

| Quantity | Count |
| --- | ---: |
| Distinct powers, including 1 | 1,036,002 |
| Cubes | 1,000,000 |
| Other powers | 36,002 |
| Triples with exactly one noncube | 1,603 |
| Triples with exactly two noncubes | 93 |
| Triples with three noncubes | 91 |
| Primitive triples | 0 |

## Scope and proof of coverage

The bound is on the value of the largest term. For bases at least two it allows exponents up to 59, subject only to the term fitting the height. The value $1$ includes every exponent. The same search excludes primitive solutions for nonzero signed bases when the absolute values of *all three* powers are bounded by $10^{18}$: moving negative terms to the other side yields a positive power equal to a sum of two positive powers.

Let $P$ be the set of positive powers of exponent at least three up to height $H$. Take all cubes through $H$, then all $b^e$ with $b\ge2$, $e\ge4$ and $b^e\le H$. The latter bases need only range up to $\lfloor H^{1/4}\rfloor$. The code uses integer arithmetic for both root bounds. Store one generating base–exponent pair for each noncube, sufficient to enumerate all its divisors.

1. **Three cubes.** A positive cube cannot be a sum of two positive cubes by the classical exponent-three Fermat theorem. The two smaller validation runs also check this case by direct enumeration. [Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/FLT/Three.lean)
2. **Exactly one noncube.** Call it $v$. Then either $v=s^3+r^3$ or $v=s^3-r^3$, with $s\ge r>0$. In the sum case $d=s+r$ divides $v$ and $4v/d-d^2=3(s-r)^2$. In the difference case $d=s-r$ divides $v$ and $4v/d-d^2=3(s+r)^2$. Enumerate every positive divisor $d$ of $v$ and test this square identity exactly. The magnitude of the square root relative to $d$ distinguishes the two cases. Parity, positivity, and the height bound recover exactly the allowed $r,s$.
3. **At least two noncubes.** For every two noncubes $u\le v$, test $u+v\in P$. If the result and one summand are noncubes and the other summand is a cube, also test whether $v-u$ is a positive cube. These two roles exhaust the possibilities.
4. **Primitivity.** A prime divides a powered value exactly when it divides its base. Since $c=a+b$, the three bases share a prime exactly when $\gcd(a,b)>1$. The program checks this on every recorded identity and emits every primitive witness it finds.

The report includes a SHA-256 digest of all 1,787 triples. Sort lexicographically by integer $(a,b,c)$ and encode each as the ASCII line `a,b,c\n`, with decimal integers and no spaces.

## Reproduction

The default run uses the small height $10^6$. For every height through $10^9$, the script cross-checks its *entire set of triples* with a second algorithm that directly tests all pairs of powers. The hosted workflow cross-checked heights $10^6$ and $10^9$, then ran the full census on one GitHub runner. [Implementation](search.py)

```sh
python3 search.py
python3 search.py 1000000000000000000
```

Earlier Beal searches by Norvig and others cover broad base–exponent boxes. This artifact supplies an independently reproducible census and checksum at a specified height. It makes no record-bound claim. [Norvig's search](https://norvig.com/beal.html) · [Earlier computational bounds](https://notabs.org/beal-conjecture/index.htm)
