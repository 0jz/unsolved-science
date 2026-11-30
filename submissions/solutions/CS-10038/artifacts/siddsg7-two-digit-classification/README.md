# Complete two-digit classifications in bases 4 through 4096

For [CS-10038](https://unsolvedscience.org/problems/#CS-10038), call a positive integer admissible if the standard base-`B` expansions of it and its square together use at most two digit symbols. There is no bound on the integer in the classification for bases 4 through 4096. In that entire base range, only four admissible integers use three or more digits with no zero in either expansion.

| Base | Integers with at least three digits and no zero in either expansion |
| ---: | --- |
| 4 | 37, 165 |
| 5 | 34 |
| 7 | 285 |
| All other bases from 4 to 4096 | None |

The integers 37, 165, 34 and 285 are written here in decimal. The remaining solutions are the powers of the base and the one- or two-digit numbers listed by the executable. In decimal the complete set is `{1, 2, 3, 5, 6, 11} ∪ {10^j : j≥1}`. In base 4 the complete set is `{1, 5, 37, 165} ∪ {4^j : j≥1}`, again writing the integer values in decimal.

For base 3 the exact certified range is `1 ≤ n < 3^60`. Its zero-free solutions in that range are `1, 2, 4, 5, 7, 22, 43, 131, 394`, in decimal. All powers of 3 are also admissible. The argument for base 3 stops at that bound.

## When zero occurs

Suppose both expansions use only `{0,d}`, for a nonzero digit `d`. After removing trailing zeros, write the integer as `dM`, where the base-`B` digits of `M` are 0 and 1 and the units digit is 1. The square of `dM` is `d²M²`, and dividing its digit expansion by `d` gives a base-`B` expansion of `dM²` with digits 0 and 1. Its units digit is `d` because `M≡1 (mod B)`. This forces `d=1`.

For `B≥3`, if `M>1` let `e≥1` be the first nonzero digit position above the units. Then `M≡1+B^e (mod B^{e+1})` and `M²≡1+2B^e (mod B^{e+1})`. The square's digit at position `e` would be 2. Thus `M=1` and the original integer was a power of the base.

This also gives the single-digit-symbol result `n=1` for all bases greater than 2, since a power of the base above 1 needs both zero and one. In base 2 all positive integers meet the two-symbol condition. A binary integer of length at least two with just one symbol ends in binary `11`; its square is 1 modulo 4 and cannot itself have only ones. Thus the one-symbol result is `n=1` in base 2 as well.

## Certificates for two nonzero digits

Fix an alphabet `D={a,b}` with `1≤a<b≤B−1`. An alphabet is discarded at the units position unless some `d∈D` has `d² mod B∈D`. The verifier generates all alphabets that pass this restriction by looping over the possible units digits. Each such digit can be paired with any other nonzero digit if it is idempotent modulo the base, and otherwise only with its squared residue when nonzero.

The surviving alphabets are checked using two finite collections at each length `k`.

- A suffix `s` survives if its `k` digits and the lowest `k` digits of `s²` all belong to `D`. If a longer integer ends in `s`, its square has exactly that residue modulo `B^k`. To extend a surviving suffix, prepend either digit of `D` and test just the new square digit at position `k`. A missing digit in the square residue is a padded zero, which fails the nonzero alphabet.
- Let `p` be a candidate prefix of length `k`. For a completion of length `m≥k`, the normalized input `x=n/B^m` obeys
  `p/B^k ≤ x ≤ (p+b/(B−1))/B^k`.
  The square has length `2m` or `2m−1`. Its first `k` digits have value `floor(B^k x²)` or `floor(B^{k+1} x²)`, respectively. Squaring the exact rational interval endpoints gives two conservative integer intervals. The prefix survives if either interval contains a `k`-digit word over `D`. A prefix discarded at a given depth cannot start a valid longer word.

If either collection is empty at length `k`, no solution of length at least `k` exists for that alphabet. At every smaller length the script squares every member of the shorter collection and checks the full square. Every valid integer of that length appears in both collections, which makes this check exhaustive. Every eligible alphabet in the complete base range has an empty collection by depth 7. For example, `{1,2}` in base 4 exhausts its prefix collection at depth 6. The decimal alphabet `{5,6}` exhausts at depth 1, since every number of length `m` with these digits has `1/2 ≤ n/10^m < 2/3`, so its square starts with a digit at most 4.

To certify the bounded base-3 case, each prospective integer is split into a surviving prefix and suffix whose lengths sum to its full length. The suffix has already fixed the low square digits. The verifier squares each completed candidate and checks the remaining high digits. This gives a finite search over matching frontiers up to 60 digits even though neither ternary frontier exhausts there.

## Prior work and replay

A public problem discussion reports a calculator-based classification from base 5 to base 36, the decimal `{5,6}` prefix obstruction, and the proposed base-4 answer. The earlier catalog contribution certified a bounded search in bases 3 and 10. This contribution gives reproducible certificates for the base-4 result and the full base range through 4096, with an independent brute-force control for nearly one million small integers. The research literature on squares with restricted alphabets also studies the distinct problem in which only the **square** has restricted digits. [Problem discussion](https://www.reddit.com/r/askmath/comments/1g8ybqm/) · [Catalog computation](https://github.com/Okidoki9903/unsolved-science/pull/366) · [Squares with three digits](https://epub.uni-bayreuth.de/id/eprint/5938/)

```sh
python3 verify.py --write-nonzero-csv classifications.csv > actual.json
cmp results.json actual.json
shasum -a 256 classifications.csv
```

The CSV lists the complete zero-free solution sets in bases 4 through 4096 and excludes the powers with trailing zeros. It is generated from the certificates. Its expected SHA-256 is in the result JSON. The verifier raises an error if a two-digit alphabet in a base it claims to classify still has surviving frontiers after the certificate search limit. A shorter replay is available with `--max-base 36 --ternary-length 12`.
