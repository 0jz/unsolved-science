# Exact distances in the cubic norm-one binary BCH family

Let `n_s = 2^(2s) + 2^s + 1`. Consider the binary narrow-sense BCH code `C_s = C_(2,n_s,5,1)` with defining zeros `beta, beta^2, beta^3, beta^4` and their binary conjugates, where `beta` has order `n_s`. For `s = rt`, with `r in {7,9,11}` and 3 does not divide `t`, the exact parameters are `[n_s, n_s-6s, 5]`. At `s=6` the exact parameters are `[4161,4125,6]`.

Theorem 17 in §III-B of Wang, He, Yi and Zheng establishes distance five for `s >= 3` with `s = 2 or 4 (mod 6)`, or with `5 | s` and 15 does not divide `s`. Remark 19 gives distance six at `s=3` and distance seven at `s=1`. The seeds `6,7,9,11` lie outside those results. The older paper by Chen, Xie and Ding studies this length in §5, where Conjecture 5.3 concerns the code with designed distance three. The same length can be written as `(2^(3s)-1)/(2^s-1)`. The group of all `n_s`-th roots of unity is the norm-one subgroup of `GF(2^(3s))` over `GF(2^s)`. [Wang et al., §III-B](https://arxiv.org/pdf/2609.00532v2) · [Chen, Xie and Ding, §5](https://arxiv.org/html/2510.22259v1#S5)

## Dimension and lower bound

Set `q=2^s` and `n=q^2+q+1`. The defining exponent set is the union of the binary cyclotomic cosets of 1 and 3. The size of the coset of `i` is the order of 2 modulo `n/gcd(n,i)`. For `i in {1,3}`, this order divides `3s` since `n | 2^(3s)-1`. A proper order is at most `3s/2`. For `s >= 4`, `n/3 > 2^(3s/2)`, so such an order is too small. For `s=3`, `n=73 > 2^(3s/2)` and `gcd(3,n)=1`, so the same conclusion holds. Both cosets have size `3s`. They are distinct. For `0 <= j <= 2s`, the powers `2^j` are below `n` and differ from 3. For `j=2s+u` with `1 <= u < s`, the residue of `2^j` is `n-2^u(q+1) >= n-(q/2)(q+1) > 3`. The generator degree is therefore `6s`, giving dimension `n-6s`.

A word of weight `w <= 4` has distinct nonzero location values `x_i=beta^e_i`. The first `w` defining-root equations have matrix with entries `x_i^j`, `j=1,...,w`. Its determinant is a Vandermonde determinant times the product of the `x_i`, hence nonzero. The all-ones vector of word coefficients cannot satisfy these equations. This gives the BCH lower bound `d >= 5` directly.

## Exact finite certificates and infinite transfer

The hex numbers encode polynomials over `GF(2)` with bit `i` giving the coefficient of `X^i`. Each row gives the field modulus `f`, the element `beta` in `GF(2)[X]/(f)`, and the nonzero binary coordinate positions.

| s | n_s | Modulus | beta | Support |
|---:|---:|---|---|---|
| 6 | 4,161 | `0x40009` | `0x36df0` | `0, 57, 228, 1881, 1938, 3078` |
| 7 | 16,513 | `0x200005` | `0x2222` | `0, 709, 2490, 3949, 5540` |
| 9 | 262,657 | `0x8000027` | `0x218659e` | `0, 45725, 72851, 157458, 169699` |
| 11 | 4,196,353 | `0x20000004b` | `0x1a9c4ee1b` | `0, 562855, 1119402, 1434774, 2286801` |

`verify.py` certifies the irreducible moduli by Frobenius powers and polynomial gcds, the order `n_s` of `beta` by prime-factor checks, and the four zero syndromes by exact binary polynomial arithmetic. The three weight-five words attain the BCH lower bound.

If `s=rt` with 3 does not divide `t`, write `Q=2^r`. Modulo `n_r`, `Q^3=1` and `Q^2+Q+1=0`. Both residues `t = 1 or 2 (mod 3)` give `n_s=Q^(2t)+Q^t+1 = 0 (mod n_r)`, so `n_r | n_s`. The seed field embeds into the larger field because `3r | 3s`. If `beta_s` is the chosen length-`n_s` root, the image of the seed root equals `beta_s^(Mu)`, where `M=n_s/n_r` and `u` is a unit modulo `n_r`. Replace every seed exponent `e` by `Mue mod n_s`. The five positions remain distinct and evaluation at `beta_s^j` for `j=1,2,3,4` gives the same zero syndromes in the larger field. This gives the three infinite parameter classes claimed above.

At `s=6`, cyclically shift any hypothetical weight-five word to contain position zero. For each location `e` write `sigma(e)=(beta^e,beta^(3e))`. The other four positions would split into two pairs whose pair syndromes differ by `sigma(0)=(1,1)`. A complementary pair-syndrome hit with disjoint supports supplies such a word. If the pairs overlap, cancelling their common positions would yield a word of weight at most three, excluded by the BCH lower bound. For `s=6`, `check_s6.cpp` forms all 8,650,720 packed pair syndromes and finds zero complementary hits. The verified weight-six support therefore attains the exact distance.

The independent Python check uses a 2+3 split of a hypothetical weight-five support. Equality of syndromes up to cycling is characterized by two discrete-log residues. It enumerates pair and triple cyclic-gap orbits, and finds 2,080 pair signatures, 2,883,574 triple orbits, and zero hits. It verifies the weight-six support separately with its field log table.

## Reproduction

Run `python verify.py` and compare against `results.json`. To verify the finite exclusion at `s=6`, run `c++ -O3 -std=c++17 check_s6.cpp -o /tmp/check_bch_s6` and `/tmp/check_bch_s6`. The C++ output reproduces `result-s6.json` and uses roughly 70 MB for the syndrome table. Run `python exclude_five_orbits.py` for the independent exclusion. The optional `python check_seeds_sympy.py` independently verifies the weight-five seeds using SymPy 1.14. The result settles the stated parameter cases of the minimum-distance question in §III-B. The remaining parameter cases and the distinct high-rate existence question in §IV require separate arguments.
