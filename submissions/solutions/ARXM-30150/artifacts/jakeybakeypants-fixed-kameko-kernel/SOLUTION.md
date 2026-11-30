# ARXM-30150 — the fixed Kameko kernel in degree 47

## Source and exact statement

Phúc, On Peterson's open problem and representations of the general linear
groups, arXiv:1907.08768v16 (3 December 2021), printed pp. 6–7 and 9,
explicitly leaves the following calculation for the family 13·2^t−5, t≥2.
Let P = F₂[x₁,…,x₅], graded with |xᵢ|=1, with its usual unstable action of
the classical mod-2 Steenrod algebra A. Write Q_n=P_n/(A⁺P)_n and let
G=GL₅(F₂) act by linear substitution. The Kameko map K:Q_47→Q_21 is
induced by the monomial map taking x^a to x^((a−1)/2) if all five entries
of a are odd, and to zero otherwise. Determine (ker K)^G.

[Phúc, arXiv v16, pp. 6–7](https://arxiv.org/pdf/1907.08768v16#page=7) · [Published article](https://doi.org/10.4134/JKMS.j200219)

## Result

The fixed space in degree 47 has dimension 1, and (ker K)^G=0.
Thus K restricts to an isomorphism Q_47^G→Q_21^G.

## Exact reduction

For e in {21,47}, use every weak composition of e into five parts as the
monomial basis of P_e. A Steenrod square column indexed by (s,a), with
s>0 and a a weak composition of e−s, is

  Sq^s(x^a) = ∑_(|b|=s) [∏_i binom(a_i,b_i) mod 2] x^(a+b).

Over F₂, (1+z)^a is the product of 1+z^(2^j) for the set bits j of a.
Consequently b_i is permitted exactly when it is a bitwise submask of a_i.
Distinct b give distinct target monomials. A square with 2s>e is zero
on P_(e−s), since each allowed b_i is at most a_i.

It suffices to take s=1,2,4,8,… because these squares generate A. One can
see this from the Adem relation. For a non-power m, let p be the largest
power of 2 dividing m and b=m−p. The coefficient of Sq^m in Sq^p Sq^b
is binom(b−1,p)=1 mod 2 since 2p divides b. All the other operations on
the right have the form Sq^(m−j)Sq^j, 0<j≤p/2, with both indices smaller
than m. Induction proves generation, so every word of positive degree
acts through an outer power-of-two square.

## Computing Q_21, Q_22 and Q_23

Construct the Cartan columns in each degree and eliminate over F₂.
A pivot at row i has coefficient 1 there and is supported in rows ≤i.
Distinct pivots give a basis for the hit span and standard vectors at
free rows give a basis for the quotient. To compute monomial normal
forms, process rows in increasing order. The normal form of a free row
is its new basis vector. The normal form of a pivot row is the sum of
the normal forms of the smaller rows in the pivot column.

## Exact reduction of the degree-47 hit matrix

For each subset I of {1,…,5}, write x_I = ∏_(i∈I) x_i. Any degree-47
monomial has a unique expression x_I y² with |I|=1, 3, or 5. The
corresponding degrees of y are 23, 22, and 21. Denote by V_I the span
of those monomials for each fixed I. For an arbitrary source x_I y²,
Cartan and the Frobenius identity expand Sq^s(x_I y²) as the sum of

  x_(I\J) (x_J Sq^((s−|J|)/2)(y))²

over J⊆I with |J|≤s and |J|≡s mod 2. The notation I\J denotes set
difference. In particular, each term's odd support is exactly I\J.

1. For |I|=1, the even squares Sq^(2q), q=1,2,4,8, on sources of
   the form x_I y² have J=∅ only. They give precisely a copy of
   the full hit space H_23 in each of the five one-odd sectors.
   Modulo these columns the one-odd sector is Q_23^5.
   The sources x_i x_j y² with i<j and |y|=22 contribute the
   Sq¹ columns given by x_j(x_i y)² + x_i(x_j y)². Their rank
   in Q_23^5 is 6,225, its full dimension. Every one-odd monomial
   therefore belongs to H_47. The verifier checks this rank before
   discarding any such terms.

2. For |I|=3, even-square columns project to x_I(Sq^q y)² modulo
   the one-odd sector. The other possible terms have |J|=2 and
   vanish by step 1. These columns impose exactly a copy of H_22 in
   each of the ten three-odd sectors. The partial quotient is
   Q_22^10 ⊕ P_21. The last summand is the full polynomial space
   for the five-odd sector.

3. The only remaining nonzero projected generator columns come
   from even squares on five-odd sources, and Sq¹ on four-odd
   sources. In the first case, for s=2q, the J=∅ term contributes
   Sq^q(y) to P_21 and each pair J contributes x_J Sq^(q−1)(y)
   to the Q_22 copy indexed by I\J. The terms with |J|=4 vanish
   in the one-odd sector. In the second case, for each j∈I the
   Sq¹ term contributes x_j y to the Q_22 copy indexed by I\{j}.
   The other Sq¹ sources have zero or two odd exponents and give
   zero in the partial quotient.

These steps first quotient by explicit subspaces of the true hit
span, then impose every remaining generator column. Columns coupling
the three-odd and five-odd sectors stay intact. This gives the full
cohit space, with a basis given by the free rows of the reduced
matrix. Each free row has a specified monomial representative.

For each degree, use the linear substitution generators c (the five-cycle
on variables), a (swap x₁,x₂), and u (replace x₁ by x₁+x₂). The cycle and
swap generate every permutation by conjugation and adjacent swaps. Such
permutations conjugate u to every elementary transvection. Row reduction
over F₂ expresses every invertible five-by-five matrix using row swaps and
transvections, since the only nonzero scalar is 1. These three maps
therefore generate G. They preserve H_e by naturality, which here follows
also from Cartan and the fact that any linear form ℓ satisfies
Sq¹(ℓ)=ℓ² and Sq^i(ℓ)=0 for i>1.

Let D_e:Q_e→Q_e³ send v to ((c+1)v,(a+1)v,(u+1)v).
Its matrix is computed on surviving monomials, by applying and reducing
the three differences. For the transvection, every nonzero submask
s of the exponent of x₁ contributes one term, transferring s from x₁
to x₂. Its zero submask term cancels the identity.

The map K descends through the hit quotient. A Cartan term with every
output exponent odd must have every source exponent odd and every
increment even. In that case the upper binomial bits are exactly those
of the halved exponent and increment in K Sq^(2i)=Sq^i K. Odd squares
are sent to zero. K commutes with the permutations, and with u because
for two odd exponents only even transfers preserve both odd, while a
pair with an even exponent cannot produce an all-odd term. The coefficients
on the surviving terms agree after halving. Compute K by reducing its
monomial image in the degree-21 quotient.

Finally, F_e=(Q_e)^G is ker D_e, and (ker K)^G is exactly ker(D_47,K).
The verifier constructs both matrices and computes their ranks
independently with binary column elimination.

## Exact ranks

```text
  dim Q_21, dim Q_22, dim Q_23          840, 965, 1245
  rank D_21                                   839
  one-odd residual rank               6225 of 6225
  partial ambient dimension, degree 47       22300
  remaining hit rank, degree 47              20406
  dim Q_47                                    1894
  rank D_47                                   1893
  rank (D_47,K)                               1894
```

Rank–nullity gives dim ker D_47=1 and ker(D_47,K)=0. It also gives
dim ker D_21=1, so the restriction of K is an isomorphism. The
optional representative output gives a polynomial for the nonzero
class and directly checks its three action differences and its
nonzero Kameko image.

## Singer transfer consequence for the family in v16

Put n_t=13·2^t−5. For t≥3 we have µ(n_t)=5, as used in v16.
For example, if 0≤u<5 and c=5−u then the binary digit sum of n_t+u
is 2+t−α(c−1)>u, while α(n_t+5)=3. Kameko's isomorphism theorem
therefore identifies Q_(n_t) with Q_47 as G-modules for all t≥2.
Thus the fifth transfer domain is one-dimensional in each such
degree. The target Ext^{5,13·2^t} is one-dimensional, with generator
h_(t+1) f_(t−1). The rank-one transfer detects the first factor,
and the fourth transfer detects the second. Multiplicativity of
the total transfer then gives a nonzero map between these two
one-dimensional spaces. Thus Tr_5 is an isomorphism in bidegree
(5,13·2^t) for every t≥2. The transfer and Ext inputs appear in v16,
printed pp. 6–7. See also the primary sources below.

Lin and Chen compute the relevant Ext groups. Nam proves that the fourth transfer detects the family containing the second factor. [Lin](https://doi.org/10.1016/j.topol.2007.11.003) · [Chen](https://doi.org/10.1016/j.topol.2011.01.002) · [Nam, p. 1828](https://www.numdam.org/item/10.5802/aif.2399.pdf)

## Reproduction on the Mac

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic verify.cpp -o verify
./verify --witness
./verify --lex
```

The second invocation uses exponent lexicographic order instead of
the binary-weight-first order for the lower-degree quotient bases.
All ranks are recomputed by integer operations over F₂. The program
accepts the claimed ranks only after recomputation and prints PASS.

## Related computations

Later exact cohit calculations treat other degree families. For context, Phúc computes a degree-49 fixed space in the family 27·2ᵈ−5. The verifier here computes the degree-47 fixed kernel specified above. [Phúc, arXiv:2607.20566](https://arxiv.org/abs/2607.20566)
