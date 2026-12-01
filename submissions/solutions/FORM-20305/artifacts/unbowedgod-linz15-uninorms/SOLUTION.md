# Problem 15 of the Linz2000 closing session, for every uninorm and every continuous t-conorm

Catalog entry: FORM-20305, L. Stout, *Open problems from the Linz2000 closing session*, Fuzzy Sets and Systems
138(1) (2003) 83-84, doi:10.1016/S0165-0114(02)00569-9.

Type: **reduction**. The source is a list of problems and only Problem 15 is treated, for continuous `S`. The
two-page source is paywalled and was **not read**; Problem 15 is taken from the quotation below.

## The question

D. Ruiz-Aguilera, *Contribució a l'estudi de les uninormes en el marc de les equacions funcionals. Aplicacions a la
morfologia matemàtica* (PhD thesis, Universitat de les Illes Balears, 2007), pp. 25-26, quotes it in Catalan from
Stout's paper, reference [94] there:

> "15. (Viceník, citat per Klement) Una uninorma U : [0, 1]² → [0, 1] és commutativa, associativa, creixent i té un
> element neutre a ]0, 1[.
> (a) Caracteritzeu totes les uninormes distributives sobre una t-conorma donada (contínua) S. És a dir,
> U(x, S(y, z)) = S(U(x, y), U(x, z)) per a tots x, y, z de [0, 1].
> (b) El mateix per la distributivitat condicional, on la distributivitat és requerida sempre que S(y, z) < 1."

Translation: "A uninorm is commutative, associative, increasing and has a neutral element in ]0,1[. (a) Characterize
all uninorms that are distributive over a given (continuous) t-conorm S. That is, U(x,S(y,z)) = S(U(x,y),U(x,z)) for
all x, y, z in [0,1]. (b) The same for conditional distributivity, where distributivity is required whenever
S(y,z) < 1." W. Zong and Y. Su (FSS 433, 2022, introduction) describe it in English as: "Characterize all
(conditionally) distributive uninorms over a given (continuous) t-conorm".

## What is proved (Lean 4, `Linz15.lean`)

Let `S` be a continuous t-conorm and `U` **any** uninorm with neutral element `e` in `]0,1[`. No continuity, no
internality and no class membership of `U` is assumed. Write `n·x = S(x, …, x)` (`n` copies).

1. `equivalence`: (b) holds ⇔ (a) holds ⇔ `U(x, n·e) = n·x` for all `x` and all `n ≥ 1`.
   Conditional distributivity and distributivity coincide for every uninorm, and both reduce to a one-variable condition.
2. `characterization`: (a), equivalently (b), holds ⇔ either `S = max`, or
   * `S` is an ordinal sum of **strict** t-conorms on disjoint intervals `]aᵢ,bᵢ[`, with inverse generators
     `gᵢ : ]0,∞[ → ]aᵢ,bᵢ[` (`S(gᵢ(u), gᵢ(v)) = gᵢ(u+v)`, and `S = max` elsewhere),
   * `e = g_{i₀}(c)` lies in one of the summands, and
   * `U` acts from that summand by dilations: `U(gᵢ(u), g_{i₀}(v)) = gᵢ(uv/c)` for every `i`, and
     `U(x, g_{i₀}(v)) = x` for every `x` outside the open summands.

   There is no further condition on `U` beyond being a uninorm.
3. `exists_iff`: for a continuous `S` and `e` in `]0,1[`, a (conditionally) distributive uninorm with neutral element
   `e` exists ⇔ `S = max`, or `e` is not idempotent for `S` and `S` has no nilpotent elements. In the second case
   `exists_leftContinuous` gives a left-continuous one.
4. `two_summands`: for the ordinal sum of two probabilistic sums on `[0,1/2]` and `[1/2,1]`, there are left-continuous
   distributive uninorms with `e = 1/4` and with `e = 3/4`. So `S` may have several summands.

The ordinal sum representation that is needed (continuous t-conorms without nilpotent elements; Mostert-Shields, Ling)
is proved in the file (`exists_strictOrdinalSum`), so no representation theorem is assumed.

Item 4 contradicts Lemma 1 of D. Jočić, *Conditionally distributive real semirings* (SISY 2004), as stated there: "Let U
be a left-continuous uninorm with neutral element e∈(0,1) and let S be a continuous t-conorm for which e is not an
idempotent element. If the pair (U,S) satisfies the condition (CD), then |A|=1", where A indexes the summands of S. Its
proof uses "the continuous function U(x,e_α)", but a left-continuous uninorm need not be continuous there.

## Definitions against the source

| Lean | Source |
|---|---|
| `I` | Mathlib's `unitInterval`, the closed interval `[0,1]` of the reals |
| `IsUninorm U e` | commutative, associative, increasing, `U(x,e) = x`, `0 < e < 1`. Increasing in one variable plus commutativity gives both |
| `IsTConorm S` | commutative, associative, increasing, neutral element `0` |
| `Continuous fun p => S p.1 p.2` | `S` continuous on `[0,1]²` |
| `Distrib U S` | the equation in (a) |
| `CondDistrib U S` | the equation in (b), required when `S(y,z) < 1` |
| `mul S n x` | `n·x`, with `0·x = 0` |
| `StrictOrdinalSum S a b g` | the ordinal sum of strict t-conorms described in 2 |
| `Fixed a b x` | `x` is in no open summand |
| `Explicit U a b g i₀ c` | the dilation formulas in 2 |
| `NoNilpotent S` | if `n·x` is idempotent for some `n ≥ 1`, then `x` is idempotent |
| `LeftContinuous U` | `U(x,·)` is left-continuous for every `x` (by commutativity, in both variables) |

## Proof

*(b) ⇒ criterion.* If `m·y < 1` then `U(x, m·y) = m·U(x,y)`, by induction on (b). It remains to see that no multiple of
`e` reaches `1`. Suppose `N·e = 1`. Take dyadic roots `r_k` (`2^k·r_k = e`), which exist by continuity. Since
`S(e, r_j) → e < 1`, for large `k` the least `M` with `M·r_k = 1` satisfies `M > 2^k + 4`. Put `a = (M-2)·r_k` and
`a' = (M-1)·r_k`, both below `1`. Then `U(a,a) = (M-2)²·U(r_k,r_k) ≥ M2^k·U(r_k,r_k) = M·r_k = 1`, and likewise
`U(a',a') = 1`. For a small root `p`, associativity gives `U(p,1) = U(U(p,a),a) = (M-2)²·t` and `U(p,1) = (M-1)²·t`,
where `t = U(U(p,r_k),r_k)` and `4^k·t = p`, with all multiples involved at most `e`. So `v = (M-2)²·t` absorbs `t`,
hence all multiples of `t`, one of which is `1`; but `v < 1`.

*Criterion ⇒ (a).* For all `x, y` and `m ≥ 1`, `U(x, m·y) = U(x, U(y, m·e)) = U(U(x,y), m·e) = m·U(x,y)`. With
`y_k = U(y, r_k)` and `w_k = U(U(x,y), r_k)` one gets `2^k·y_k = y` and `U(x, m·y_k) = m·w_k`. Let `y ≤ z`. If `z < m·y`
for some `m`, choose `m·y_k ≤ z ≤ (m+1)·y_k`; both sides of (a) lie between `(2^k+m)·w_k` and `(2^k+m+1)·w_k`, and
`S(v, w_k) → v` because the limit of the successive halves `w_k` is idempotent. If `m·y ≤ z` for every `m`, then `z`
absorbs `y` and `U(x,z)` absorbs `U(x,y)`.

*Structure.* If `n·x` is idempotent, then `n·h = (n+1)·h` for `h = U(x, r_n)`, so `x = 2^n·h = n·h` is idempotent.
If `e` is idempotent then `x = U(x, S(e,e)) = S(x,x)` for all `x`, so `S = max`. Otherwise the ordinal sum representation
applies, the criterion gives the dilation formula at rational multiples of `c`, and monotonicity gives it everywhere.

*Existence.* Let `]a,b[` be the summand of `e`, and `⌈x⌉` the least idempotent above `x`. Let `U` act by dilations from
`]a,b[`, and put `U = 0` on `[0,a]²`, `U(x,y) = ⌈x⌉` for `x ≤ a`, `y ≥ b`, `U(x,b) = ⌈x⌉` for `x ≥ b`, `U(x,y) = 1` for
`x, y > b`, symmetrically. This is a left-continuous uninorm, and it is distributive by item 2.

Numerical check done before the Lean proof of existence, in exact rational arithmetic: three strict summands with
idempotents `0, 1/3, 2/3, 1` and generator `u ↦ u/(1+u)` rescaled to each; grid of 22 points (the 4 idempotents and, in
each summand, generator values `1/7, 1/2, 1, 3/2, 5, 40`); `e` in each summand with `c = 1` and `c = 3/2`. Commutativity,
associativity, monotonicity, neutrality and distributivity hold for all triples of grid points.

## Prior art and searches

* D. Ruiz, J. Torrens, IEEE Trans. Fuzzy Syst. 14 (2006) 180-190, states that it solves the problem "for the most usual
  known classes of uninorms" and that the two kinds of distributivity are equivalent "for these cases". The thesis gives
  the classes (Theorem 3.2.18: idempotent, `U_max`, `U_min`, representable, continuous in `]0,1[²`; equivalence in
  Theorem 3.2.19), and on p. 160 lists further classes as future work. Lemma 3.2.1 there (`S(e,e) = e` forces `S = max`)
  is `idem_iff_max` here.
* D. Jočić (SISY 2004) states a characterization for left-continuous uninorms; see item 4 above. It uses a theorem of
  E. P. Klement, R. Mesiar, E. Pap (IJUFKS 8, 2000, 701-717), which was not read.
* G. Li, H.-W. Liu, FSS 287 (2016) 154-171 and the correcting note FSS 334 (2018) 126-131, state that they characterize the
  case of continuous underlying operators, where `S` is "either maximum operator or an ordinal sum with only one
  summand", which is strict. If so, the uninorms in item 4 above do not have continuous underlying operators.
* W. Li, F. Qin, IEEE TFS 28 (2020); Y. Su, W. Zong, J. Wu, IEEE TFS 29 (2021); W. Zong, Y. Su, FSS 433 (2022); W. Zong,
  Y. Su, H.-W. Liu, Semigroup Forum 109 (2024): abstracts or previews only. They treat named classes, uninorms locally
  internal on the boundary, or continuous underlying operators. The FSS 2022 preview says "in all cases" the two notions
  are equivalent; that sentence is about the works it lists.
* C. Y. Wang, P. Wang, B. Zhang, FSS 462 (2023), and A. Xie, Z. Chen, Q. Yang, FSS 467 (2023), fix the first uninorm in a
  named class and vary the second. B. Zhang, L. Wan, C. Y. Wang, IJFS 20 (2023): noncontinuous t-conorms, uninorms locally
  internal on the boundary.
* W. Zong, Y. Su, H.-W. Liu, arXiv:2410.18120, "without any assumption" for two proper uninorms: the structure is
  expressed through a uninorm that "is distributive over S₂", a t-conorm, which is the question here.

Searches (30 November 2026): web searches for the problem with "arbitrary uninorm", "without continuity", "noncontinuous
underlying", "general uninorm"; a paper-index search for uninorm distributivity; titles of the OpenAlex lists of works
from 2016 on that cite Stout 2003 (7), Ruiz-Torrens 2006 (94) and Liu 2015 (54). No earlier result for arbitrary uninorms
was found. Most of these papers are paywalled, so their full texts were not checked. Nothing in this repository treats it.

## What stays open

* All the other problems of Stout's list.
* Problem 15 for noncontinuous `S` (the word "continuous" is in parentheses in the question).
* An explicit list of all solutions. Away from the summand of `e`, a solution is any commutative, associative, increasing
  completion. For `S = max` this is every uninorm, so a more explicit list would need a classification of uninorms.
