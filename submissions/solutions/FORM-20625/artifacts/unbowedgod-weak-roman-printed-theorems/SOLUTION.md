# FORM-20625: status of the two weak Roman domination problems, and why the source's own answer cannot be used

Contribution type: spec audit, with a Lean certificate. Not a claim to have solved Problem 1 or Problem 2.

## The questions (verbatim)

Source: J. Amjadi, M. Chellali, S. M. Sheikholeslami, M. Soroudi, "On two open problems concerning weak Roman
domination in trees", Australas. J. Combin. 74(1) (2019), 61-73, https://ajc.maths.uq.edu.au/pdf/74/ajc_v74_p061.pdf
(open access, read in full). Section 1, p. 63, quoting Chellali, Haynes and Hedetniemi (Discrete Appl. Math. 178 (2014)):

> Problem 1. Characterize the trees T satisfying γr(T) = γr2(T).
> Problem 2. Characterize the trees T satisfying γr(T) = γR(T).

The abstract (p. 61) says the paper characterizes these trees, "answering two open problems posed by Chellali, Haynes
and Hedetniemi". Sections 3 and 4 are titled "Settlement of Problem 1" and "Settlement of Problem 2". The paper states
no further open problem.

## Defects in the catalog entry

1. **The entry is listed as open, but its source presents both problems as settled, and a later paper states
   corrected settlements.** A. Cabrera-Martínez and I. G. Yero, "Constructive characterizations concerning weak Roman
   domination in trees", Discrete Appl. Math. 284 (2020) 384-390, https://doi.org/10.1016/j.dam.2020.03.058 (open
   archive, read on the publisher page), write in Section 1: "It is necessary to remark that the characterizations from
   the Problems 2, 3 were already studied in the article [1], by making each of them in a direct way. However, such
   characterizations contain a few gaps in their proofs and thus, we correct them here." Their [1] is the catalog's
   source. They state that they prove Theorem 12 (γr(T) = γr2(T) iff T ∈ ℋ, order at least 3) and Theorem 13 (γr(T) =
   γR(T) iff T ∈ ℋ ∩ ℱ, with ℱ from another paper). They also say a different characterization for γr = γR was already
   presented by Zhu and Shao (Inform. Process. Lett. 138 (2018)), which I did not read.
2. **The printed theorems of the catalog's source are false, not only gappy.** Anyone who formalizes "the source's
   answer" would formalize a false statement. This is what the Lean file proves.

## What the Lean file proves (`WeakRomanAudit.lean`)

`theorem_3_7_as_printed_is_false`, `theorem_4_6_as_printed_is_false`: Theorem 3.7 (p. 67, "Let T be a tree of order
n ≥ 3. Then γr(T) = γr2(T) if and only if T ∈ 𝒯") and Theorem 4.6 (p. 71, same for γR and ℱ) are false as printed.

The witness is the path `P4`. Operation O4 (and T4) reads: "If x ∈ V(Ti) is not a support vertex and is adjacent to a
strong support vertex of Ti, then Ti+1 is obtained by adding a new vertex y attached by an edge xy." An end vertex of
`P3` meets this hypothesis, and the operation gives `P4`, where γr = 2 but γr2 = γR = 3. The source itself says on p. 67
that "2 = γr(P4) < γr2(P4) = 3".

The failure is not only about leaves in O4. Let `A` be the set of allowed operation numbers:

- `not_sufficiencyT_of_op2`: O2 alone is enough. `P3 → P5 → P7` by two uses of O2 at an end vertex in W³, and
  γr(P7) ≤ 3 < 4 ≤ γr2(P7). So Lemma 3.2 is false.
- `not_sufficiencyF_of_op2_op3`: T2 and T3 are enough. `P3 → G6 → G8 → G10` (T3 at the center, then T2 at two leaves in
  W⁵) gives a ten-vertex tree with γr ≤ 5 < 6 ≤ γR. So Lemma 4.2 or Lemma 4.3 is false.
- `theorem_3_7_without_op4_is_false`, `theorem_4_6_without_op4_is_false`: with O4/T4 removed completely, the "if"
  halves still fail, for both readings of Definition 2.6 (below).

Where the printed proofs break: Lemma 3.4 uses "Then g(z) = 2", which needs z to remain a strong support vertex after y
is attached, but if x was one of exactly two leaves of z, it does not. Lemma 3.2 claims that the restriction of g to Ti is a WRDF;
for `P7` with g = (0,1,0,1,0,1,0) the restriction to `P5` is (0,1,0,1,0), and v3 cannot be defended there.

## Definition-by-definition correspondence

| Source (page) | Lean |
| --- | --- |
| RDF, γR (62) | `IsRDF`, `gammaR` (f : V → ℕ with f ≤ 2; minimum weight as `sInf`) |
| 2rDF, γr2 (62) | `Is2rDF`, `gammaR2` (f : V → Finset (Fin 2), weight Σ card) |
| undefended vertex, WRDF, γr (62-63) | `Undefended`, `IsMove` (the function f′), `Defended`, `IsWRDF`, `gammaWR` |
| W¹ … W⁵, Definitions 2.5-2.9 (64-65) | `W1`, `W2 ex`, `W3`, `W4`, `W5` |
| leaf, support, strong support (62) | `IsLeaf` (∃! neighbor), `IsSupport`, `IsStrongSupport` (two distinct leaf neighbors) |
| adding a graph with an edge xy | `attach G H x y` on `V ⊕ W` |
| 𝒯 and O1-O5 (65) | `FamT false Set.univ`, constructors `base`, `op1` … `op5`, `iso` (trees are unlabeled) |
| ℱ and T1-T5 (69) | `FamF false Set.univ`, same |

Definition 2.6 says the function after the move "has no undefended vertex". `ex = false` is that printed text.
`ex = true` exempts v itself, which is how Lemma 3.3 uses it. The refutations hold for both. The symbols ≠ in Definitions
2.7 and 2.9 and ∩ in O3/T3 were read from the rendered PDF pages, since text extraction drops them.

## Numerical check

`check_trees.py` (networkx, numba) enumerates all trees of order 3 to 10 and compares each family with the set of trees
that have the equality. The printed 𝒯 and ℱ contain extra trees at orders 4 and 6 to 10. After forbidding O4/T4 at leaves and
exempting v in Definition 2.6, 𝒯 still has extra trees at orders 7, 9, 10 and ℱ at order 10. No tree with the equality is
missing from any family, so only the "if" halves fail in that range. The 2020 family ℋ agrees with {γr = γr2} at every
order from 3 to 10 (1, 1, 3, 3, 7, 11, 24, 45 trees). That is evidence, not a proof of the 2020 theorem. Theorem 13's ℱ
was not tested, because it comes from a paper I did not read.

## Prior art and searches (2026-11-30)

- OpenAlex citations of W3134101255: two works, the 2020 paper above and one on co-Roman domination.
- Web searches: the exact title; "characterization trees weak Roman domination number equal 2-rainbow domination number
  correction Amjadi Chellali Sheikholeslami Soroudi"; the 2020 title; arXiv title search "weak Roman domination".
- No erratum and no explicit counterexample found. The 2020 paper reports gaps in the proofs; in the text I read it does
  not say that the theorem statements are false and gives no counterexample. The finding that the 2019
  characterizations are defective belongs to that paper; only the explicit kernel-checked refutation is added here.
- Repository: no earlier submission or pull request mentions FORM-20625.

## Scope

Not covered: a proof of the 2020 characterization, a corrected version of 𝒯 or ℱ, and the "only if" halves.
