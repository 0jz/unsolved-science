# FORM-20149: formal proof of the maximal unicyclic and bicyclic graphs for the Sombor index

Contribution type: reduction (formalization of known work). Both problems were already answered in the literature, at
least twice. The catalog entry should not be listed as open.

## The questions (verbatim)

Source: K. C. Das, "Open problems on Sombor index of unicyclic and bicyclic graphs", Appl. Math. Comput. 473 (2024)
128647, https://doi.org/10.1016/j.amc.2024.128647. The full text is paywalled. I read the publisher's preview page
(https://www.sciencedirect.com/science/article/pii/S009630032400119X): abstract, complete introduction, and the section
snippets with the statements of Theorems 4 and 5. I did not read the proofs. From the introduction (formulas transcribed):

> Denote by S′p the graph obtained from star Sp be adding an edge. Denote by K′4 the graph obtained from K4 (the
> complete graph on 4 vertices) be deleting an edge. Let C′p,4 (see, Fig. 8) be the graph obtained by attaching p−4
> pendant edges to one vertex in K′4 of degree 3.
>
> Problem 1. [4] Characterize the unicyclic graphs for which SO(Γ) = (p−3)√(p²−2p+2) + 2√(p²−2p+5) + 2√2 = SO(S′p)?
>
> Problem 2. [4] Characterize the bicyclic graphs for which SO(Γ) = (p−4)√(p²−2p+2) + 2√(p²−2p+5) + √(p²−2p+10) + 2√13?
>
> We completely solve these problems Problem 1 in Section 2, and Problem 2 in Section 3.

Here [4] is R. Cruz and J. Rada, J. Math. Chem. (2021), doi 10.1007/s10910-021-01232-8 (not read). Das states that he proves
Theorem 4 and Theorem 5: for p > 4 the maximum is attained only by S′p, respectively C′p,4. The proof of Theorem 5 starts "For 5 ≤ p ≤ 9,
by Sage [16], one can easily check that the result holds."

## What the Lean file proves (`SomborCyclic.lean`)

```lean
theorem das_theorem_4 (G : SimpleGraph V) (hG : G.Connected)
    (hE : G.edgeFinset.card = Fintype.card V) (hp : 4 < Fintype.card V) :
    sombor G ≤ U1 (Fintype.card V) ∧
      (sombor G = U1 (Fintype.card V) ↔ Nonempty (G ≃g starPlusEdge (Fintype.card V)))

theorem das_theorem_5 (G : SimpleGraph V) (hG : G.Connected)
    (hE : G.edgeFinset.card = Fintype.card V + 1) (hp : 4 < Fintype.card V) :
    sombor G ≤ U2 (Fintype.card V) ∧
      (sombor G = U2 (Fintype.card V) ↔ Nonempty (G ≃g pendantK4e (Fintype.card V)))
```

In words: Theorems 4 and 5, for every order p > 4 and with uniqueness, so the sets asked for in Problems 1 and 2 are
exactly {S′p} and {C′p,4} up to isomorphism. No computer check of small orders is used. `unicyclic_attained` and
`bicyclic_attained` show that the hypotheses are satisfiable and the bounds sharp: on every vertex set of size p ≥ 3
(p ≥ 4) there is such a graph, isomorphic to S′p (C′p,4), with equality.

## Definition-by-definition correspondence

| Source | Lean |
| --- | --- |
| SO(Γ) = Σ over edges of √(d(u)² + d(v)²) | `sombor`: sum over `G.edgeFinset` with Mathlib's `G.degree`; `wt a b = √(a² + b²)` |
| unicyclic / bicyclic graph of order p | connected, with p / p + 1 edges, on a finite type with p elements (the preview does not define the terms; this is the standard meaning) |
| the two right-hand sides | `U1 p`, `U2 p`, the printed expressions |
| S′p | `starPlusEdge p` on `Fin p`: center 0 adjacent to all, plus the edge 12 |
| C′p,4 | `pendantK4e p` on `Fin p`: K4 minus the edge 23 on {0,1,2,3}, where 0 and 1 have degree 3; all other vertices pendant at 0 |
| Γ ≅ S′p | `Nonempty (G ≃g starPlusEdge p)` |

## Proof idea

Induction on the order. If some vertex is adjacent to all others, one (two) further edges remain, and the values are
computed: one graph in the unicyclic case, and in the bicyclic case two graphs, of which the one with disjoint extra edges
is strictly smaller. Otherwise all degrees are at most p − 2. If there is a leaf at a vertex of degree a, deleting it
lowers SO by at most √(a²+1) + a − 1, which is less than the difference of consecutive bounds. If there is no leaf, all degrees are at
least 2 and √(a²+b²) ≤ a + b − 1.17 gives a bound that is too small. I did not see this argument in the sources, but I
did not look for it, and no novelty is claimed.

## Prior art and searches (2026-11-30)

- Das 2024, as above.
- T. Réti, T. Došlić, A. Ali, "On the Sombor index of graphs", Contrib. Math. 3 (2021) 11-18,
  https://doi.org/10.47443/cm.2021.0006 (open PDF, read). Theorem 2.1 states: "If ν and n are fixed integers such that
  ν ∈ {1, 2, 3, 4} and n ≥ 3 + ⌈(ν+1)/2⌉ then among all connected ν-cyclic graphs of order n, only the graph Hn,ν has the
  maximum Sombor index" (so n ≥ 4 for ν = 1 and n ≥ 5 for ν = 2), where Hn,ν is the star plus ν edges between a fixed pendent vertex and ν others. Hn,1 is S′n
  and Hn,2 is C′n,4, so this states the answer to both problems three years before the source.
- K. C. Das, A. Ghalavand, A. R. Ashrafi, "On a conjecture about the Sombor index of graphs", arXiv:2103.17147, states
  that the corresponding conjecture "was proved for ν ≤ 5" in earlier works.
- Queries: the exact title; OpenAlex citations of W4392887018; OpenAlex title search "Sombor bicyclic"; "Cruz Rada Extremal
  values of the Sombor index ... open problem solved"; "Réti Došlić Ali On the Sombor index of graphs 2021 maximum". The
  results showed no formal proof; I did not search proof-assistant libraries beyond the installed Mathlib.
- Repository: no earlier submission or pull request mentions FORM-20149.

## Scope and what stays open

Nothing in the two stated problems stays open. The full text of Das's paper may contain further remarks I could not
read. The catalog entry should be marked as settled (Réti, Došlić and Ali 2021; Das 2024).
