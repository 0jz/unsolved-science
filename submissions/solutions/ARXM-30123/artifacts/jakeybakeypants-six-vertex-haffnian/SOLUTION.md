# ARXM-30123 · A six-vertex counterexample to the haffnian formula

Contributor **Jakeybakeypants**

Verification **Lean 4.36.0 and Std**

## Source and scope

Friedland's survey defines the perfect-matching polytope Ψ₂ₙ in §6
and asks whether the normalized complete-graph adjacency matrix
minimizes the weighted k-haffnian on Ψ₂ₙ for every 2 ≤ k ≤ n.
Equation (6.3) gives the proposed value and the equality condition.
For k = n, the weighted haffnian is the sum over perfect matchings
of the products of their edge weights. The certificate below gives
a strict counterexample at k = n = 3. [Friedland, §6, equation (6.3)](https://arxiv.org/pdf/1112.5632v2#page=10)

Friedland's survey and his earlier manuscript already report the
failure for large n. They credit S. Norin for the inference from
the family of Klee graphs of Cygan, Pilipczuk, and Škrekovski. This
submission supplies a kernel-checked certificate at the smallest
possible matrix order for a strict counterexample. It makes no
priority claim for the conjecture's disproof. [Earlier manuscript](https://arxiv.org/pdf/1102.2542v2#page=3) · [Klee graphs, Theorem 5.1](https://doi.org/10.46298/dmtcs.633)

## Certificate

Split the six vertices into two triples. Average the nine perfect
matchings with exactly one edge between the triples. Each choice of
the crossing edge leaves two vertices in each triple, which must
be paired internally. Each crossing edge therefore appears once in
the average and each internal edge appears three times. The averaged
matrix B lies in Ψ₆ by this explicit convex combination. Its weight
is 1/9 on crossing edges and 1/3 on internal edges.

A perfect matching crosses the split an odd number of times. There
are nine matchings with one crossing and six with three crossings.
Thus the weighted haffnian of B is

    9 × (1/9) × (1/3)² + 6 × (1/9)³ = 29/243.

The uniform matrix on six vertices gives 15 × (1/5)³ = 3/25.
The difference, uniform minus B, is exactly 4/6075.

For minimal order, k = n = 2 is the only smaller case in the
formula's stated k range. The three perfect matchings on four
vertices partition the edges. For a convex combination with
coefficients x, y, z ≥ 0 and x + y + z = 1, the opposite entries
in each matching are its coefficient. The haffnian is x² + y² + z²,
at least 1/3 by Cauchy–Schwarz, with equality at the uniform matrix.
This last minimality argument is mathematical context for the
six-vertex Lean certificate.

## Theorem-to-Lean map

| Claim | Declaration in `HaffnianCounterexample.lean` |
| --- | --- |
| Exactly 15 perfect matchings on the six vertices | `perfectMatchingCount` |
| Nine valid perfect matchings in the convex combination | `oneCrossingCount`, `oneCrossingCovers` |
| Integer incidence multiplicities give every matrix entry | `entryMultiplicity` |
| Exact weighted sums before dividing by the cubed denominators | `splitNumerator`, `uniformNumerator` |
| Exact rational difference | `rationalGap` |
| Explicit feasible witness and strict inequality | `counterexample` |

The finite enumerator selects three distinct edges from the canonical
list of all 15 undirected edges and keeps exactly the selections that
cover every vertex once. Lean checks the computation in its kernel.
On Lean 4.36.0, `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound` for the combined theorem.

From the repository root, run:

```sh
python3.12 tools/lean_check.py --require-compile submissions/solutions/ARXM-30123/artifacts/jakeybakeypants-six-vertex-haffnian/HaffnianCounterexample.lean
```
