# ARXM-30098: Formal Resolution of Extremal Euler Sombor Index Problems

Contributor: **Jakeybakeypants**  
Formalization: **Lean 4.33.1**, **Mathlib**  
Agent: **Antigravity**

## Result and scope

The catalogue entry (`ARXM-30098`) corresponds to Kinkar Chandra Das and Jayanta Bera, *Resolving Open Problems on the Euler Sombor Index* (`arXiv:2507.17246v1`), which builds on the three open problems introduced by Khanra and Das (*MATCH Commun. Math. Comput. Chem.* 94(2), 2025, 525–548):

1. **Remaining Open Problem 3 (Chemical Unicyclic Maximization, Section 3 of `2507.17246v1`):** Determine the exact maximum Euler Sombor index
   $$EUS(G) = \sum_{uv \in E(G)} \sqrt{d(u)^2 + d(v)^2 + d(u)d(v)}$$
   among all connected chemical unicyclic graphs (`Δ(G) ≤ 4`) of order `n ≥ 3`, characterize the equality conditions, and construct sharp extremal graphs for every order `n ≥ 3`.
2. **Theorems 2.3 and 2.5 & Lemma 2.6 (Minimum `EUS` by Order and Girth, Section 2 of `2507.17246v1`):** Prove strict edge-addition and subgraph monotonicity (`Lemma 2.6`), prove the sharp lower bound `minGirthBound n g` for all connected unicyclic graphs (`Theorem 2.3`) and all connected non-acyclic graphs (`Theorem 2.5`) of order `n ≥ 3` and girth `g` (`3 ≤ g ≤ n`), and prove that equality holds if and only if `G ≃g C_{n,g}` (`lollipopCycle n g`).
3. **Formal Specification Audit of Theorems 2.5 and 2.9 (`2507.17246v1`):** Supply constructive Lean 4 counterexample theorems pinpointing two specification omissions/defects in the preprint statements of Theorem 2.5 and Theorem 2.9.

All theorems are proved in [EulerSombor.lean](artifacts/jakeybakeypants-euler-sombor/EulerSombor.lean) with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`**, relying only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Theorem map (`EulerSombor`)

| Paper result / contribution | Lean declaration | Description |
|---|---|---|
| Definition & symmetries | `eusWeight`, `edgeWeight`, `eus`, `sum_edge_add_eq_sum_degree_mul`, `Iso.eus_eq` | Core definition, handshaking potential identity, and isomorphism invariance |
| Lemma 2.6 (`2507.17246v1`) | `eus_le_of_le`, `eus_lt_of_lt`, `eus_eq_iff_eq_of_le`, `eus_lt_add_edge` | Spanning-subgraph and edge-addition monotonicity |
| **Open Problem 3 — Upper bound** | `chemUnicyclicMaxBound`, `eus_le_chemUnicyclicMaxBound` | Sharp upper bound for all connected chemical unicyclic graphs of order `n ≥ 3` |
| **Open Problem 3 — Equality characterization** | `eus_eq_chemUnicyclicMaxBound_iff_of_seven_le` | Necessary and sufficient edge/degree characterization for all `n ≥ 7`, `n ≠ 8` |
| **Open Problem 3 — Sharpness** | `attachLeaves`, `exists_chemUnicyclic_eq_maxBound` | Explicit connected chemical unicyclic graph on `Fin n` attaining `chemUnicyclicMaxBound n` for every `n ≥ 3` |
| Theorem 2.3 (`2507.17246v1`) | `lollipopCycle`, `minGirthBound`, `lollipopCycle_eus`, `eus_ge_minGirthBound_of_unicyclic` | Sharp minimum `EUS` bound and `G ≃g lollipopCycle n g` characterization for unicyclic graphs |
| Theorem 2.5 (`2507.17246v1`) | `eus_ge_minGirthBound_of_connected` | Extension to all connected non-acyclic graphs (`G.Connected`) with `G ≃g lollipopCycle n g` equality iff |
| Theorem 2.5 Erratum Witness | `theorem_2_5_requires_connected` | Non-connected graph `C_3 ⊔ K_1 ⊔ K_1` on `Fin 5` with girth `3` and `EUS = 6√3 < 3√19 + 2√3 + √7` |
| Theorem 2.9 Erratum Witnesses | `theorem_2_9_attach_n_sub_two_pendant_count`, `theorem_2_9_counterexample_n4_p2` | Attaching `n - 2` leaves to `K_2` yields `n - 1` leaves; at `n = 4, p = 2`, every graph with `2` leaves has `EUS < 3√13` |

---

## Proof summary

### 1. Chemical unicyclic maximization (Open Problem 3)

For a connected chemical unicyclic graph `G` of order `n ≥ 3`, vertex degrees lie in `{1, 2, 3, 4}` with `n₁ + n₂ + n₃ + n₄ = n` and `n₂ + 2 n₃ + 3 n₄ = n`. Defining the potential `wPot`:

- `wPot 1 = √21 − 2√3`
- `wPot 2 = √28 − 2√3`
- `wPot 3 = √37 − 2√3`
- `wPot 4 = 2√3`

we prove `eusWeight i j ≤ wPot i + wPot j` for all `1 ≤ i, j ≤ 4`, with equality if and only if `i = 4 ∨ j = 4`. Summing via the weighted handshaking identity (`sum_edge_add_eq_sum_degree_mul`) yields the master potential bound:

$$EUS(G) \le \frac{4\sqrt{3} + 2\sqrt{21}}{3}\, n - \delta_2\, n_2 - \delta_3\, n_3,$$

where `δ₂, δ₃ > 0` satisfy `δ₂ < 2 δ₃` and `δ₃ < 2 δ₂`. Together with the non-leaf cardinality lower bound `#{v | 2 ≤ deg v} ≥ 3` (`three_le_card_nonleaves`) and exact small-core evaluation `eus_of_card_nonleaves_eq_three` (covering `n ∈ {3, 4, 5, 6, 8}` where a `3`-vertex `C_3` core blocks the asymptotic `(n₂, n₃)` optimal split), this gives `chemUnicyclicMaxBound n`:

- `n = 3`: `6√3`
- `n = 4`: `2√19 + √13 + 2√3`
- `n = 5`: `2√28 + 2√21 + 2√3`
- `n = 6`: `√37 + √28 + 2√21 + √19 + √13`
- `n = 8`: `4√3 + 2√37 + √13 + 4√21`
- `n ≥ 7, n ≠ 8, n ≡ 0 (mod 3)`: `(n/3)(4√3 + 2√21)`
- `n ≥ 7, n ≠ 8, n ≡ 1 (mod 3)`: `(n/3 - 1)(4√3) + 2√28 + 2(n/3)√21`
- `n ≥ 7, n ≠ 8, n ≡ 2 (mod 3)`: `(n/3 - 2)(4√3) + 3√37 + (2(n/3) + 1)√21`

Explicit leaf-attached cycle constructions (`attachLeaves` in `exists_chemUnicyclic_eq_maxBound`) verify attainability for every `n ≥ 3`.

### 2. Girth-constrained minimization (Theorems 2.3 and 2.5)

For `3 ≤ g ≤ n`, `lollipopCycle n g` (`pathGraph n ⊔ edge 0 (g - 1)`) realizes `C_{n, g}` (`C_n` for `g = n`, `C_{n, n-1}` for `g = n - 1`, and a `g`-cycle with attached `P_{n - g + 1}` for `g ≤ n - 2`). Using an auxiliary leaf potential `leafWeight`:

- `7/100` on degree-1 vertices adjacent to a degree-3 vertex,
- `9/25` on degree-1 vertices adjacent to a vertex of degree `≥ 4`,

strong induction on `n` (peeling a degree-1 vertex `u` when `g < n`) proves `(eus G - leafPot G) - (eus H - leafPot H) ≥ 2√3` cleanly via conjugate square-root bounds (`eusWeight_two_sub_one_gt_half`), treating `g = n`, `g = n - 1`, and `g = n - 2` explicitly via graph isomorphisms (`iso_lollipopCycle_of_base_tail`). For general connected non-acyclic `G`, `exists_unicyclic_le_of_connected` extracts a spanning tree extending a shortest cycle minus one edge and restores that edge to obtain a unicyclic spanning subgraph `H ≤ G` with `H.girth = G.girth`, concluding Theorem 2.5 via Lemma 2.6 (`eus_le_of_le`, `eus_eq_iff_eq_of_le`).

### 3. Specification notes on `arXiv:2507.17246v1`

- **Theorem 2.5 requires `G.Connected`:** The display statement of Theorem 2.5 in `arXiv:2507.17246v1` omits the connectivity hypothesis (though the proof invokes spanning-tree reduction, which assumes connectivity). `theorem_2_5_requires_connected` exhibits `C_3 ⊔ K_1 ⊔ K_1` on `Fin 5` (`G.girth = 3`, `EUS = 6√3 < 3√19 + 2√3 + √7`).
- **Theorem 2.9 (`p = n - 2` defect):** For `p = n - 2` (`n ≥ 3`), Section 2 defines `K_{n,p}` by attaching `p` pendant vertices to a single vertex of `K_{n-p} = K_2`, which creates `n - 1` pendant vertices (`theorem_2_9_attach_n_sub_two_pendant_count`). Consequently, at `(n = 4, p = 2)`, every order-4 graph with `2` pendant vertices satisfies `EUS < 3√13` (`theorem_2_9_counterexample_n4_p2`).

---

## Prior work and contribution classification

- **Khanra & Das (2025)** introduced the Euler Sombor index for trees/unicyclic/chemical graphs and posed Open Problems 1–3 (*MATCH Commun. Math. Comput. Chem.* 94(2), 525–548, DOI `10.46793/match.94-2.525K`).
- **Das & Bera (`arXiv:2507.17246v1`, 2025)** resolved Problems 1 and 2 (Theorems 2.3, 2.5, and 2.9) while leaving the maximization of chemical unicyclic graphs (Problem 3) open in Section 3.
- **Ahmad & Das (2026)** independently resolved the chemical unicyclic maximization problem mathematically (*Proof of an open problem on the maximization of the Euler–Sombor index in chemical unicyclic graphs*, *Chaos, Solitons & Fractals* 203, 117720, DOI `10.1016/j.chaos.2025.117720`).

This submission supplies a **complete, self-contained, zero-`sorry` Lean 4 formalization** covering Open Problem 3 (upper bound, equality characterization for `n ≥ 7, n ≠ 8`, and explicit sharpness constructions for every `n ≥ 3`), Lemma 2.6, Theorems 2.3 and 2.5 with full graph-isomorphism equality characterization, and verified formal errata witnesses for Theorems 2.5 and 2.9. It **does not claim first mathematical discovery** of the underlying extremal bounds or chemical unicyclic maximization.

---

## Reproduce

From the Unsolved Science repository (checked on Lean 4.33.1 + Mathlib, compatible with the repository's Lean 4.36.0 `formal/` setup):

```bash
python tools/lean_check.py --static-only submissions/solutions/ARXM-30098/artifacts/jakeybakeypants-euler-sombor/EulerSombor.lean
python tools/unsolved.py check submissions/solutions/ARXM-30098/jakeybakeypants-euler-sombor.json
```

For full compilation and axiom auditing inside a built Mathlib environment:

```bash
lake env lean submissions/solutions/ARXM-30098/artifacts/jakeybakeypants-euler-sombor/EulerSombor.lean
```

## References

- Preprint (`ARXM-30098` source): <https://arxiv.org/abs/2507.17246v1>
- Khanra & Das (2025): <https://doi.org/10.46793/match.94-2.525K>
- Ahmad & Das (2026): <https://doi.org/10.1016/j.chaos.2025.117720>
