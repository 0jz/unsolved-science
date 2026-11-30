# ARXM-30034: Hutník's open problem (FSTA 2014, Problem 9.2)

Contributor: **Jakeybakeypants**  
Formalization: **Lean 4.33.1**, **Mathlib v4.33.1**  
Assistance: **Claude Opus 5.5** (Antigravity)

## Result and scope

The catalogue entry is *The solution of Hutník's open problem* by M. Boczek and
M. Kaluszka (arXiv:1410.7261). It answers Problem 9.2 of R. Mesiar and
A. Stupňanová, *Open problems from the 12th International Conference on Fuzzy Set
Theory and Its Applications* (Fuzzy Sets and Systems 261 (2015) 112–123), posed by
O. Hutník at FSTA 2014:

> Characterize the class of semicopulas `S` for which
> `I(μ, f + a) = I(μ, f) + a`
> holds for every measurable space `(X, 𝒜)`, every capacity `μ` on `𝒜`, every
> `𝒜`-measurable `f : X → [0,1]` and every `a ∈ [0,1]` with `f + a ∈ [0,1]`,

where `I(μ, f) = sup_{t ∈ [0,1]} S(t, μ({f ≥ t}))` is the smallest
semicopula-based universal integral.

**Answer, fully formalized (both directions):** the class is exactly
`{S_L}`, where `S_L(x, y) = max(x + y - 1, 0)` is the Łukasiewicz t-norm.

* `S_L` is a semicopula and satisfies the translation identity for every
  measurable space, capacity, measurable `f` and admissible `a`.
* Conversely, every semicopula satisfying the identity equals `S_L` on `[0,1]²`.
  Already the two-point measurable spaces force this.

The main Lean theorems are `Hutnik.hutnik_characterization` (the `iff`) and
`Hutnik.hutnik_problem_solution` (the packaged answer).

## Theorem-to-Lean map

| Paper object / claim | Lean |
|---|---|
| semicopula `S : [0,1]² → [0,1]`: non-decreasing in each coordinate, neutral element 1, `S ≤ min` | `Hutnik.IsSemicopula` (only values on `[0,1]²` are constrained) |
| Łukasiewicz t-norm `S_L(a,b) = (a+b-1) ∨ 0` | `Hutnik.lukasiewicz` |
| capacity: non-decreasing on `𝒜`, `μ(∅)=0`, `μ(X)=1` | `Hutnik.IsCapacity` |
| `I(μ,f) = sup_{t∈[0,1]} S(t, μ{f ≥ t})` | `Hutnik.semicopulaIntegral` (real `⨆` over `Set.Icc 0 1`) |
| "`S` solves Problem 9.2" (all `(X,𝒜)`, `μ`, measurable `f ∈ [0,1]`, `a ∈ [0,1]`, `f+a ∈ [0,1]`) | `Hutnik.SolvesHutnik` |
| `S_L` is a semicopula | `Hutnik.lukasiewicz_isSemicopula` |
| `S_L` satisfies the identity (Halčinová–Hutník–Molnárová) | `Hutnik.lukasiewicz_translation` (any universe), `Hutnik.lukasiewicz_solves` |
| only `S_L` satisfies it (Boczek–Kaluszka) | `Hutnik.solves_imp_eq_lukasiewicz` |
| characterization | `Hutnik.hutnik_characterization` |
| final answer: class `= {S_L}` | `Hutnik.hutnik_problem_solution` |

## Proof outline

**Necessity.** Fix `c, b ∈ [0,1]` and put `a = 1 - c`. On the two-point space
`Bool` with every subset measurable, take `f(false) = 0`, `f(true) = c`, and the
capacity `μ(∅)=0`, `μ({true}) = b`, `μ({false}) = 0`, `μ(Bool) = 1`. Then
`μ{f ≥ t}` is `1` at `t = 0`, `b` on `(0, c]` and `0` above `c`. Monotonicity of
`S` gives `I(μ, f) = S(c, b)`. Similarly `I(μ, f + a) = max(1 - c, b)`. The
identity becomes `max(1 - c, b) = S(c, b) + 1 - c`, that is,
`S(c, b) = max(c + b - 1, 0)`. In this file the capacity property of `μ`, the
measurability of `f` and both suprema are proved, not assumed.

**Sufficiency.** Write `h(s) = μ{f ≥ s} ∈ [0,1]`. For `t ≤ a` the left-hand
integrand is `S_L(t, 1) = t ≤ a`. For `t > a` one has `{f + a ≥ t} = {f ≥ t - a}`
and `S_L(t, h(t-a)) ≤ S_L(t-a, h(t-a)) + a`. This gives `≤`. For `≥`, the term
`t = a` of the left-hand side equals `a`. If `S_L(s, h(s)) > 0` then
`{f ≥ s} ≠ ∅`, so `s + a ≤ 1`, and the term `t = s + a` gives
`S_L(s, h(s)) + a`.

The proof uses no approximation, numerical search, `sorry`, or extra axioms.

## Prior work and contribution classification

The mathematics is prior literature. Sufficiency is due to Halčinová, Hutník
and Molnárová (Fuzzy Sets and Systems, 2014/2015). Necessity, and hence the
characterization, is due to Boczek and Kaluszka (arXiv:1410.7261), the
catalogue's source paper. This submission is a **self-contained, machine-checked
Lean formalization of the complete answer to the stated open problem**, with
both directions proved. It **does not claim first mathematical discovery**.
Keyword searches of the checked Mathlib and formal-conjectures checkouts found
no matching formalization; this is not a claim of global formalization
priority. The maintainer decides classification and credit in light of this
attribution.

## Reproduce

```bash
cd formal
lake exe cache get
cd ..
python tools/lean_check.py --require-compile submissions/solutions/ARXM-30034/artifacts/jakeybakeypants-hutnik-lukasiewicz/HutnikProblem.lean
python tools/unsolved.py check submissions/solutions/ARXM-30034/jakeybakeypants-hutnik-lukasiewicz.json
```

The file ends with `#print axioms` for the main theorems. Each reports only
`propext`, `Classical.choice` and `Quot.sound`.

## References

- Catalogue source: M. Boczek, M. Kaluszka, *The solution of Hutník's open problem*, <https://arxiv.org/abs/1410.7261>
- Problem 9.2: R. Mesiar, A. Stupňanová, *Open problems from the 12th International Conference on Fuzzy Set Theory and Its Applications*, Fuzzy Sets and Systems 261 (2015) 112–123, <https://doi.org/10.1016/j.fss.2014.07.012>
- Sufficiency: J. Borzová-Molnárová, L. Halčinová, O. Hutník, *The smallest semicopula-based universal integrals I: properties and characterizations*, Fuzzy Sets and Systems (2015), <https://doi.org/10.1016/j.fss.2014.09.023>
- Catalogue: <https://unsolvedscience.org/data/shards/formal-sciences.json>
