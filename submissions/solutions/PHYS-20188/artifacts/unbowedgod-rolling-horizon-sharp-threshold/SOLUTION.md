# PHYS-20188: the structural hypothesis (2) for the rolling-horizon control cannot be weakened

**Type: reduction.** This answers part of question (A) for one class of structural conditions. Questions (A) and (B) of the source are open-ended and stay open.

## Source and question

A. Arapostathis, "Open Problem - Convergence and Asymptotic Optimality of the Relative Value Iteration in Ergodic Control", Stochastic Systems 9(3), 2019, doi 10.1287/stsy.2019.0040 (open access, read in full; author copy at http://users.ece.utexas.edu/~ari/Papers/AA19-STSYb.pdf).

Page 2, setting: state space `{0, 1, 2, ...}`, compact metric action space, `J(v) = limsup (1/N) sum_{k<N} E[r(X_k, v_k(X_k))]`, and "Let ϱ denote the infimum of J(v̄) over all Markov strategies. We assume that u ↦ P_u(i,j) and u ↦ r(i,u) are continuous, that the process is irreducible and aperiodic, and that lim inf_i min_u r(i,u) = ∞." (symbols restored from the PDF). The value iteration is (1), `φ_{n+1}(i) = min_u [P_u φ_n(i) + r(i,u)] − ϱ`, "with φ₀ a given function, which we set here equal to zero for simplicity. Since ϱ is not known, we replace it with φ_n(0) in the above equation to obtain the RVI", and the structural hypothesis is

> (2) "There exist positive constants θ₁ and θ₂ such that" min_u r(i,u) ≥ θ₁ V(i) − θ₂ for all i. (Written κ₁, κ₂ below and in Lean.)

Under (2) the source says that the rolling-horizon policy is stabilizing for all large n. It closes with (page 2):

> "The rate of convergence to the invariant distribution for Markov processes has been a topic of intense study lately [...]. This might be a promising direction for the study of the problem that we described above and can be summarized as follows:
> (A) Determine suitable structural properties for the system model that result in the rolling horizon control to become stabilizing after running the RVI a finite number of steps. Also determine the rate of convergence.
> (B) Determine conditions for the rolling horizon control to be asymptotically optimal and bounds on its performance."

## What is proved (all in Lean, no `sorry`)

Replace (2) by `min_u r(i,u) ≥ ψ(V(i)) − κ` for a function `ψ : [0,∞) → [0,∞)`. Call `ψ` *sufficient* (`Suffices ψ`) if, for every process satisfying the standing assumptions, this comparison implies that all rolling-horizon controls are stabilizing (finite ergodic cost from every state) from some step on.

1. `sharpness`. For every `ψ` with `ψ(x)/x → 0` there is one process that satisfies every standing assumption and the comparison, and for which **every** rolling-horizon control, at **every** step `n`, has infinite ergodic cost from **every** state. In this process
   * the optimal cost is 1 (infimum over all Markov strategies, from every state) and the Bellman solution `V` is unique up to an additive constant;
   * the optimal stationary control is the strict minimizer in the Bellman equation, attains the optimal cost, and has the geometric drift `P L ≤ (23/24) L + 1_{i=0}` with `L(i) = (3/2)^i`;
   * the same failure holds for (1) written in real numbers with any normalizer `c_n` (`c_n = ϱ` is the value iteration, `c_n = φ_n(0)` the RVI) and any Lipschitz initial function `φ_0`.
2. `suffices_of_linear`. If `κ₁ x ≤ ψ(x) + κ₂` with `κ₁ > 0`, then `ψ` is sufficient. (Known direction, see prior art.)
3. `dichotomy`. If `ψ(x)/x → ℓ ∈ [0,∞]`, then `Suffices ψ ↔ 0 < ℓ`.
4. `power_threshold`. `Suffices (x ↦ x^β) ↔ 1 ≤ β`.
5. `positive_half_nonvacuous`. An explicit process (reset chain) satisfies all hypotheses of 2 with `V(i) = (4/3) i`, `r(i) = i`, `ϱ = 1/3`.

Consequence for (A): among conditions that compare `min_u r` with a function of `V` as above, linear growth is exactly the threshold. Consequence for the suggested direction: geometric drift of the optimal process to a single state, which for an irreducible aperiodic chain gives geometric ergodicity (Meyn and Tweedie, Theorem 15.0.1, cited and not formalized), does not make the rolling-horizon control stabilizing. Some link between the running cost and `V` is needed, as in (2).

## Idea of the proof

Two actions on `{0,1,2,...}`. Action D goes up, stays, goes down with probabilities 1/4, 1/4, 1/2; action U with probabilities 1/2, 1/4, 1/4 (at 0 the down move is a stay). Fix increments `w_i` with `w_0 = 1`, `w_{i+1} = (1 + ε_i) w_i`, `1/(i+4) ≤ ε_i ≤ 1/4`, `ε_i` decreasing to 0, and let `V(i) = w_0 + ... + w_{i-1}`. With `r(i,D) = 1 + w_{i-1}/2 − w_i/4` and `r(i,U) = 1 + w_{i-1}/8` (where `w_{-1} = 0`), D is strictly optimal and `V` solves the Bellman equation with `ϱ = 1`. Optimality against all Markov strategies uses the bounded test function with increments `max(w_i − η 2^i, 0)`, for which the drift inequality loses only `η/4`.

For fixed `n`, the increments of the `n`-stage cost are `o(w_i)`, while for `i ≥ 1` one step of D costs at least `w_{i-1}/16` more than one step of U. So U is the unique minimizer for all large `i`, and the chain drifts to infinity. A test function `g` that is convex below the threshold and linear above it satisfies `P g ≥ g + 1` and `g ≤ C r`, so `E r(X_k) ≥ k/C` and the ergodic cost is infinite. Since `ε_i V(i+1) ≤ (1+ε_i) w_i`, letting `ε_i → 0` slowly gives `r ≥ ψ(V) − κ` for any prescribed sublinear `ψ`.

## Correspondence of definitions

| Source | Lean |
|---|---|
| state space, `P_u(i,j)`, `r(i,u) ≥ 0` | `MDP U`: `P i u : PMF ℕ`, `r i u : ℝ≥0` |
| expectation `P_u f(i)` | `EE (M.P i u) f`, a `[0,∞]`-valued sum, so no integrability convention is hidden |
| Markov strategy `(v_0, v_1, ...)` | `s : ℕ → ℕ → U`, law of `X_k` is `M.law s i k` |
| `J` | `M.J s i`, limsup of the averages, in `[0,∞]` |
| `ϱ = inf J` | `IsOptimalCost ρ` (for every initial state) |
| standing assumptions | `Standing`: continuity in `u`, irreducibility and aperiodicity under every stationary control, `min_u r → ∞` |
| Bellman equation | `Bellman ρ V` with `V : ℕ → [0,∞)` |
| (1) started at 0 | `h n`, the `n`-stage optimal cost; `φ_n = h_n − nϱ`, so the minimizers agree |
| (1) and RVI in real numbers | `RealVI c φ`, normalizer `c n` arbitrary |
| rolling-horizon control | `IsRollingHorizon n v` / `IsGreedy (φ n) v`: any selector from the minimizer |
| stabilizing | `M.J (fun _ => v) i < ⊤` for all `i` (Definition 6.1 of arXiv:1902.01048) |
| compact metric `U` | `CompactSpace`, `MetrizableSpace`, `Nonempty` in `Suffices`; the counterexample uses `Bool` |

## Prior art

* Arapostathis and Borkar, arXiv:1902.01048v7, Theorem 6.2: states that it proves that the rolling-horizon control is stabilizing for all large `n` under (H2) `min_u c ≥ θ₁ V − θ₂`, for general state spaces and initial functions in `O(V)`. Item 2 above is the countable, zero-initial-value case of this; it is included only so that the threshold is a single checked statement. Remark 6.1 there notes geometric ergodicity under an optimal control as a consequence of (H2).
* Chen and Meyn, "Value iteration and optimization of multiclass queueing networks", Queueing Systems 32 (1999), Section 4, Example 1 (cited by the source): a queue with controlled service and cost `(1 + w(x)) x`; they state that for each `n` the control from value iteration started at 0 is transient with infinite cost. **The phenomenon and the mechanism (a lazy action that looks cheap on every finite horizon) are theirs.** In that example the cost is of order `V^{1/2}`. What is added here: the failure for every sublinear comparison `ψ`, hence the exact threshold, with all standing assumptions, the optimality of the cost, uniqueness of `V` and the geometric drift checked in Lean.
* Anugu and Pang, arXiv:2606.31431 (2026), cites the source; it treats diffusions under a uniform exponential stability condition. arXiv:1912.08758 (risk-sensitive RVI, compact state space in discrete time) also cites it. arXiv:1912.07107 (sensor scheduling) states that the rolling-horizon control is eventually stabilizing in its model. None of them was found to address sharpness of the growth condition.

Searches made on 2026-11-30: papers citing the source (Semantic Scholar: 2606.31431, 1912.08758 and the session introduction; Crossref counts 1); arXiv for "rolling horizon" + "average cost", "relative value iteration" + "countable", "relative value iteration" + stabilizing, "receding horizon" + "average cost" + "Markov decision"; web searches for value iteration with zero initial condition and unstable policies, for necessity or sharpness of the growth condition, and for rolling horizon with subgeometric ergodicity. OpenAlex was not available (rate limited). No statement of the threshold was found. The repository's `submissions/` and the list of open PRs have no entry on this ID or topic.

## Scope and what stays open

* Only conditions of the form `min_u r ≥ ψ(V) − κ` are covered. If `ψ(x)/x` has no limit (liminf 0, limsup positive), neither half applies.
* A suitable initial function can restore stability (Chen and Meyn), and other structural properties are not excluded. Nothing is proved about rates, about (B) beyond the negative example, or about continuous time.
* Convergence of the iterates themselves is a separate matter and is not studied here. In the example the rolling-horizon controls fail at every finite step although the optimal control has a geometric drift.
* Strategies are deterministic Markov strategies, as in the source.

Numerical check (not part of the proof): value iteration on the example with `ε_k = 1/(k+4)` up to `n = 400` gives a finite set of states where D is chosen, growing roughly like `n/2`, U beyond it, and `h_n(0)/n` close to 1.
