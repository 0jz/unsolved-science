# MATH-10002.M1 — The Clay Navier–Stokes statement in Lean

**Contributor** @aghilliotti
**Toolchain** Lean 4.36.0 and Mathlib v4.36.0, with Codex assistance

`ClayNavierStokes.ClayStatement` formalizes the disjunction of Fefferman's four alternatives as a proposition. Each alternative quantifies over positive real viscosity. This is the catalog's formal-statement milestone. The declarations state the alternatives, and the accompanying theorems verify concrete checks on the definitions. [Fefferman’s official statement and errata](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)

| Alternative | Initial data and forcing | Required conclusion |
| --- | --- | --- |
| A | Any smooth divergence-free, rapidly decaying initial velocity on ℝ³, with zero force | A global smooth solution with uniformly bounded kinetic energy |
| B | Any smooth divergence-free, unit-periodic initial velocity, with zero force | A global smooth solution with spatially periodic velocity and pressure |
| C | Some smooth divergence-free, rapidly decaying initial velocity and smooth force with spatial and temporal decay | No global smooth solution satisfying the whole-space energy condition |
| D | Some smooth divergence-free, unit-periodic initial velocity and smooth spatially periodic force with temporal decay | No global smooth solution with spatially periodic velocity and pressure |

## How the statement is encoded

- **Domain and derivatives.** Space is Euclidean three-space, indexed by `Fin 3`. Time runs over the closed half-line `Set.Ici 0`. A coordinate derivative takes a real derivative along one unit vector, and the momentum equation expands the transport term, Laplacian, and pressure gradient in those coordinates. The time derivative uses `derivWithin` on the half-line. The solution and force hypotheses require joint smoothness up to the initial boundary.
- **Admissible data.** The decay hypotheses quantify over every spatial multi-index and, for forces, every temporal derivative order. The bounds quantify over all natural decay powers, which suffice for all nonnegative real powers by rounding the power upward, since each denominator base is at least one. Coordinatewise bounds with a common constant and Euclidean-norm bounds are equivalent up to a fixed factor in dimension three.
- **Energy and periodicity.** Whole-space energy uses an extended nonnegative Lebesgue integral and a single finite bound for all nonnegative times. This makes infinite energy fail the condition. The periodic alternatives use unit translations in the three coordinate directions on the covering space. Velocity and pressure both satisfy those periods, as required by the official erratum. Periodic forcing decays in time as in condition (9).
- **Quantifiers.** The two existence alternatives use identically zero force. The breakdown alternatives demand admissible forcing data for which the corresponding global solution predicate has no witness. The formal target places the disjunction outside the four viscosity-quantified alternatives.

## Lean-checked examples

The zero initial field and zero force satisfy the relevant admissibility predicates. The zero fields give a whole-space solution with finite energy. An independent boundary-condition check uses the unforced fields $u(x,t)=t e_0$ and $p(x,t)=-x_0$ with zero initial velocity. They satisfy the smooth momentum and divergence equations and the velocity is periodic. The pressure changes by $-1$ under translation by $e_0$, so the pair fails the corrected periodic solution predicate. The checked theorem `periodic_pressure_is_a_separate_condition` verifies that dropping the erratum would admit extra solution pairs.

The formulation was written directly from Fefferman’s text. Formal Conjectures also has a prior Lean statement of all four alternatives, using vector operators and multilinear derivative norms. This contribution provides a coordinate formulation and boundary-condition checks under this catalog’s pinned toolchain. The milestone concerns the statement of the problem. [Prior Formal Conjectures formalization](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Millennium/NavierStokes.lean)

## Reproduction

From the root of the Unsolved Science checkout, after installing the pinned Lean toolchain and Mathlib cache:

```bash
python3 tools/lean_check.py --require-compile \
  submissions/solutions/MATH-10002/artifacts/aghilliotti-clay-navier-stokes-statement/ClayNavierStokes.lean
python3 tools/unsolved.py check \
  submissions/solutions/MATH-10002/aghilliotti-clay-navier-stokes-statement.json
```
