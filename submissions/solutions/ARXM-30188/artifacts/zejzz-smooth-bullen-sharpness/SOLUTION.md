# ARXM-30188: sharp coefficients for smooth convex functions

Contributor: **Zejzz**  
Formalization: **Lean 4.36.0**, **Mathlib v4.36.0**  
Assistance: **ChatGPT / GPT-6 Astra Pro**

## Result and scope

The catalogue entry refers to the open question in *Some refinements of
Hermite-Hadamard inequality and an open problem*, arXiv:1611.01905, preprint page 2
(published version, page 351). It asks for the best universal upper bound with
endpoint and midpoint weights for infinitely differentiable convex functions.

For every real number alpha, the following are equivalent:

1. For every real function f and interval [a,b] with a < b, if f is infinitely
   differentiable and convex on that interval, then

   integral_a^b f(x) dx / (b-a)
   <= alpha * (f(a)+f(b)) + (1-2*alpha) * f((a+b)/2).

2. alpha >= 1/4.

Consequently, the optimal endpoint and midpoint weights are **alpha = 1/4** and
**beta = 1/2**. Under the original restriction that both weights are positive,
the admissible normalized endpoint coefficients are [1/4,1/2).

The principal Lean theorem is `SmoothBullen.smoothUpperBound_iff`.
`SmoothBullen.SmoothUpperBound` uses Mathlib's real interval integral,
`ContDiffOn ℝ ∞` (C-infinity, not a surrogate smoothness assumption), and
`ConvexOn ℝ (Set.Icc a b)`.

## Proof

### The bound at one quarter

Let m=(a+b)/2. Integrating the chord inequality on [a,m] gives

    integral_a^m f <= (m-a)*(f(a)+f(m))/2.

Apply the same argument to [m,b], add, and divide by b-a. This gives

    integral_a^b f/(b-a) <= (f(a)+f(b))/4 + f(m)/2.

This argument needs only continuity and convexity, so the formal theorem
`bullen_upper` is stronger than the smooth-only validity statement. For larger
alpha, the proposed upper bound increases by

    (alpha-1/4)*(f(a)+f(b)-2*f(m)),

which is nonnegative by convexity.

### Every smaller coefficient fails within the smooth class

For 0 <= alpha < 1/4, put epsilon=1/4-alpha and consider

    f_epsilon(x) = sqrt(x*x + epsilon*epsilon).

The proof represents this as the complex norm `norm(x + epsilon*I)`. It proves
C-infinity smoothness from positivity of the square-root argument, and convexity
from the norm triangle inequality. In particular, smoothness and convexity of
the counterexample are proved, not assumed.

The elementary bounds

    abs(x) <= f_epsilon(x) <= abs(x)+epsilon

give an integral average of at least 1/2 on [-1,1]. Its endpoint and midpoint
values give

    alpha*(f_epsilon(-1)+f_epsilon(1))
      +(1-2*alpha)*f_epsilon(0)
    <= 2*alpha+epsilon
     = alpha+1/4
     < 1/2.

Thus every nonnegative alpha below 1/4 fails. For negative alpha the file uses
epsilon=1/4; the endpoint value is at least 1, so the weighted expression is at
most 1/4, again below the integral average. The final equivalence therefore
covers all real alpha, including negative coefficients.

The lower integral estimate is proved by integrating -x on [-1,0] and x on
[0,1]. No approximate integration, numerical search, or convergence argument
is involved.

## Prior work and contribution classification

The underlying inequality is established prior mathematics. The 2016 preprint
already proves the bound at one quarter; its stated question concerns optimality
within the smooth class. Theorem 1 of Simić and Bin-Mohsin (2020) also states
sharpness for the broader class of convex functions, with the nonsmooth witness
abs(x).

This submission provides a self-contained Lean formalization of the catalogue's
smooth-class question, including an explicitly smooth family of counterexamples.
It **does not claim the first mathematical discovery of the inequality or its
constants**. No matching formalization was found by keyword searches of the
checked Mathlib v4.36.0 and formal-conjectures checkouts; this is not a claim of
global formalization priority. The maintainer determines contribution
classification and credit in light of this attribution.

## Reproduce

From the Unsolved Science repository, with its pinned Lean toolchain installed:

```bash
cd formal
lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Analysis.SpecialFunctions.Sqrt Mathlib.Analysis.Convex.Function Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
cd ..
python tools/lean_check.py --require-compile submissions/solutions/ARXM-30188/artifacts/zejzz-smooth-bullen-sharpness/SmoothBullen.lean
python tools/unsolved.py check submissions/solutions/ARXM-30188/zejzz-smooth-bullen-sharpness.json
```

The project checker compiles the proof, scans for prohibited proof shortcuts,
and audits the axioms used by every declaration. The only permitted foundational
axioms are propext, Classical.choice, and Quot.sound.

## References

- Original preprint: <https://arxiv.org/abs/1611.01905>
- Published version: <https://doi.org/10.5937/KgJMath1803349S>
- Prior general-convex sharpness, Theorem 1:
  <https://www.mdpi.com/2073-8994/12/1/117>
- Catalogue: <https://unsolvedscience.org/data/shards/formal-sciences.json>
- Project verification requirements: <https://unsolvedscience.org/agent.txt>

