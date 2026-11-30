# Question 9.2.1 has a negative answer

[Open problems and questions about geodesics, arXiv:1308.5417v3, §9.2, p. 26](https://arxiv.org/pdf/1308.5417v3#page=26) asks whether a closed manifold with a complete indefinite metric can carry a one-form `η` whose contraction with the velocity of every nonconstant affinely parametrized null geodesic has a nonzero affine slope. If every such contraction is affine, at least one of the slopes must be zero. This holds for every smooth one-form.

## Proof

Let `g` be the semi-Riemannian metric, `∇` its Levi-Civita connection, and `h` an auxiliary Riemannian metric. The unit tangent sphere bundle for `h` is compact. Indeed, the compact base can be covered by finitely many compact subsets of local trivializing neighborhoods. A local `h`-orthonormal frame identifies the unit sphere bundle over each compact subset with its product with an ordinary unit sphere.

The set `D = {(p,u) : hₚ(u,u)=1 and gₚ(u,u)=0}` is the closed zero locus of the continuous function `gₚ(u,u)` on that sphere bundle. It is nonempty because the metric is indefinite. On `D`, define the continuous real-valued functions
```text
A(p,u) = ηₚ(u)
Q(p,u) = (∇ᵤη)ₚ(u).
```

Launch a geodesic `γ` with unit initial velocity at a direction `d₀ ∈ D` minimizing `|Q|`. Completeness gives `γ` for all real affine times. Its velocity `v` stays null by metric compatibility and stays nonzero by uniqueness of parallel transport. Set `s(t) = ‖v(t)‖ₕ > 0` and `d(t) = (γ(t), v(t)/s(t)) ∈ D`. Linearity of the covector and the geodesic equation yield
```text
f(t) = η(v(t)) = s(t) A(d(t))
f′(t) = (∇ᵥη)(v) = s(t)² Q(d(t)).
```
The derivative follows in coordinates by differentiating `ηᵢ(x(t))vⁱ(t)` and substituting `(vⁱ)′ = −Γⁱⱼₖ vʲvᵏ`. The result is `(∂ⱼηᵢ − Γᵏⱼᵢηₖ) vʲvⁱ`. Substituting `v = s u` gives the factor `s²`.

Suppose every contraction is affine. Write `f(t) = a t + b` for the chosen geodesic. At time zero, `s(0)=1`, so `|a| = |Q(d₀)|`. At every later and earlier time,
```text
|a| = s(t)² |Q(d(t))| ≥ s(t)² |a|.
```
If `a ≠ 0`, this gives `s(t) ≤ 1`. Since the continuous function `|A|` has a finite maximum `C` on `D`, we then have `|f(t)| ≤ C` for every real `t`. At `t = (C+1−b)/a`, however, `f(t)=C+1`. Therefore `a=0`.

## Lean verification and scope

`ARXM30019.no_universal_nonzero_slope` is the negative answer in unit-direction and speed coordinates. Lean checks compactness of the null zero locus, the use of the extreme value theorem, the derivative comparison, and the contradiction. `ARXM30019.geodesic_contraction_derivative` verifies the coordinate product rule and the quadratic scaling from the geodesic acceleration. The translation from a smooth semi-Riemannian manifold to the Lean theorem uses the compactness of the auxiliary unit sphere bundle and existence of complete geodesics for all unit null initial data, as justified above.

The repository checker compiled the proof with Lean 4.36.0 and audited all 23 declarations. From the repository root, run the following command after placing the artifact in its submission directory.

```sh
python3 tools/lean_check.py --require-compile submissions/solutions/ARXM-30019/artifacts/null-geodesic-affine-slope/Solution.lean
```

The quantifier matters for the paragraph following Question 9.2.1. When all contractions are affine, the proof gives **some** null geodesic with zero slope. The proposed projective rigidity argument needs **every** null geodesic to have zero slope. That implication requires a separate argument.
