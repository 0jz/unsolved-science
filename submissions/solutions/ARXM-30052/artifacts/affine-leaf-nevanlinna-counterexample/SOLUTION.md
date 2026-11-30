# An affine-line counterexample to Problem 8.2

Problem 8.2 asks whether all cluster points of the normalized Nevanlinna currents of a leaf of a holomorphic vector field on `ℂᵏ` are supported on the hyperplane at infinity, under the hypothesis that the field cannot be written as a polynomial vector field times a holomorphic scalar. The answer to the stated problem is **no**, already for `k = 2` and a leaf with universal cover `ℂ`. [Problem 8.2, p. 6 of the pinned arXiv version](https://arxiv.org/pdf/1807.05640v1#page=6).

## The vector field and its leaf

On `ℂ²` with coordinates `(z,w)`, set

```text
Z = ∂/∂z + w exp(z) ∂/∂w.
```

The field is entire and nowhere zero. The map `(z,w) ↦ (z, exp(−exp(z)) w)` is biholomorphic, with inverse `(z,v) ↦ (z, exp(exp(z)) v)`. Its derivative sends `Z` to the constant field `(1,0)` by the chain rule. Thus `L = {w = 0}` is a whole leaf, and `φ(z) = (z,0)` is its universal uniformization.

Suppose `Z = h(P,Q)` for two polynomials in `(z,w)` and a scalar function `h`. On `w=1` we would have

```text
h(z,1) P(z,1) = 1,
h(z,1) Q(z,1) = exp(z).
```

Both restricted polynomials are nowhere zero, so by the fundamental theorem of algebra they are nonzero constants. The first equality makes `h(z,1)` constant. The second would then make `exp(z)` constant. This rules out the expression even for arbitrary scalar functions.

## The current limit

Embed `ℂ²` in `ℂP²` by `(z,w) ↦ [1:z:w]`. The closure of `L` is the projective line `Λ = {[X₀:X₁:0]}`. It meets the hyperplane at infinity `H∞ = {X₀=0}` only at `[0:1:0]`.

Let `ω` be the Fubini–Study form. Pulling its affine-chart potential back by `z ↦ [1:z:0]` gives `log(1+|z|²)`. Its real Laplacian is `4/(1+|z|²)²`. Thus the pulled-back area form is a positive constant times `ρ(z) dA(z)`, where `ρ(z) = (1+|z|²)⁻²` and `dA` is planar Lebesgue measure. The constant cancels in the normalization.

For every smooth test `(1,1)`-form `θ` on `ℂP²`, write its restriction to `Λ` as `g ω|Λ`. The coefficient `g` is smooth and bounded because `Λ` is compact and `ω|Λ` nowhere vanishes. Denote its affine restriction by `g(z)`. By the current formula of §2 in the source, the action of the normalized Nevanlinna current on `θ` is

```text
τᵣ(θ) = ∫ℂ log⁺(r/|z|) ρ(z) g(z) dA(z) / ∫ℂ log⁺(r/|z|) ρ(z) dA(z).
```

Indeed, integrating the mass of the radius-`t` disk against `dt/t` gives the denominator, by Tonelli. With total Fubini–Study area normalized to one, that disk mass is `t²/(1+t²)` by polar coordinates, and the characteristic is `T(r) = (1/2) log(1+r²)`.

For `r > 1`, divide both integrals by `log r`. The resulting weight is `max(0, 1 − log|z| / log r)` away from zero and tends to one pointwise there. If `log r ≥ 1`, it is bounded by `1 + max(0, −log|z|)`. The density `ρ` is integrable and bounded by one. The extra logarithmic term is supported in the unit disk and integrable there, since `−log|z| ≤ |z|⁻¹` for `0 < |z| < 1`.

Dominated convergence gives

```text
limᵣ→∞ τᵣ(θ) = ∫ℂ ρ(z) g(z) dA(z) / ∫ℂ ρ(z) dA(z)
             = [Λ](θ) / [Λ](ω).
```

The point at infinity has zero area on the line, so the affine integrals compute the integrals over `Λ`. The limit has support `Λ`. To exhibit a test form supported away from infinity, take the smooth cutoff `g₀(z) = smoothTransition(1 − |z|²)` on `Λ`. It is nonnegative, equals one at zero, and vanishes for `|z| ≥ 1`. Extend it to the ambient affine chart with a transverse smooth cutoff in `w` equal to one at zero and supported in the unit disk, and extend by zero to `ℂP²`. Multiplying by `ω` produces a smooth test form supported away from `H∞` with strictly positive limit pairing.

## Lean correspondence

- `field_holomorphic`, `flowBox_holomorphic`, `flowBoxInv_holomorphic`, `flowBox_inverse`, `flowBox_straightens`, and `leaf_is_horizontal_axis` verify the global holomorphic coordinates and the leaf in them.
- `no_polynomial_factorization` quantifies over actual bivariate polynomials and all scalar functions.
- `currentValue` is the Fubini–Study mass-normalized pairing in the covering-plane coordinate. `limit_for_bounded_tests` proves its real-radius limit for every bounded measurable coefficient, encompassing all smooth projective test forms via the restriction calculation above.
- `affineTest_smooth`, `affineTest_vanishes_off_unit_disc`, and `positive_mass_in_affine_chart` verify the smooth affine cutoff and its strictly positive limit pairing.

The source allows algebraic leaves, and the witness uses that case. The literature search found a recent follow-up on Problems 2.2 and 2.4 and did not find a prior treatment of this counterexample to Problem 8.2. [Follow-up on Problems 2.2 and 2.4](https://arxiv.org/abs/2610.00228).
