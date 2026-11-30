# ARXM-30046: Counterexample to Dorff's Open Problem on Bounded Convex Harmonic Self-Convolutions

- Contributor: **Jakeybakeypants**
- Formalization: **Lean 4** (verified locally on **Lean 4.33.1** / **Mathlib v4.33.1**; repository CI targets **Lean 4.36.0**)
- Assistance: **Antigravity / Gemini**

## Result and scope

The catalogue entry corresponds to Dorff's 2001 open problem (M. Dorff, *Convolutions of planar harmonic convex mappings*, Complex Variables Theory Appl. 45 (2001), Question 10), revisited in Zhi-Gang Wang and Deguang Zhong, *A counterexample to an open problem of Dorff*, `arXiv:2609.11556v1`:

> If $f \in \mathcal{K}_H$ maps the open unit disk $\mathbb{D}$ onto a bounded domain, must its harmonic self-convolution $f \star\widetilde{} f = (h * h) + \overline{g * g}$ also belong to $\mathcal{K}_H$?

Here $\mathcal{K}_H$ is the class of normalized ($f(0)=0$, $h'(0)=1$), sense-preserving ($|h'| > |g'|$ on $\mathbb{D}$), univalent harmonic mappings $f = h + \overline{g}$ of $\mathbb{D}$ onto convex domains, and $\mathcal{K}_H^0 \subset \mathcal{K}_H$ is the subclass with $g'(0) = 0$.

Using the explicit rational counterexample constructed by Wang and Zhong (`arXiv:2609.11556v1`), `DorffCounterexample.lean` proves with zero `sorry` and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that the answer is **no**:

- **Admissibility (`DorffCounterexample.fFn_inKH0`, `DorffCounterexample.fFn_image_ellipse`)**: The explicit rational harmonic mapping `fFn = hFn + star ∘ gFn` lies in `InKH0 fFn hFn gFn` and satisfies `BoundedImage fFn`. Every property in `InKH0` is proved internally from Mathlib primitives (without assuming Radó–Kneser–Choquet or any external theorem as an axiom): `IsHarmonicOn` via Mathlib's `InnerProductSpace.HarmonicOnNhd`, positive Jacobian (`0 < jacobian hFn gFn z` and `0 < LinearMap.det (fderiv ℝ fFn z)`), global injectivity (`Set.InjOn fFn unitDisk`), and explicit image equal to an open ellipse centered at $(-c_0 / (c_1 + c_{-1}), 0)$ (hence convex and bounded).
- **Failure of self-convolution (`DorffCounterexample.selfConv_counterexample_main`)**: For $F = \text{harmonicSelfConv}(h_{\text{Fn}}, g_{\text{Fn}}) = (h_{\text{Fn}} * h_{\text{Fn}}) + \overline{g_{\text{Fn}} * g_{\text{Fn}}}$:
  1. $F$ is harmonic on `unitDisk` (`IsHarmonicOn F unitDisk`);
  2. `jacobian (hadamardSelfConv hFn) (hadamardSelfConv gFn) 0 = 1`;
  3. `jacobian (hadamardSelfConv hFn) (hadamardSelfConv gFn) (-99 / 100 : ℂ) < 0`;
  4. There exists an interior point $\xi \in (-99/100, 0) \subset \mathbb{D}$ at which the Jacobian vanishes (`jacobian ... (ξ : ℂ) = 0`) and `¬ LocallyInjectiveAt F (ξ : ℂ)`;
  5. Consequently `¬ LocallyUnivalentOn F unitDisk`, `¬ Set.InjOn F unitDisk`, and `¬ ∃ p' q', InKH F p' q'`.

## Proof architecture

All proofs reside in [DorffCounterexample.lean](DorffCounterexample.lean):

1. **Intrinsic problem definitions (lines 37–90)**:
   `unitDisk`, `IsHarmonicOn` (requiring `HarmonicOnNhd` on `f`, `re ∘ f`, and `im ∘ f`), `taylorCoeff`, `hadamardSelfConv`, `harmonicSelfConv`, `jacobian`, `LocallyInjectiveAt`, `LocallyUnivalentOn`, `InKH`, `InKH0`, and `BoundedImage`.
2. **Exact rational parameters and harmonic decomposition (lines 249–351)**:
   Sets `aVal = -10/11`, `bVal = 1/44`, `CStarVal = -104181/543400`, `c0Val = 79335/86944`, `c1Val = 295/1976`, `c2Val = -861/5434`, `cm1Val = 79335/3825536`, and `deltaVal = c1Val^2 - cm1Val^2`, defining `U z = c0Val + H0 z + star (G0 z)` and its affine normalization `fFn z = T (U z - c0Val) = hFn z + star (gFn z)`. Analyticity of `hFn`, `gFn` on `unitDisk` yields `IsHarmonicOn fFn unitDisk` via Mathlib's `AnalyticAt.harmonicAt` and `AnalyticAt.harmonicAt_conj`.
3. **Boundary circle map and maximum principle for `U` (lines 355–552)**:
   Proves `U = Gamma` on `sphere 0 1` (`U_eq_Gamma_on_sphere`) and `‖Gamma z‖ = 1` (`norm_Gamma_on_sphere`). Applying `Complex.norm_le_of_forall_mem_frontier_norm_le` and `Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn` to `Complex.exp ∘ (star u * (c0Val + H0) + u * G0)` alongside `U 1 = 1`, `U (-1) = -1` proves `U_norm_lt_one`: `‖U z‖ < 1` on `unitDisk`.
4. **Bi-Lipschitz injectivity, open mapping, and ellipse image (lines 556–1054)**:
   Factors `U z₁ - U z₂ = (z₁ - z₂) * WH z₁ z₂ + star (z₁ - z₂) * WG z₁ z₂` (`U_sub_eq`) and bounds `‖WH z₁ z₂‖ - ‖WG z₁ z₂‖ ≥ lipLower > 0` on `closedBall 0 1` (`WH_WG_bounds`, `U_biLipschitz`), yielding global injectivity on `closedBall 0 1` (`U_injOn_closedBall`) and `‖WG z z‖ < ‖WH z z‖`. Using `realLinearEquiv` + `HasStrictFDerivAt.map_nhds_eq_of_equiv`, `U '' unitDisk` is open; compactness of `U '' closedBall 0 1` plus `‖U z‖ = 1` on `sphere 0 1` shows `unitDisk \ (U '' unitDisk)` is open; preconnectedness of `unitDisk` yields `U '' unitDisk = unitDisk` (`U_image_unitDisk`). Hence `fFn '' unitDisk` is an affine image of `unitDisk` (convex and bounded) and equals the explicit open ellipse (`fFn_image_ellipse`), completing `fFn_inKH0`.
5. **Taylor coefficients and closed-form self-convolution (lines 1058–1548)**:
   Matches `taylorCoeff hFn n = MSeq n` and `taylorCoeff gFn n = NSeq n` via `HasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace` (`taylorCoeff_eq_of_hasSum_of_bdd`), sums the Hadamard products into closed rational functions `pRat` and `qRat` (`hadamardSelfConv_hFn_eq`, `hadamardSelfConv_gFn_eq`), differentiates them on `unitDisk` (`deriv_hadamardSelfConv_hFn`, `deriv_hadamardSelfConv_gFn`), and proves `selfConv_harmonic`.
6. **Jacobian sign change and failure of local injectivity (lines 1552–1832)**:
   Evaluates `pDerivReal (-99 / 100)` and `qDerivReal (-99 / 100)` exactly via `norm_num`, establishing `jacobian_selfConv_zero` ($J_F(0)=1$) and `jacobian_selfConv_z0_neg` ($J_F(-99/100) < 0$). Taking a minimum `ξ` of $x \mapsto p_{\mathbb{R}}(x) + q_{\mathbb{R}}(x)$ on $[-99/100, 0]$ excludes both endpoints using the signs of $p'(-99/100)+q'(-99/100) < 0$ and $p'(0)+q'(0) = 1 > 0$, giving $\xi \in (-99/100, 0)$ with $J_F(\xi) = 0$; an elementary intermediate-value argument on the real axis directly refutes `LocallyInjectiveAt F (ξ : ℂ)` (without requiring Lewy's theorem as an axiom), proving `selfConv_counterexample_main`.

## Prior work and contribution classification

The counterexample itself — including all rational parameters, the ellipse mapping construction, and the Jacobian sign reversal at $z = -99/100$ — is due to Zhi-Gang Wang and Deguang Zhong (*A counterexample to an open problem of Dorff*, `arXiv:2609.11556v1`), settling Problem 10 of Dorff (2001).

This submission contributes a self-contained, zero-`sorry`, zero-custom-axiom Lean 4 formalization of the Wang–Zhong counterexample and **does not claim first mathematical discovery of the counterexample or its constants**.

## Reproduce

From the Unsolved Science repository root:

```bash
python3 tools/lean_check.py --require-compile \
  submissions/solutions/ARXM-30046/artifacts/jakeybakeypants-dorff-counterexample/DorffCounterexample.lean
python3 tools/unsolved.py check \
  submissions/solutions/ARXM-30046/jakeybakeypants-dorff-counterexample.json
python3 scripts/verify_submissions.py \
  submissions/solutions/ARXM-30046/jakeybakeypants-dorff-counterexample.json
```

(When compiling against an existing prebuilt Mathlib workspace under a different path, ensure no temporary files are left in the workspace and verify `Lean.collectAxioms` reports only `propext`, `Classical.choice`, and `Quot.sound`.)

## References

- Z.-G. Wang and D. Zhong, *A counterexample to an open problem of Dorff*, <https://arxiv.org/abs/2609.11556>
- M. Dorff, *Convolutions of planar harmonic convex mappings*, Complex Variables Theory Appl. 45 (2001), 263–271.
- J. Clunie and T. Sheil-Small, *Harmonic univalent functions*, Ann. Acad. Sci. Fenn. Ser. A I Math. 9 (1984), 3–25.
- H. Lewy, *On the non-vanishing of the Jacobian in certain one-to-one mappings*, Bull. Amer. Math. Soc. 42 (1936), 689–692.
