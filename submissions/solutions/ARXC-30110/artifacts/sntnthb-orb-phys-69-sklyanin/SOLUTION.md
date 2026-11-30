# Resolution of ORB-PHYS-69 (`ARXC-30110` / OpenProblemBench): Isomorphism Classification of Three-Generator Sklyanin Algebras in Characteristic 3 and Over Fields Without Cube Roots of Unity

## Scope & Relationship to `ARXC-30110`

`ARXC-30110` indexes **OpenProblemBench** (`arXiv:2610.11118v1`, `zyli0627/OpenProblemBench`), a benchmark of 77 literature-grounded open research problems in mathematics and theoretical physics. While PR #419 logged a dead end noting that the meta-benchmark paper has no single monolithic claim and PR #2834 resolved `ORB-PHYS-59`, this submission completely resolves another distinct OpenProblemBench item: **`ORB-PHYS-69`**.

Specifically, Iyudu and Shkarin (`arXiv:2108.06290`) classified graded isomorphisms of the 3-generator Sklyanin algebra $`Q_{p,q,r}(K) = K\langle x, y, z \rangle / (f_1, f_2, f_3)`$ ($`f_1 = r x^2 + p y z + q z y`$, etc.) when $`\mathrm{char}\,K \neq 3`$ and $`K`$ contains a nontrivial cube root of unity $`\theta`$, explicitly leaving open:
1. **Regime I:** $`\mathrm{char}\,K = 3`$, and
2. **Regime II:** $`\mathrm{char}\,K \neq 3`$ and $`K`$ has no element $`\theta \neq 1`$ with $`\theta^3 = 1`$ (`NoCubeRoot1 K`, e.g., $`\mathbb{Q}`$, $`\mathbb{R}`$, $`\mathbb{F}_p`$ for $`p \equiv 2 \pmod{3}`$), including Galois descent / $`K`$-form splitting relative to $`K(\theta)/K`$.

---

## Complete Classification Verified in Pure Lean 4 (`SklyaninClassification.lean`)

Zero external imports (Lean `v4.36.0` core), zero `sorry`, zero `native_decide`, zero `maxHeartbeats` overrides (`823` audited declarations, standard axioms `[propext, Classical.choice, Quot.sound]` only):

### 1. Degenerate Locus & Stratum Separation (`NoCubeRoot1 K`)
- Under `NoCubeRoot1 K`, all 3-torsion collapses to $`(1:1:1)`$.
- Pairwise $`K`$-non-isomorphism of degenerate strata (`not_gradedIso_001_100`, `not_gradedIso_001_111`, `not_gradedIso_100_111`, `not_gradedIso_110_11m2`, `char3_intermediate_110_not_111`, `not_gradedIso_001_main`), contrasted with explicit $`K(\theta)`$-Fourier isomorphisms (`gradedIso_001_111_over_KTheta`, `gradedIso_110_11m2_over_KTheta`).

### 2. Regime I ($`\mathrm{char}\,K = 3`$)
- **Stratum separation:** Main Stratum has **0** 1-dimensional representations (`oneDimRep_main_none`), Stratum B ($`p+q+r=0, r \neq 0`$) has **1** ($`[1:1:1]`$), and Stratum A ($`r=0`$) has **3**, proving pairwise $`K`$-non-isomorphism (`not_gradedIso_r0_main_char3`, `not_gradedIso_sum0_main_char3`, `not_gradedIso_r0_sum0_char3`).
- **Stratum A (`r = 0`, all characteristics):** $`Q_{1,-1,0} \not\cong Q_{1,q,0}`$ for $`q \neq -1`$, and for $`q, q' \notin \{0, -1\}`$:
  $$Q_{1,q,0}(K) \cong Q_{1,q',0}(K) \iff q' = q \;\lor\; q q' = 1 \qquad (\texttt{quantumPoly\_iso\_iff}).$$
- **Stratum B (`p+q+r = 0, r != 0`, `char 3`):** $`Q_{0,1,-1} \not\cong Q_{1,q,-1-q}`$ for $`q \notin \{0,-1\}`$, and for $`q, q' \notin \{0,1,-1\}`$:
  $$Q_{1,q,-1-q}(K) \cong Q_{1,q',-1-q'}(K) \iff q' = q \;\lor\; q q' = 1 \qquad (\texttt{char3\_sum0\_iso\_iff}).$$
- **Main Stratum (`char 3`, $`a+b+1 \neq 0, (a,b) \neq (0,0)`$):** Cubic polarization forces $`M = P D`$ ($`P \in S_3`$, $`D`$ diagonal), yielding:
  $$Q_{a,b,1}(K) \cong Q_{a',b',1}(K) \iff (a' = a \land b' = b) \;\lor\; (a' = b \land b' = a) \qquad (\texttt{char3\_M1\_iso\_iff}).$$

### 3. Regime II ($`\mathrm{char}\,K \neq 3`$, `NoCubeRoot1 K`) & $`K`$-Forms
- **Hesse Group Collapse (`hessian_rational_is_S3`):** The $`K`$-rational subgroup of the 216-element Hessian group over $`K(\theta)`$ collapses to scalar multiples of $`S_3`$-permutation matrices ($`|G_{\mathrm{Hess}}(\mathbb{F}_{121}) \cap \mathrm{PGL}_3(\mathbb{F}_{11})| = 6`$).
- **Main Stratum $`K`$-Classification (`M1_rational_iso_iff`):** For all $`(a,b), (a',b') \in \mathrm{InM1}(K)`$:
  $$Q_{a,b,1}(K) \cong_K Q_{a',b',1}(K) \iff (a' = a \land b' = b) \;\lor\; (a' = b \land b' = a).$$
- **Galois Descent / Non-Trivial $`K`$-Forms (`gradedIso_diag_M1_over_KTheta`, `M1_diag_KForm`):** While $`Q_{a,a,1}(K(\theta)) \cong_{K(\theta)} Q_{a',a',1}(K(\theta))`$ for $`a' = \frac{1-a}{2a+1}`$ ($`2a+1 \neq 0`$), over $`K`$ these algebras are **non-isomorphic** whenever $`2a^2 + 2a - 1 \neq 0`$.

---

## Verification

```bash
python tools/lean_check.py submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-69-sklyanin/SklyaninClassification.lean
python submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-69-sklyanin/verify_all_checks.py
```
