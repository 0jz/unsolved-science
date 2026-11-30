# Resolution of Two Open Conjectures in Analysis of Boolean Functions (`ARXC-30029`)

**Target:** `ARXC-30029` — Ryan O'Donnell, *Open Problems in Analysis of Boolean Functions* (Simons Symposium, February 5–11, 2012, `arXiv:1204.6447v1`).

**Status:** Complete, zero-`sorry`, machine-checked Lean 4.36.0 + Mathlib v4.36.0 refutation of **two** of the 27 open problems listed in the paper — **Problem 10** (*Majority Is Least Stable Conjecture*) and **Problem 13** (*Non-Interactive Correlation Distillation with Erasures*) — using a single minimal 5-variable monotone, unbiased linear threshold function.

---

## Transparency & Literature Attribution

This submission is a **complete, self-contained Lean 4 formalization** of known negative resolutions of two open conjectures from O'Donnell's 2012 list, unified under a single minimal 5-bit witness with exact closed-form difference polynomials:

- **Problem 10 (*Majority Is Least Stable Conjecture*, Benjamini–Kalai–Schramm 1999)** was first disproved in the literature by **Sivakanth Gopi (2013)** (*Stability of Linear Threshold Functions*, B.Tech. thesis, IIT Bombay) and independently rediscovered by **Vishesh Jain (2017)** and **Steven Heilman & Daniel Kane (2017)** using the 5-bit LTF $\operatorname{sgn}(2x_1 + 2x_2 + x_3 + x_4 + x_5)$.
- **Problem 13 (*Non-Interactive Correlation Distillation with Erasures*, Ke Yang 2004)** was first disproved in the literature by **Paata Ivanisvili and Xinyuan Xie (October 2025)** (*Counterexample to majority optimality in NICD with erasures*, `arXiv:2510.20013`) using the 5-bit LTF $\operatorname{sgn}(x_1 - 3x_2 + x_3 - x_4 + 3x_5)$ at $p = 2/5$. Up to coordinate permutation and input sign flips (which preserve unbiasedness, LTF structure, noise stability, and the NICD-with-erasures objective), that function is identical to $\operatorname{sgn}(2x_1 + 2x_2 + x_3 + x_4 + x_5)$.
- Tight parameter regimes for both conjectures (including that both hold unconditionally for $n = 3$, making $n = 5$ the minimal counterexample dimension) were further analyzed by **Pritish Kamath, Ravi Kumar, and Pasin Manurangsi (2026)**.

---

## Exact Statements from `open-problems.tex`

### Problem 10 — Majority Is Least Stable Conjecture (`open-problems.tex`, lines 132–139)
> Let $f : \{-1,1\}^n \to \{-1,1\}$ be a linear threshold function, $n$ odd. Then for all $\rho \in [0,1]$, $\operatorname{Stab}_\rho[f] \ge \operatorname{Stab}_\rho[\operatorname{Maj}_n]$.

### Problem 13 — Non-Interactive Correlation Distillation with Erasures (`open-problems.tex`, lines 158–164)
> Let $f : \{-1,1\}^n \to \{-1,1\}$ be an unbiased function. Let $\mathbf{z} \sim \{-1,0,1\}^n$ be a "random restriction" in which each coordinate $\mathbf{z}_i$ is (independently) $\pm 1$ with probability $p/2$ each, and $0$ with probability $1-p$. Assuming $p < 1/2$ and $n$ odd, is it true that $\mathbb{E}_{\mathbf{z}}[|f(\mathbf{z})|]$ is maximized when $f$ is the majority function? (Here we identify $f$ with its multilinear expansion.)

---

## Unified Minimal Counterexample ($n = 5$)

Define the 5-bit monotone, unbiased, homogeneous linear threshold function $f_5 : \{-1,1\}^5 \to \{-1,1\}$ by
$$f_5(x_1, x_2, x_3, x_4, x_5) = \operatorname{sgn}(2x_1 + 2x_2 + x_3 + x_4 + x_5).$$
Since $2x_1 + 2x_2 + x_3 + x_4 + x_5 \in \{\pm 1, \pm 3, \pm 5, \pm 7\}$ is always odd, the linear form never vanishes on $\{-1,1\}^5$. Combinatorially, $f_5(x) = x_1$ when $x_1 = x_2$, and $f_5(x) = \operatorname{Maj}_3(x_3, x_4, x_5)$ when $x_1 = -x_2$.

### Exact Fourier / Multilinear Expansions
Both $\operatorname{Maj}_5$ and $f_5$ have exact closed-form multilinear expansions:
$$\operatorname{Maj}_5(z) = \frac{3}{8}\sum_{i=1}^5 z_i - \frac{1}{8}\sum_{1 \le i < j < k \le 5} z_i z_j z_k + \frac{3}{8} z_1 z_2 z_3 z_4 z_5,$$
$$f_5(z) = \frac{1}{2}(z_1 + z_2) + \frac{1}{4}(z_3 + z_4 + z_5) - \frac{1}{4}(z_1 z_2 z_3 + z_1 z_2 z_4 + z_1 z_2 z_5 + z_3 z_4 z_5) + \frac{1}{4} z_1 z_2 z_3 z_4 z_5.$$
In particular, $\widehat{f_5}(\emptyset) = 0$, so $f_5$ is unbiased.

### 1. Exact Disproof of Problem 10 (Majority Is Least Stable)
Using $\operatorname{Stab}_\rho[f] = \sum_{S \subseteq [n]} \rho^{|S|} \widehat{f}(S)^2$ (proved in Lean for all $n, \rho, f$ from the probabilistic definition $\mathbb{E}_{\mathbf{x}, \mathbf{y} \sim N_\rho(\mathbf{x})}[f(\mathbf{x})f(\mathbf{y})]$):
$$\operatorname{Stab}_\rho[\operatorname{Maj}_5] = \frac{45}{64}\rho + \frac{10}{64}\rho^3 + \frac{9}{64}\rho^5, \qquad \operatorname{Stab}_\rho[f_5] = \frac{11}{16}\rho + \frac{1}{4}\rho^3 + \frac{1}{16}\rho^5.$$
Subtracting gives the exact factored identity
$$\operatorname{Stab}_\rho[f_5] - \operatorname{Stab}_\rho[\operatorname{Maj}_5] = \frac{1}{64}\,\rho(1 - \rho^2)(5\rho^2 - 1),$$
which is **strictly negative** for every $\rho \in (0, 1/\sqrt{5}) \approx (0, 0.4472)$. At the concrete witness $\rho = 1/4$:
$$\operatorname{Stab}_{1/4}[f_5] = \frac{2881}{16384} < \frac{11689}{65536} = \operatorname{Stab}_{1/4}[\operatorname{Maj}_5], \qquad \text{difference} = -\frac{165}{65536} < 0.$$

### 2. Exact Disproof of Problem 13 (NICD with Erasures)
Grouping $\mathbf{z} \in \{-1,0,1\}^5$ by the number $k = |\{i : z_i \neq 0\}|$ of un-erased coordinates, each $z$ has probability $(p/2)^k (1-p)^{5-k}$, and the bucket sums $B_k(f) = \sum_{|z|_0 = k} |\tilde{f}(z)|$ are:

| $k$ | $B_k(\operatorname{Maj}_5)$ | $8 \cdot B_k(\operatorname{Maj}_5)$ | $B_k(f_5)$ | $4 \cdot B_k(f_5)$ |
|---:|---:|---:|---:|---:|
| 0 | $0$ | $0$ | $0$ | $0$ |
| 1 | $15/4$ | $30$ | $7/2$ | $14$ |
| 2 | $15$ | $120$ | $17$ | $68$ |
| 3 | $50$ | $400$ | $46$ | $184$ |
| 4 | $50$ | $400$ | $52$ | $208$ |
| 5 | $32$ | $256$ | $32$ | $128$ |

Expanding $\Phi_p(f) = \mathbb{E}_{\mathbf{z}}[|f(\mathbf{z})|] = \sum_{k=0}^5 (p/2)^k (1-p)^{5-k} B_k(f)$ yields:
$$\Phi_p(\operatorname{Maj}_5) = \frac{15}{8}p - \frac{15}{4}p^2 + \frac{25}{4}p^3 - \frac{45}{8}p^4 + \frac{9}{4}p^5,$$
$$\Phi_p(f_5) = \frac{7}{4}p - \frac{11}{4}p^2 + \frac{7}{2}p^3 - \frac{5}{2}p^4 + p^5.$$
Subtracting gives the exact factored identity
$$\Phi_p(f_5) - \Phi_p(\operatorname{Maj}_5) = \frac{1}{8}\,p(1 - p)(1 - 2p)\bigl(5p(1 - p) - 1\bigr),$$
which is **strictly positive** for every $p \in \left(\frac{5 - \sqrt{5}}{10},\, \frac{1}{2}\right) \approx (0.2764,\, 0.5)$. At the concrete witness $p = 2/5$:
$$\Phi_{2/5}(f_5) = \frac{2689}{6250} = 0.43024 > 0.42904 = \frac{5363}{12500} = \Phi_{2/5}(\operatorname{Maj}_5), \qquad \text{difference} = \frac{3}{2500} > 0.$$

---

## Lean 4 Formalization Overview (`Solution.lean`)

All definitions and theorems live in namespace `ARXC30029` in `Solution.lean` (Lean 4.36.0 + Mathlib v4.36.0, zero `sorry`, zero warnings, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):

### General Theory (for all $n \in \mathbb{N}$)
- `Cube`, `spin`, `IsBoolean`, `IsUnbiased`, `IsLTF`, `maj`
- `isBoolean_maj`, `sum_spin_ne_zero_of_odd`, `isLTF_maj`, `isUnbiased_maj`
- `chi`, `fourierCoeff`, `multilinear`
- `sum_chi`, `sum_chi_mul`, `fourierCoeff_unique`, `multilinear_eq_avg_prod`, `multilinear_extends`
- `noisePairProb`, `noiseStab`, `noisePairProb_nonneg`, `sum_noisePairProb_eq_one`, `noiseStab_eq_fourier`
- `Trit`, `erasureCoordProb`, `erasureProb`, `nicdErasureExp`, `erasureProb_nonneg`, `sum_erasureProb_eq_one`, `nicdErasureExp_eq_sum_buckets`

### Concrete $n = 5$ Counterexample & Main Refutation Theorems
- `f5`, `isBoolean_f5`, `isLTF_f5`, `isUnbiased_f5`
- `fourierCoeff_maj5`, `fourierCoeff_f5`
- `noiseStab_maj5`, `noiseStab_f5`, `noiseStab_f5_sub_maj5`
- `majority_is_least_stable_counterexample_interval` ($\forall \rho \in (0, 1/\sqrt{5}),\ \operatorname{Stab}_\rho[f_5] < \operatorname{Stab}_\rho[\operatorname{Maj}_5]$)
- `disproof_majority_is_least_stable`:
  ```lean
  theorem disproof_majority_is_least_stable :
      ¬ (∀ (n : ℕ), Odd n →
          ∀ (f : Cube n → ℝ), IsBoolean f → IsLTF f →
          ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
            noiseStab n ρ (maj n) ≤ noiseStab n ρ f)
  ```
- `nicdErasureExp_maj5`, `nicdErasureExp_f5`, `nicdErasureExp_f5_sub_maj5`
- `nicd_erasure_counterexample_interval` ($\forall p \in (0, 1/2)$ with $5p(1-p) > 1$, $\Phi_p(\operatorname{Maj}_5) < \Phi_p(f_5)$)
- `disproof_nicd_with_erasures`:
  ```lean
  theorem disproof_nicd_with_erasures :
      ¬ (∀ (n : ℕ), Odd n →
          ∀ (p : ℝ), 0 < p → p < 1 / 2 →
          ∀ (f : Cube n → ℝ), IsBoolean f → IsUnbiased f →
            nicdErasureExp n p f ≤ nicdErasureExp n p (maj n))
  ```

---

## Verification

1. **Lean 4 official checker (`tools/lean_check.py`)**:
   ```
   [PASS] C:\Users\Thijs\Desktop\Projecten\unsolved-science-work\arxc-30029\Solution.lean
      - axiom audit passed on 224 declarations: only propext, Classical.choice, Quot.sound

   1/1 Lean file(s) passed.
   ```
2. **Independent exact rational Python verification (`verify.py`)**:
   Evaluates both $\operatorname{Stab}_\rho$ (via the $2^{10} = 1024$-term probabilistic sum and via Fourier coefficients) and $\Phi_p$ (via the $3^5 = 243$-term random-restriction sum) in exact `fractions.Fraction` arithmetic, confirming all closed-form identities and witness inequalities with zero floating-point error.
