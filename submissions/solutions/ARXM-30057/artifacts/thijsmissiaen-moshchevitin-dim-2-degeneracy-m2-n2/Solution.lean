import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Affirmative Resolution of Moshchevitin's Open Problem on Degeneracy of Dimension ($m = n = 2$)

This file formalizes a complete, constructive, and unconditional affirmative resolution
to the open problem in Section 2.2 ("Degeneracy of dimension: $m = n = 2$") of:

  Nikolay G. Moshchevitin,
  *On some open problems in Diophantine approximation*,
  arXiv:1202.4539v5 (2012), lines 1046–1079.

## Problem Statement (Section 2.2)

For a real $2 \times 2$ matrix $\Theta$ satisfying condition (6):
$$\Theta \mathbf{x} \notin \mathbb{Z}^2 \quad \forall \mathbf{x} \in \mathbb{Z}^2 \setminus \{\mathbf{0}\},$$
let $\mathbf{z}_\nu = (\mathbf{x}_\nu, \mathbf{y}_\nu) \in \mathbb{Z}^4$ ($\nu = 1, 2, 3, \dots$)
be the infinite sequence of best Diophantine approximation vectors with respect to norms
$|\cdot|_*^2$ on $\mathbb{R}^2$ (primarily the sup-norm or Euclidean norm), defined by the
property that the box
$$\{(\mathbf{x}, \mathbf{y}) \in \mathbb{R}^4 : |\mathbf{x}|_*^2 \le |\mathbf{x}_\nu|_*^2,\;
  |\Theta \mathbf{x} - \mathbf{y}|_*^2 \le |\Theta \mathbf{x}_\nu - \mathbf{y}_\nu|_*^2\}$$
contains no integer points other than $\mathbf{0}$ and $\pm \mathbf{z}_\nu$.

Moshchevitin asks (Section 2.2):
> *Does there exist a matrix $\Theta$ (probably, with zero determinant) and satisfying (6)
> such that for all $\nu_0$ (large enough) one has*
> $$\dim \operatorname{span}\{\mathbf{z}_\nu, \nu \ge \nu_0\} = 2\,?$$

## Main Result

We exhibit the explicit rank-1 matrix
$$\Theta_0 = \frac{\sqrt{5}}{30}
  \begin{pmatrix} 1 & 1 - \sqrt{3} \\ \sqrt{2} & \sqrt{2} - \sqrt{6} \end{pmatrix}$$
and prove that:
1. $\det(\Theta_0) = 0$.
2. $\Theta_0$ satisfies condition (6), its transpose $\Theta_0^T$ also satisfies condition (6),
   and in fact $\{1, (\Theta_0)_{00}, (\Theta_0)_{01}, (\Theta_0)_{10}, (\Theta_0)_{11}\}$
   are linearly independent over $\mathbb{Q}$.
3. For **both** the sup-norm and the Euclidean norm on $\mathbb{R}^2$, every best approximation
   vector $\mathbf{z} = (\mathbf{x}, \mathbf{y})$ satisfies $\mathbf{y} = \mathbf{0}$, and the
   complete (unique up to sign) infinite sequence $\{\mathbf{z}_\nu\}_{\nu \ge 0}$ of best
   approximation vectors satisfies
   $$\dim_{\mathbb{R}} \operatorname{span}_{\mathbb{R}}\{\mathbf{z}_\nu : \nu \ge \nu_0\} = 2$$
   for **every** $\nu_0 \in \mathbb{N}$.
-/

namespace MoshchevitinDim2

/-! ### 1. Norms, Condition (6), and Best Approximation Vectors -/

/-- The supremum norm on `ℝ²`. -/
def supNorm (v : Fin 2 → ℝ) : ℝ := max |v 0| |v 1|

/-- The Euclidean norm on `ℝ²`. -/
noncomputable def euclNorm (v : Fin 2 → ℝ) : ℝ := Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2)

/-- Coercion from `ℤ²` to `ℝ²`. -/
def intToReal2 (x : Fin 2 → ℤ) : Fin 2 → ℝ := fun i => (x i : ℝ)

@[simp] lemma intToReal2_zero : intToReal2 0 = 0 := by
  ext i; simp [intToReal2]

/-- Embedding of `(x, y) ∈ ℤ² × ℤ²` into `ℝ⁴`. -/
def pairToR4 (z : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : Fin 4 → ℝ :=
  ![(z.1 0 : ℝ), (z.1 1 : ℝ), (z.2 0 : ℝ), (z.2 1 : ℝ)]

/-- Condition (6) of Moshchevitin (arXiv:1202.4539v5): `Θ x ∉ ℤ²` for all `x ∈ ℤ² \ {0}`. -/
def SatisfiesCond6 (Θ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ x : Fin 2 → ℤ, x ≠ 0 → ∀ y : Fin 2 → ℤ, Θ.mulVec (intToReal2 x) ≠ intToReal2 y

/-- Transpose analogue of condition (6): `Θᵀ y ∉ ℤ²` for all `y ∈ ℤ² \ {0}`. -/
def SatisfiesCond6Transpose (Θ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ y : Fin 2 → ℤ, y ≠ 0 → ∀ x : Fin 2 → ℤ, Θ.transpose.mulVec (intToReal2 y) ≠ intToReal2 x

/-- Exact definition of a best approximation vector `z = (x, y) ∈ ℤ² × ℤ²` with respect to
norms `normX` and `normY` (Section 2, lines 869–878 of arXiv:1202.4539v5):
`z ≠ 0` and no integer point `z' ∉ {0, ±z}` lies in the closed box
`{ |x'|_* ≤ |x|_*, |Θ x' - y'|_* ≤ |Θ x - y|_* }`. -/
def IsBestApprox (Θ : Matrix (Fin 2) (Fin 2) ℝ)
    (normX normY : (Fin 2 → ℝ) → ℝ) (z : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : Prop :=
  z ≠ 0 ∧
  ∀ z' : (Fin 2 → ℤ) × (Fin 2 → ℤ),
    normX (intToReal2 z'.1) ≤ normX (intToReal2 z.1) →
    normY (Θ.mulVec (intToReal2 z'.1) - intToReal2 z'.2) ≤
      normY (Θ.mulVec (intToReal2 z.1) - intToReal2 z.2) →
    z' = 0 ∨ z' = z ∨ z' = -z

/-! ### 2. Explicit Construction of `Θ₀` and Basic Numerical / Irrationality Facts -/

noncomputable def eps : ℝ := Real.sqrt 5 / 30
noncomputable def phi : ℝ := Real.sqrt 2
noncomputable def lam : ℝ := Real.sqrt 3 - 1

/-- The explicit rank-1 matrix
$$\Theta_0 = \frac{\sqrt{5}}{30}
  \begin{pmatrix} 1 & 1 - \sqrt{3} \\ \sqrt{2} & \sqrt{2} - \sqrt{6} \end{pmatrix}.$$ -/
noncomputable def Θ₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![eps, -eps * lam; eps * phi, -eps * phi * lam]

lemma Θ₀_det_eq_zero : Θ₀.det = 0 := by
  unfold Θ₀
  rw [Matrix.det_fin_two_of]
  ring

lemma Θ₀_mulVec (v : Fin 2 → ℝ) :
    Θ₀.mulVec v = ![eps * (v 0 - lam * v 1), eps * phi * (v 0 - lam * v 1)] := by
  ext i
  fin_cases i <;> simp [Θ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma Θ₀_transpose_mulVec (v : Fin 2 → ℝ) :
    Θ₀.transpose.mulVec v = ![eps * (v 0 + phi * v 1), -eps * lam * (v 0 + phi * v 1)] := by
  ext i
  fin_cases i <;> simp [Θ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma sqrt2_bounds : (1.4 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.5 := by
  constructor
  · have h : (1.4 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · have h : (2 : ℝ) < 1.5 ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

lemma sqrt3_bounds : (1.7 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.75 := by
  constructor
  · have h : (1.7 : ℝ) ^ 2 < 3 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  · have h : (3 : ℝ) < 1.75 ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

lemma sqrt5_bounds : (2.2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.25 := by
  constructor
  · have h : (2.2 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  · have h : (5 : ℝ) < 2.25 ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

lemma eps_pos : 0 < eps := by
  unfold eps
  linarith [sqrt5_bounds.1]

lemma phi_pos : 0 < phi := by
  unfold phi
  linarith [sqrt2_bounds.1]

lemma lam_bounds : 0 < lam ∧ lam < 1 := by
  unfold lam
  have ⟨h1, h2⟩ := sqrt3_bounds
  constructor <;> linarith

/-- Elementary helper: if a natural number `n` is divisible by a prime `p` with `¬ p ^ 2 ∣ n`,
then `√n` is irrational (no rational `q` has `q ^ 2 = n`). -/
lemma not_rat_sq_eq_of_prime_dvd {n p : ℕ} (hp : Nat.Prime p) (hd : p ∣ n) (hnd : ¬ p ^ 2 ∣ n) :
    ∀ q : ℚ, q ^ 2 ≠ (n : ℚ) := by
  intro q hq
  have h1 : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = (n : ℚ) := by rwa [Rat.num_div_den]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hq'
    exact hq'
  have h2 : (q.num.natAbs) ^ 2 = n * q.den ^ 2 := by
    have hz : q.num ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
    have habs := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  have hpa : p ∣ q.num.natAbs := by
    have : p ∣ q.num.natAbs ^ 2 := by rw [h2]; exact dvd_mul_of_dvd_left hd _
    exact hp.dvd_of_dvd_pow this
  rcases hpa with ⟨k, hk⟩
  have h3 : p ^ 2 * k ^ 2 = n * q.den ^ 2 := by
    rw [← h2, hk]; ring
  rcases hd with ⟨m, hm⟩
  have hpm : ¬ p ∣ m := by
    intro hpm
    apply hnd
    rcases hpm with ⟨r, hr⟩
    exact ⟨r, by rw [hm, hr]; ring⟩
  have h4 : p * k ^ 2 = m * q.den ^ 2 := by
    have : p * (p * k ^ 2) = p * (m * q.den ^ 2) := by
      calc p * (p * k ^ 2) = p ^ 2 * k ^ 2 := by ring
      _ = n * q.den ^ 2 := h3
      _ = p * (m * q.den ^ 2) := by rw [hm]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hpd : p ∣ q.den := by
    have : p ∣ m * q.den ^ 2 := ⟨k ^ 2, h4.symm⟩
    rcases hp.dvd_mul.mp this with hpm' | hpd2
    · exact absurd hpm' hpm
    · exact hp.dvd_of_dvd_pow hpd2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hp1 : p ∣ 1 := by
    have := Nat.dvd_gcd (show p ∣ q.num.natAbs from ⟨k, hk⟩) hpd
    rwa [hcop.gcd_eq_one] at this
  exact hp.not_dvd_one hp1

lemma rat_sq_ne_2 (q : ℚ) : q ^ 2 ≠ 2 :=
  not_rat_sq_eq_of_prime_dvd (p := 2) Nat.prime_two (by decide) (by decide) q

lemma rat_sq_ne_3 (q : ℚ) : q ^ 2 ≠ 3 :=
  not_rat_sq_eq_of_prime_dvd (p := 3) Nat.prime_three (by decide) (by decide) q

lemma rat_sq_ne_5 (q : ℚ) : q ^ 2 ≠ 5 :=
  not_rat_sq_eq_of_prime_dvd (p := 5) Nat.prime_five (by decide) (by decide) q

lemma rat_sq_ne_6 (q : ℚ) : q ^ 2 ≠ 6 :=
  not_rat_sq_eq_of_prime_dvd (p := 2) Nat.prime_two (by decide) (by decide) q

lemma rat_sq_ne_10 (q : ℚ) : q ^ 2 ≠ 10 :=
  not_rat_sq_eq_of_prime_dvd (p := 2) Nat.prime_two (by decide) (by decide) q

lemma rat_sq_ne_15 (q : ℚ) : q ^ 2 ≠ 15 :=
  not_rat_sq_eq_of_prime_dvd (p := 3) Nat.prime_three (by decide) (by decide) q

lemma rat_sq_ne_30 (q : ℚ) : q ^ 2 ≠ 30 :=
  not_rat_sq_eq_of_prime_dvd (p := 2) Nat.prime_two (by decide) (by decide) q

lemma sqrt_ne_rat {n : ℕ} (h : ∀ q : ℚ, q ^ 2 ≠ (n : ℚ)) (q : ℚ) : Real.sqrt n ≠ (q : ℝ) := by
  intro heq
  have hsq : (q : ℝ) ^ 2 = (n : ℝ) := by
    rw [← heq, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hq : q ^ 2 = (n : ℚ) := by exact_mod_cast hsq
  exact h q hq

lemma int_sub_lam_mul_ne_zero {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    (x 0 : ℝ) - lam * (x 1 : ℝ) ≠ 0 := by
  intro h
  by_cases h1 : x 1 = 0
  · have h0 : x 0 = 0 := by
      have : (x 0 : ℝ) = 0 := by simpa [h1] using h
      exact_mod_cast this
    apply hx
    ext i
    fin_cases i <;> assumption
  · have h1r : (x 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
    have hsqrt : Real.sqrt 3 = (((x 0 + x 1 : ℤ) : ℚ) / (x 1 : ℚ) : ℚ) := by
      push_cast
      unfold lam at h
      field_simp [h1r]
      linarith
    exact sqrt_ne_rat rat_sq_ne_3 _ hsqrt

lemma int_add_phi_mul_ne_zero {y : Fin 2 → ℤ} (hy : y ≠ 0) :
    (y 0 : ℝ) + phi * (y 1 : ℝ) ≠ 0 := by
  intro h
  by_cases h1 : y 1 = 0
  · have h0 : y 0 = 0 := by
      have : (y 0 : ℝ) = 0 := by simpa [h1] using h
      exact_mod_cast this
    apply hy
    ext i
    fin_cases i <;> assumption
  · have h1r : (y 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
    have hsqrt : Real.sqrt 2 = ((-(y 0 : ℚ)) / (y 1 : ℚ) : ℚ) := by
      push_cast
      unfold phi at h
      field_simp [h1r]
      linarith
    exact sqrt_ne_rat rat_sq_ne_2 _ hsqrt

lemma Θ₀_satisfies_cond6 : SatisfiesCond6 Θ₀ := by
  intro x hx y heq
  have h0 : eps * ((x 0 : ℝ) - lam * (x 1 : ℝ)) = (y 0 : ℝ) := by
    have := congrFun heq 0
    simpa [Θ₀_mulVec, intToReal2] using this
  have h1 : eps * phi * ((x 0 : ℝ) - lam * (x 1 : ℝ)) = (y 1 : ℝ) := by
    have := congrFun heq 1
    simpa [Θ₀_mulVec, intToReal2] using this
  have ht : (x 0 : ℝ) - lam * (x 1 : ℝ) ≠ 0 := int_sub_lam_mul_ne_zero hx
  have hy0 : (y 0 : ℝ) ≠ 0 := by
    rw [← h0]
    exact mul_ne_zero (ne_of_gt eps_pos) ht
  have hsqrt : Real.sqrt 2 = ((y 1 : ℚ) / (y 0 : ℚ) : ℚ) := by
    push_cast
    unfold phi at h1
    rw [eq_div_iff hy0]
    linear_combination h1 - Real.sqrt 2 * h0
  exact sqrt_ne_rat rat_sq_ne_2 _ hsqrt

lemma Θ₀_satisfies_cond6_transpose : SatisfiesCond6Transpose Θ₀ := by
  intro y hy x heq
  have h0 : eps * ((y 0 : ℝ) + phi * (y 1 : ℝ)) = (x 0 : ℝ) := by
    have := congrFun heq 0
    simpa [Θ₀_transpose_mulVec, intToReal2] using this
  have h1 : -eps * lam * ((y 0 : ℝ) + phi * (y 1 : ℝ)) = (x 1 : ℝ) := by
    have := congrFun heq 1
    simpa [Θ₀_transpose_mulVec, intToReal2] using this
  have ht : (y 0 : ℝ) + phi * (y 1 : ℝ) ≠ 0 := int_add_phi_mul_ne_zero hy
  have hx0 : (x 0 : ℝ) ≠ 0 := by
    rw [← h0]
    exact mul_ne_zero (ne_of_gt eps_pos) ht
  have hsqrt : Real.sqrt 3 = (((x 0 - x 1 : ℤ) : ℚ) / (x 0 : ℚ) : ℚ) := by
    push_cast
    unfold lam at h1
    rw [eq_div_iff hx0]
    linear_combination -h1 - (Real.sqrt 3 - 1) * h0
  exact sqrt_ne_rat rat_sq_ne_3 _ hsqrt

/-- Linear independence of `{1, √2, √3, √6}` over `ℚ`. -/
lemma linindep_1_sqrt2_sqrt3_sqrt6 {a b c d : ℚ}
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 + (d : ℝ) * Real.sqrt 6 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h_s2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_s3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_eq : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 =
      3 * ((c : ℝ) + (d : ℝ) * Real.sqrt 2) ^ 2 := by
    have hgroup : (a : ℝ) + (b : ℝ) * Real.sqrt 2 =
        -((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3 := by
      rw [h6] at h; linarith
    have hsq := congrArg (fun t : ℝ => t ^ 2) hgroup
    calc ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2
        = (-((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3) ^ 2 := hsq
      _ = ((c : ℝ) + (d : ℝ) * Real.sqrt 2) ^ 2 * (Real.sqrt 3) ^ 2 := by ring
      _ = 3 * ((c : ℝ) + (d : ℝ) * Real.sqrt 2) ^ 2 := by rw [h_s3]; ring
  have h_expand : ((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 - 6 * d ^ 2 : ℚ) : ℝ) +
      ((2 * a * b - 6 * c * d : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    push_cast
    linear_combination h_eq + (3 * (d : ℝ) ^ 2 - (b : ℝ) ^ 2) * h_s2
  have h_coeff : 2 * a * b - 6 * c * d = 0 := by
    by_contra hne
    have hner : ((2 * a * b - 6 * c * d : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hsqrt : Real.sqrt 2 =
        ((-(a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 - 6 * d ^ 2) / (2 * a * b - 6 * c * d) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff hner]
      linarith [h_expand]
    exact sqrt_ne_rat rat_sq_ne_2 _ hsqrt
  have h_const : a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 - 6 * d ^ 2 = 0 := by
    have : ((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 - 6 * d ^ 2 : ℚ) : ℝ) = 0 := by
      rw [h_coeff] at h_expand; simpa using h_expand
    exact_mod_cast this
  have h_eq2 : ((a : ℝ) + (c : ℝ) * Real.sqrt 3) ^ 2 =
      2 * ((b : ℝ) + (d : ℝ) * Real.sqrt 3) ^ 2 := by
    have hgroup : (a : ℝ) + (c : ℝ) * Real.sqrt 3 =
        -((b : ℝ) + (d : ℝ) * Real.sqrt 3) * Real.sqrt 2 := by
      rw [h6] at h; linarith
    have hsq := congrArg (fun t : ℝ => t ^ 2) hgroup
    calc ((a : ℝ) + (c : ℝ) * Real.sqrt 3) ^ 2
        = (-((b : ℝ) + (d : ℝ) * Real.sqrt 3) * Real.sqrt 2) ^ 2 := hsq
      _ = ((b : ℝ) + (d : ℝ) * Real.sqrt 3) ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = 2 * ((b : ℝ) + (d : ℝ) * Real.sqrt 3) ^ 2 := by rw [h_s2]; ring
  have h_expand2 : ((a ^ 2 + 3 * c ^ 2 - 2 * b ^ 2 - 6 * d ^ 2 : ℚ) : ℝ) +
      ((2 * a * c - 4 * b * d : ℚ) : ℝ) * Real.sqrt 3 = 0 := by
    push_cast
    linear_combination h_eq2 + (2 * (d : ℝ) ^ 2 - (c : ℝ) ^ 2) * h_s3
  have h_coeff2 : 2 * a * c - 4 * b * d = 0 := by
    by_contra hne
    have hner : ((2 * a * c - 4 * b * d : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hsqrt : Real.sqrt 3 =
        ((-(a ^ 2 + 3 * c ^ 2 - 2 * b ^ 2 - 6 * d ^ 2) / (2 * a * c - 4 * b * d) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff hner]
      linarith [h_expand2]
    exact sqrt_ne_rat rat_sq_ne_3 _ hsqrt
  have h_const2 : a ^ 2 + 3 * c ^ 2 - 2 * b ^ 2 - 6 * d ^ 2 = 0 := by
    have : ((a ^ 2 + 3 * c ^ 2 - 2 * b ^ 2 - 6 * d ^ 2 : ℚ) : ℝ) = 0 := by
      rw [h_coeff2] at h_expand2; simpa using h_expand2
    exact_mod_cast this
  have ha2 : a ^ 2 = 6 * d ^ 2 := by linarith
  have hb2 : 2 * b ^ 2 = 3 * c ^ 2 := by linarith
  have hd0 : d = 0 := by
    by_contra hne
    exact rat_sq_ne_6 (a / d) (by field_simp [hne]; linarith)
  have ha0 : a = 0 := sq_eq_zero_iff.mp (by rw [ha2, hd0]; ring)
  have hc0 : c = 0 := by
    by_contra hne
    have : (2 * b / c) ^ 2 = 6 := by field_simp [hne]; linarith
    exact rat_sq_ne_6 (2 * b / c) this
  have hb0 : b = 0 := sq_eq_zero_iff.mp (by rw [hc0] at hb2; linarith)
  exact ⟨ha0, hb0, hc0, hd0⟩

/-- Stronger non-degeneracy: `1` and the four entries of `Θ₀` are linearly independent over `ℚ`. -/
lemma Θ₀_entries_linearIndependent_rat :
    LinearIndependent ℚ ![1, Θ₀ 0 0, Θ₀ 0 1, Θ₀ 1 0, Θ₀ 1 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsum :
      (g 0 : ℝ) +
      ((g 1 + g 2 : ℚ) : ℝ) / 30 * Real.sqrt 5 +
      ((-(g 2 : ℚ)) : ℝ) / 30 * (Real.sqrt 3 * Real.sqrt 5) +
      ((g 3 + g 4 : ℚ) : ℝ) / 30 * (Real.sqrt 2 * Real.sqrt 5) +
      ((-(g 4 : ℚ)) : ℝ) / 30 * (Real.sqrt 6 * Real.sqrt 5) = 0 := by
    simp [Fin.sum_univ_five, Rat.smul_def, Θ₀, eps, phi, lam] at hg
    push_cast
    rw [← h6]
    linear_combination hg
  set A : ℚ := g 0
  set B : ℚ := (g 1 + g 2) / 30
  set C : ℚ := (-g 2) / 30
  set D : ℚ := (g 3 + g 4) / 30
  set E : ℚ := (-g 4) / 30
  have hrel : (A : ℝ) + ((B : ℝ) + (D : ℝ) * Real.sqrt 2 + (C : ℝ) * Real.sqrt 3 +
      (E : ℝ) * Real.sqrt 6) * Real.sqrt 5 = 0 := by
    have : (A : ℝ) + (B : ℝ) * Real.sqrt 5 + (C : ℝ) * (Real.sqrt 3 * Real.sqrt 5) +
        (D : ℝ) * (Real.sqrt 2 * Real.sqrt 5) + (E : ℝ) * (Real.sqrt 6 * Real.sqrt 5) = 0 := by
      simpa [A, B, C, D, E] using hsum
    linarith
  have hsq : (A : ℝ) ^ 2 = 5 * ((B : ℝ) + (D : ℝ) * Real.sqrt 2 + (C : ℝ) * Real.sqrt 3 +
      (E : ℝ) * Real.sqrt 6) ^ 2 := by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hneg : (A : ℝ) = -((B : ℝ) + (D : ℝ) * Real.sqrt 2 + (C : ℝ) * Real.sqrt 3 +
        (E : ℝ) * Real.sqrt 6) * Real.sqrt 5 := by linarith
    have hsq0 := congrArg (fun t : ℝ => t ^ 2) hneg
    calc (A : ℝ) ^ 2
        = (-((B : ℝ) + (D : ℝ) * Real.sqrt 2 + (C : ℝ) * Real.sqrt 3 +
            (E : ℝ) * Real.sqrt 6) * Real.sqrt 5) ^ 2 := hsq0
      _ = ((B : ℝ) + (D : ℝ) * Real.sqrt 2 + (C : ℝ) * Real.sqrt 3 +
            (E : ℝ) * Real.sqrt 6) ^ 2 * (Real.sqrt 5) ^ 2 := by ring
      _ = 5 * ((B : ℝ) + (D : ℝ) * Real.sqrt 2 + (C : ℝ) * Real.sqrt 3 +
            (E : ℝ) * Real.sqrt 6) ^ 2 := by rw [h5]; ring
  have h_s2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_s3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_s6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h_26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    calc Real.sqrt 2 * Real.sqrt 6 = Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 3) := by rw [← h6]
      _ = (Real.sqrt 2) ^ 2 * Real.sqrt 3 := by ring
      _ = 2 * Real.sqrt 3 := by rw [h_s2]
  have h_36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    calc Real.sqrt 3 * Real.sqrt 6 = Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 3) := by rw [← h6]
      _ = (Real.sqrt 3) ^ 2 * Real.sqrt 2 := by ring
      _ = 3 * Real.sqrt 2 := by rw [h_s3]
  have h_expand :
      ((5 * (B ^ 2 + 2 * D ^ 2 + 3 * C ^ 2 + 6 * E ^ 2) - A ^ 2 : ℚ) : ℝ) +
      ((5 * (2 * B * D + 6 * C * E) : ℚ) : ℝ) * Real.sqrt 2 +
      ((5 * (2 * B * C + 4 * D * E) : ℚ) : ℝ) * Real.sqrt 3 +
      ((5 * (2 * B * E + 2 * C * D) : ℚ) : ℝ) * Real.sqrt 6 = 0 := by
    push_cast
    linear_combination -hsq - 5 * (D : ℝ) ^ 2 * h_s2 - 5 * (C : ℝ) ^ 2 * h_s3 -
      5 * (E : ℝ) ^ 2 * h_s6 - 10 * (D : ℝ) * (C : ℝ) * h6 -
      10 * (D : ℝ) * (E : ℝ) * h_26 - 10 * (C : ℝ) * (E : ℝ) * h_36
  have ⟨hc0, hc2, hc3, hc6⟩ := linindep_1_sqrt2_sqrt3_sqrt6 h_expand
  have hBD : B * D + 3 * C * E = 0 := by linarith
  have hBC : B * C + 2 * D * E = 0 := by linarith
  have hBE : B * E + C * D = 0 := by linarith
  have hA2 : A ^ 2 = 5 * (B ^ 2 + 2 * D ^ 2 + 3 * C ^ 2 + 6 * E ^ 2) := by linarith
  have hBCDE : B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 := by
    by_cases hB : B = 0
    · have hCE : C * E = 0 := by rw [hB] at hBD; linarith
      have hDE : D * E = 0 := by rw [hB] at hBC; linarith
      have hCD : C * D = 0 := by rw [hB] at hBE; linarith
      have hE0 : E = 0 := by
        by_contra hE
        have hC0 : C = 0 := (mul_eq_zero.mp hCE).resolve_right hE
        have hD0 : D = 0 := (mul_eq_zero.mp hDE).resolve_right hE
        rw [hB, hC0, hD0] at hA2
        exact rat_sq_ne_30 (A / E) (by field_simp [hE]; linarith)
      have hC0 : C = 0 := by
        by_contra hC
        have hD0 : D = 0 := (mul_eq_zero.mp hCD).resolve_left hC
        rw [hB, hD0, hE0] at hA2
        exact rat_sq_ne_15 (A / C) (by field_simp [hC]; linarith)
      have hD0 : D = 0 := by
        by_contra hD
        rw [hB, hC0, hE0] at hA2
        exact rat_sq_ne_10 (A / D) (by field_simp [hD]; linarith)
      exact ⟨hB, hC0, hD0, hE0⟩
    · have hC0 : C = 0 := by
        have hprod : C * (B ^ 2 - 2 * D ^ 2) = 0 := by
          have : B * (B * C + 2 * D * E) - 2 * D * (B * E + C * D) = 0 := by
            rw [hBC, hBE]; ring
          linarith
        rcases mul_eq_zero.mp hprod with hC | hBD2
        · exact hC
        · by_cases hD : D = 0
          · rw [hD] at hBD2; exact absurd (sq_eq_zero_iff.mp (by linarith : B ^ 2 = 0)) hB
          · exact absurd (by field_simp [hD]; linarith : (B / D) ^ 2 = 2) (rat_sq_ne_2 (B / D))
      have hE0 : E = 0 := by
        rw [hC0] at hBE
        exact (mul_eq_zero.mp (by linarith : B * E = 0)).resolve_left hB
      have hD0 : D = 0 := by
        rw [hC0, hE0] at hBD
        exact (mul_eq_zero.mp (by linarith : B * D = 0)).resolve_left hB
      rw [hC0, hD0, hE0] at hA2
      exact absurd (by field_simp [hB]; linarith : (A / B) ^ 2 = 5) (rat_sq_ne_5 (A / B))
  rcases hBCDE with ⟨hB, hC, hD, hE⟩
  have hA0 : A = 0 := sq_eq_zero_iff.mp (by rw [hB, hC, hD, hE] at hA2; linarith)
  have hg0 : g 0 = 0 := hA0
  have hg2 : g 2 = 0 := by dsimp [C] at hC; linarith
  have hg1 : g 1 = 0 := by dsimp [B] at hB; linarith
  have hg4 : g 4 = 0 := by dsimp [E] at hE; linarith
  have hg3 : g 3 = 0 := by dsimp [D] at hD; linarith
  intro i
  fin_cases i <;> assumption

/-! ### 3. Elementary 1D Dirichlet Approximation and Quadratic Irrational Lower Bound -/

/-- Pigeonhole-based 1D Dirichlet approximation for `λ ∈ (0, 1)`:
for every integer `N ≥ 1`, there exist `p, q ∈ ℤ` with `1 ≤ q ≤ N`, `0 ≤ p ≤ N`,
and `|p - λ q| < 1 / N`. -/
lemma dirichlet_approx_unit (N : ℕ) (hN : 1 ≤ N) :
    ∃ p q : ℤ, 1 ≤ q ∧ q ≤ (N : ℤ) ∧ 0 ≤ p ∧ p ≤ (N : ℤ) ∧
      |(p : ℝ) - lam * (q : ℝ)| < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : Fin (N + 1) → Fin N := fun k =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((k.1 : ℝ) * lam)), by
      have hlt : (N : ℝ) * Int.fract ((k.1 : ℝ) * lam) < (N : ℝ) := by
        have h1 : Int.fract ((k.1 : ℝ) * lam) < 1 := Int.fract_lt_one _
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (le_of_lt hNpos) (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by
    simp
  obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hfeq.symm (by omega)
  let j : ℕ := (f k₁).1
  have hj1_lo : (j : ℝ) ≤ (N : ℝ) * Int.fract ((k₁.1 : ℝ) * lam) :=
    Nat.floor_le (mul_nonneg (le_of_lt hNpos) (Int.fract_nonneg _))
  have hj1_hi : (N : ℝ) * Int.fract ((k₁.1 : ℝ) * lam) < (j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hj2_lo : (j : ℝ) ≤ (N : ℝ) * Int.fract ((k₂.1 : ℝ) * lam) := by
    have : j = (f k₂).1 := congrArg Fin.val hfeq
    rw [this]
    exact Nat.floor_le (mul_nonneg (le_of_lt hNpos) (Int.fract_nonneg _))
  have hj2_hi : (N : ℝ) * Int.fract ((k₂.1 : ℝ) * lam) < (j : ℝ) + 1 := by
    have : j = (f k₂).1 := congrArg Fin.val hfeq
    rw [this]
    exact Nat.lt_floor_add_one _
  have hdiff : |Int.fract ((k₁.1 : ℝ) * lam) - Int.fract ((k₂.1 : ℝ) * lam)| < 1 / (N : ℝ) := by
    rw [abs_lt]
    constructor
    · have h1 : (N : ℝ) * (Int.fract ((k₂.1 : ℝ) * lam) - Int.fract ((k₁.1 : ℝ) * lam)) < 1 := by
        linarith
      have hdiv : Int.fract ((k₂.1 : ℝ) * lam) - Int.fract ((k₁.1 : ℝ) * lam) < 1 / (N : ℝ) := by
        rw [lt_div_iff₀ hNpos]; linarith
      linarith
    · have h1 : (N : ℝ) * (Int.fract ((k₁.1 : ℝ) * lam) - Int.fract ((k₂.1 : ℝ) * lam)) < 1 := by
        linarith
      rw [lt_div_iff₀ hNpos]; linarith
  let q : ℤ := (k₂.1 : ℤ) - (k₁.1 : ℤ)
  let p : ℤ := ⌊(k₂.1 : ℝ) * lam⌋ - ⌊(k₁.1 : ℝ) * lam⌋
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hqN : q ≤ (N : ℤ) := by dsimp [q]; have := k₂.2; omega
  have hident : (p : ℝ) - lam * (q : ℝ) =
      Int.fract ((k₁.1 : ℝ) * lam) - Int.fract ((k₂.1 : ℝ) * lam) := by
    dsimp [p, q]
    push_cast
    simp only [Int.fract]
    ring
  have habs : |(p : ℝ) - lam * (q : ℝ)| < 1 / (N : ℝ) := by
    rw [hident]; exact hdiff
  have hinv_le : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hN
  have ⟨hlam0, hlam1⟩ := lam_bounds
  have hqr_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
  have hp_lo : (-1 : ℝ) < (p : ℝ) := by
    have h1 := (abs_lt.mp habs).1
    nlinarith
  have hp_hi : (p : ℝ) < (q : ℝ) + 1 := by
    have h2 := (abs_lt.mp habs).2
    nlinarith
  have hp0 : 0 ≤ p := by
    have : (-1 : ℤ) < p := by exact_mod_cast hp_lo
    omega
  have hpN : p ≤ (N : ℤ) := by
    have : p < q + 1 := by exact_mod_cast hp_hi
    omega
  exact ⟨p, q, hq1, hqN, hp0, hpN, habs⟩

/-- Quadratic irrationality lower bound for `φ = √2`:
for all `(y₀, y₁) ∈ ℤ² \ {(0, 0)}`, `|y₁ - √2 y₀| · |y₁ + √2 y₀| ≥ 1`. -/
lemma sqrt2_quad_lower (y : Fin 2 → ℤ) (hy : y ≠ 0) :
    (1 : ℝ) ≤ |(y 1 : ℝ) - phi * (y 0 : ℝ)| * |(y 1 : ℝ) + phi * (y 0 : ℝ)| := by
  rw [← abs_mul]
  have hprod : ((y 1 : ℝ) - phi * (y 0 : ℝ)) * ((y 1 : ℝ) + phi * (y 0 : ℝ)) =
      (((y 1) ^ 2 - 2 * (y 0) ^ 2 : ℤ) : ℝ) := by
    unfold phi
    push_cast
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [hprod]
  have hne : (y 1) ^ 2 - 2 * (y 0) ^ 2 ≠ 0 := by
    intro hzero
    by_cases hy0 : y 0 = 0
    · have hy1 : y 1 = 0 := sq_eq_zero_iff.mp (by rw [hy0] at hzero; linarith)
      apply hy
      ext i
      fin_cases i <;> assumption
    · have hq : ((y 1 : ℚ) / (y 0 : ℚ)) ^ 2 = 2 := by
        have hy0q : (y 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy0
        field_simp [hy0q]
        have : ((y 1 : ℚ) ^ 2 - 2 * (y 0 : ℚ) ^ 2) = 0 := by exact_mod_cast hzero
        linarith
      exact rat_sq_ne_2 ((y 1 : ℚ) / (y 0 : ℚ)) hq
  have habs_int : (1 : ℤ) ≤ |(y 1) ^ 2 - 2 * (y 0) ^ 2| := Int.one_le_abs hne
  exact_mod_cast habs_int

/-! ### 4. Core Exclusion Lemmas (Both Sup-Norm and Euclidean Norm) -/

/-- Shared lower bound on `supNorm (Θ₀ x - y)` when `y ≠ 0` and `supNorm (Θ₀ x - y) < 1/2`. -/
lemma lower_bound_of_nonzero_y {x y : Fin 2 → ℤ} (hy : y ≠ 0) {M : ℝ}
    (hMx : supNorm (intToReal2 x) ≤ M)
    (hzeta : supNorm (Θ₀.mulVec (intToReal2 x) - intToReal2 y) < 1 / 2) :
    1 / 2 < eps * phi * (1 + lam) * M ∧
    1 / (2 * eps * phi * (1 + phi) ^ 2 * (1 + lam) * M) ≤
      supNorm (Θ₀.mulVec (intToReal2 x) - intToReal2 y) := by
  set ζ := supNorm (Θ₀.mulVec (intToReal2 x) - intToReal2 y)
  set t : ℝ := (x 0 : ℝ) - lam * (x 1 : ℝ)
  have hφ1 : 1 < phi := by unfold phi; linarith [sqrt2_bounds.1]
  have hlam0 : 0 < lam := lam_bounds.1
  have hMx0 : |(x 0 : ℝ)| ≤ M := le_trans (le_max_left _ _) hMx
  have hMx1 : |(x 1 : ℝ)| ≤ M := le_trans (le_max_right _ _) hMx
  have hMnn : 0 ≤ M := le_trans (abs_nonneg _) hMx0
  have ht : |t| ≤ (1 + lam) * M := by
    have h1 : |t| ≤ |(x 0 : ℝ)| + |lam * (x 1 : ℝ)| := abs_sub _ _
    rw [abs_mul, abs_of_pos hlam0] at h1
    nlinarith
  have hζ0 : |eps * t - (y 0 : ℝ)| ≤ ζ := by
    simp [ζ, supNorm, Θ₀_mulVec, intToReal2, t]
  have hζ1 : |eps * phi * t - (y 1 : ℝ)| ≤ ζ := by
    simp [ζ, supNorm, Θ₀_mulVec, intToReal2, t]
  have heps_t : eps * |t| ≤ eps * (1 + lam) * M := by nlinarith [eps_pos, ht]
  have heps_phi_t : eps * phi * |t| ≤ eps * phi * (1 + lam) * M := by
    nlinarith [mul_pos eps_pos phi_pos, ht]
  have hy0_ub : |(y 0 : ℝ)| < eps * phi * (1 + lam) * M + 1 / 2 := by
    have h1 : |(y 0 : ℝ)| ≤ |eps * t - (y 0 : ℝ)| + eps * |t| := by
      have htri := abs_sub_le (y 0 : ℝ) (eps * t) 0
      rw [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_pos eps_pos] at htri
      exact htri
    have h2 : eps * (1 + lam) * M ≤ eps * phi * (1 + lam) * M := by
      have hnn : 0 ≤ eps * (1 + lam) * M := by positivity [eps_pos, hlam0, hMnn]
      nlinarith [hφ1, hnn]
    linarith [h1, h2, heps_t, hζ0, hzeta]
  have hy1_ub : |(y 1 : ℝ)| < eps * phi * (1 + lam) * M + 1 / 2 := by
    have h1 : |(y 1 : ℝ)| ≤ |eps * phi * t - (y 1 : ℝ)| + eps * phi * |t| := by
      have htri := abs_sub_le (y 1 : ℝ) (eps * phi * t) 0
      rw [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_pos (mul_pos eps_pos phi_pos)] at htri
      exact htri
    linarith [h1, heps_phi_t, hζ1, hzeta]
  have hymax : (1 : ℝ) ≤ max |(y 0 : ℝ)| |(y 1 : ℝ)| := by
    by_cases h0 : y 0 = 0
    · have h1 : y 1 ≠ 0 := by
        intro h1; apply hy; ext i; fin_cases i <;> assumption
      have : (1 : ℤ) ≤ |y 1| := Int.one_le_abs h1
      exact le_trans (by exact_mod_cast this) (le_max_right _ _)
    · have : (1 : ℤ) ≤ |y 0| := Int.one_le_abs h0
      exact le_trans (by exact_mod_cast this) (le_max_left _ _)
  have hhalf : 1 / 2 < eps * phi * (1 + lam) * M := by
    have : max |(y 0 : ℝ)| |(y 1 : ℝ)| < eps * phi * (1 + lam) * M + 1 / 2 :=
      max_lt hy0_ub hy1_ub
    linarith
  have hMpos : 0 < M := by
    by_contra hle
    have hM0 : M = 0 := le_antisymm (not_lt.mp hle) hMnn
    rw [hM0] at hhalf; linarith
  have hy0_2 : |(y 0 : ℝ)| < 2 * eps * phi * (1 + lam) * M := by linarith
  have hy1_2 : |(y 1 : ℝ)| < 2 * eps * phi * (1 + lam) * M := by linarith
  have hplus_ub : |(y 1 : ℝ) + phi * (y 0 : ℝ)| ≤ 2 * eps * phi * (1 + phi) * (1 + lam) * M := by
    have htri : |(y 1 : ℝ) + phi * (y 0 : ℝ)| ≤ |(y 1 : ℝ)| + |phi * (y 0 : ℝ)| := abs_add_le _ _
    rw [abs_mul, abs_of_pos phi_pos] at htri
    nlinarith [phi_pos, hy0_2, hy1_2]
  have hquad := sqrt2_quad_lower y hy
  have hdiff_id : (y 1 : ℝ) - phi * (y 0 : ℝ) =
      phi * (eps * t - (y 0 : ℝ)) - (eps * phi * t - (y 1 : ℝ)) := by ring
  have hdiff_ub : |(y 1 : ℝ) - phi * (y 0 : ℝ)| ≤ (1 + phi) * ζ := by
    rw [hdiff_id]
    have htri := abs_sub (phi * (eps * t - (y 0 : ℝ))) (eps * phi * t - (y 1 : ℝ))
    rw [abs_mul, abs_of_pos phi_pos] at htri
    nlinarith [phi_pos, hζ0, hζ1]
  have hdenom_pos : 0 < 2 * eps * phi * (1 + phi) ^ 2 * (1 + lam) * M := by
    positivity [eps_pos, phi_pos, hlam0, hMpos]
  have hprod_le : 1 ≤ ((1 + phi) * ζ) * (2 * eps * phi * (1 + phi) * (1 + lam) * M) := by
    calc (1 : ℝ) ≤ |(y 1 : ℝ) - phi * (y 0 : ℝ)| * |(y 1 : ℝ) + phi * (y 0 : ℝ)| := hquad
      _ ≤ ((1 + phi) * ζ) * (2 * eps * phi * (1 + phi) * (1 + lam) * M) := by
        exact mul_le_mul hdiff_ub hplus_ub (abs_nonneg _)
          (mul_nonneg (by linarith [phi_pos]) (le_trans (abs_nonneg _) hζ0))
  refine ⟨hhalf, ?_⟩
  rw [div_le_iff₀ hdenom_pos]
  linarith

lemma natAbs_cast_real (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Key exclusion lemma for `supNorm`: any `(x, y)` with `x ≠ 0` and `y ≠ 0` is strictly beaten
by some `(x', 0)` with `x' ≠ 0` and `supNorm x' ≤ supNorm x`. -/
lemma exclude_nonzero_y_supNorm (x y : Fin 2 → ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ x' : Fin 2 → ℤ, x' ≠ 0 ∧
      supNorm (intToReal2 x') ≤ supNorm (intToReal2 x) ∧
      supNorm (Θ₀.mulVec (intToReal2 x')) <
        supNorm (Θ₀.mulVec (intToReal2 x) - intToReal2 y) := by
  set M := supNorm (intToReal2 x)
  set ζ := supNorm (Θ₀.mulVec (intToReal2 x) - intToReal2 y)
  have hM_ge_one : (1 : ℝ) ≤ M := by
    dsimp [M, supNorm, intToReal2]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := by intro h1; apply hx; ext i; fin_cases i <;> assumption
      have : (1 : ℤ) ≤ |x 1| := Int.one_le_abs h1
      exact le_trans (by exact_mod_cast this) (le_max_right _ _)
    · have : (1 : ℤ) ≤ |x 0| := Int.one_le_abs h0
      exact le_trans (by exact_mod_cast this) (le_max_left _ _)
  have heps_ub : eps < 0.075 := by unfold eps; linarith [sqrt5_bounds.2]
  have hphi_ub : phi < 1.5 := sqrt2_bounds.2
  have hphi_ge1 : 1 ≤ phi := by unfold phi; linarith [sqrt2_bounds.1]
  have hlam_ub : 1 + lam < 1.75 := by unfold lam; linarith [sqrt3_bounds.2]
  by_cases hbig : 1 / 2 ≤ ζ
  · refine ⟨![1, 0], ?_, ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · simpa [supNorm, intToReal2] using hM_ge_one
    · have hval : supNorm (Θ₀.mulVec (intToReal2 ![1, 0])) = eps * phi := by
        simp only [supNorm, Θ₀_mulVec, intToReal2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_one, Int.cast_zero, mul_zero, sub_zero, mul_one]
        rw [abs_of_pos eps_pos, abs_of_pos (mul_pos eps_pos phi_pos)]
        exact max_eq_right (le_mul_of_one_le_right (le_of_lt eps_pos) hphi_ge1)
      rw [hval]
      nlinarith [eps_pos, phi_pos, heps_ub, hphi_ub, hbig]
  · push Not at hbig
    have ⟨_, hζ_lb⟩ := lower_bound_of_nonzero_y hy (le_refl M) hbig
    let N : ℕ := max (x 0).natAbs (x 1).natAbs
    have hMN : (N : ℝ) = M := by
      dsimp [N, M, supNorm, intToReal2]
      push_cast
      rw [natAbs_cast_real, natAbs_cast_real]
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ (N : ℝ) := by rwa [hMN]
      exact_mod_cast this
    obtain ⟨p, q, hq1, hqN, hp0, hpN, hdir⟩ := dirichlet_approx_unit N hN1
    refine ⟨![p, q], ?_, ?_, ?_⟩
    · intro h
      have h1 : q = 0 := by simpa using congrFun h 1
      omega
    · rw [← hMN]
      dsimp [supNorm, intToReal2]
      apply max_le
      · rw [abs_of_nonneg (by exact_mod_cast hp0)]; exact_mod_cast hpN
      · rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ q by omega))]; exact_mod_cast hqN
    · have hval : supNorm (Θ₀.mulVec (intToReal2 ![p, q])) =
          eps * phi * |(p : ℝ) - lam * (q : ℝ)| := by
        simp only [supNorm, Θ₀_mulVec, intToReal2, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [abs_mul, abs_mul, abs_of_pos eps_pos, abs_of_pos (mul_pos eps_pos phi_pos)]
        apply max_eq_right
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (le_of_lt eps_pos) hphi_ge1) (abs_nonneg _)
      rw [hval]
      have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM_ge_one
      have hstrict : eps * phi * |(p : ℝ) - lam * (q : ℝ)| < eps * phi / M := by
        rw [← hMN, div_eq_mul_inv]
        have h1 : |(p : ℝ) - lam * (q : ℝ)| < (N : ℝ)⁻¹ := by simpa [one_div] using hdir
        exact mul_lt_mul_of_pos_left h1 (mul_pos eps_pos phi_pos)
      have hconst : 2 * (eps * phi) ^ 2 * (1 + phi) ^ 2 * (1 + lam) < 1 := by
        have h1 : eps * phi < 0.1125 := by nlinarith [eps_pos, phi_pos, heps_ub, hphi_ub]
        have h2 : (1 + phi) ^ 2 < 6.25 := by nlinarith [phi_pos, hphi_ub]
        have h3 : (eps * phi) ^ 2 < 0.015 := by
          nlinarith [mul_pos eps_pos phi_pos, h1]
        have h4 : 2 * (eps * phi) ^ 2 * (1 + phi) ^ 2 < 0.2 := by
          nlinarith [sq_nonneg (eps * phi), sq_nonneg (1 + phi), h2, h3]
        nlinarith [sq_nonneg (eps * phi), sq_nonneg (1 + phi), lam_bounds.1, h4, hlam_ub]
      have hcmp : eps * phi / M < 1 / (2 * eps * phi * (1 + phi) ^ 2 * (1 + lam) * M) := by
        have hden : 0 < 2 * eps * phi * (1 + phi) ^ 2 * (1 + lam) * M := by
          positivity [eps_pos, phi_pos, lam_bounds.1, hMpos]
        rw [div_lt_div_iff₀ hMpos hden]
        nlinarith [hconst, hMpos]
      exact lt_of_lt_of_le (lt_trans hstrict hcmp) hζ_lb

/-- Helper: `⌊u⌋ ≥ u / 2` for every real `u ≥ 1`. -/
lemma nat_floor_ge_half {u : ℝ} (hu : 1 ≤ u) : u / 2 ≤ (Nat.floor u : ℝ) := by
  by_cases h2 : u < 2
  · have h1 : 1 ≤ Nat.floor u := Nat.le_floor (by exact_mod_cast hu)
    have h1r : (1 : ℝ) ≤ (Nat.floor u : ℝ) := by exact_mod_cast h1
    linarith
  · push Not at h2
    have hlt := Nat.lt_floor_add_one u
    linarith

/-- Key exclusion lemma for `euclNorm`: any `(x, y)` with `x ≠ 0` and `y ≠ 0` is strictly beaten
by some `(x', 0)` with `x' ≠ 0` and `euclNorm x' ≤ euclNorm x`. -/
lemma exclude_nonzero_y_euclNorm (x y : Fin 2 → ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ x' : Fin 2 → ℤ, x' ≠ 0 ∧
      euclNorm (intToReal2 x') ≤ euclNorm (intToReal2 x) ∧
      euclNorm (Θ₀.mulVec (intToReal2 x')) <
        euclNorm (Θ₀.mulVec (intToReal2 x) - intToReal2 y) := by
  set M := euclNorm (intToReal2 x)
  set ζ := euclNorm (Θ₀.mulVec (intToReal2 x) - intToReal2 y)
  have hsup_le_eucl : ∀ v : Fin 2 → ℝ, supNorm v ≤ euclNorm v := by
    intro v
    dsimp [supNorm, euclNorm]
    apply max_le
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
  have hM_ge_one : (1 : ℝ) ≤ M := by
    have hsup1 : (1 : ℝ) ≤ supNorm (intToReal2 x) := by
      dsimp [supNorm, intToReal2]
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := by intro h1; apply hx; ext i; fin_cases i <;> assumption
        have : (1 : ℤ) ≤ |x 1| := Int.one_le_abs h1
        exact le_trans (by exact_mod_cast this) (le_max_right _ _)
      · have : (1 : ℤ) ≤ |x 0| := Int.one_le_abs h0
        exact le_trans (by exact_mod_cast this) (le_max_left _ _)
    exact le_trans hsup1 (hsup_le_eucl _)
  have heps_ub : eps < 0.075 := by unfold eps; linarith [sqrt5_bounds.2]
  have hphi_ub : phi < 1.5 := sqrt2_bounds.2
  have hlam_ub : 1 + lam < 1.75 := by unfold lam; linarith [sqrt3_bounds.2]
  have h3_ub : Real.sqrt 3 < 1.75 := sqrt3_bounds.2
  have hΘ_eucl : ∀ v : Fin 2 → ℝ,
      euclNorm (Θ₀.mulVec v) = eps * Real.sqrt 3 * |v 0 - lam * v 1| := by
    intro v
    dsimp [euclNorm]
    simp only [Θ₀_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq2 : phi ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hfactor : (eps * (v 0 - lam * v 1)) ^ 2 + (eps * phi * (v 0 - lam * v 1)) ^ 2 =
        3 * (eps * (v 0 - lam * v 1)) ^ 2 := by
      calc (eps * (v 0 - lam * v 1)) ^ 2 + (eps * phi * (v 0 - lam * v 1)) ^ 2
          = (1 + phi ^ 2) * (eps * (v 0 - lam * v 1)) ^ 2 := by ring
        _ = 3 * (eps * (v 0 - lam * v 1)) ^ 2 := by rw [hsq2]; norm_num
    rw [hfactor, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq_eq_abs,
      abs_mul, abs_of_pos eps_pos]
    ring
  by_cases hbig : 1 / 2 ≤ ζ
  · refine ⟨![1, 0], ?_, ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · have h1 : euclNorm (intToReal2 ![1, 0]) = 1 := by
        simp [euclNorm, intToReal2]
      rw [h1]; exact hM_ge_one
    · rw [hΘ_eucl]
      simp only [intToReal2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
        mul_zero, sub_zero, abs_one, mul_one]
      nlinarith [eps_pos, Real.sqrt_nonneg 3, heps_ub, h3_ub, hbig]
  · push Not at hbig
    have hsup_zeta : supNorm (Θ₀.mulVec (intToReal2 x) - intToReal2 y) < 1 / 2 :=
      lt_of_le_of_lt (hsup_le_eucl _) hbig
    have ⟨hhalf, hζ_sup_lb⟩ := lower_bound_of_nonzero_y hy (hsup_le_eucl _) hsup_zeta
    have hζ_lb : 1 / (2 * eps * phi * (1 + phi) ^ 2 * (1 + lam) * M) ≤ ζ :=
      le_trans hζ_sup_lb (hsup_le_eucl _)
    have hM_gt2 : 2 < M := by
      have hc : eps * phi * (1 + lam) < 0.2 := by
        have h1 : eps * phi < 0.1125 := by nlinarith [eps_pos, phi_pos, heps_ub, hphi_ub]
        nlinarith [eps_pos, phi_pos, lam_bounds.1, h1, hlam_ub]
      nlinarith [hhalf, hM_ge_one]
    have hu_ge1 : 1 ≤ M / Real.sqrt 2 := by
      rw [one_le_div (by positivity : (0 : ℝ) < Real.sqrt 2)]
      linarith [sqrt2_bounds.2, hM_gt2]
    let N : ℕ := Nat.floor (M / Real.sqrt 2)
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hu_ge1)
    have hN_le : (N : ℝ) ≤ M / Real.sqrt 2 :=
      Nat.floor_le (by positivity)
    have hN_ge : M / (2 * Real.sqrt 2) ≤ (N : ℝ) := by
      have h1 := nat_floor_ge_half hu_ge1
      rw [div_div, mul_comm (Real.sqrt 2) 2] at h1
      exact h1
    obtain ⟨p, q, hq1, hqN, hp0, hpN, hdir⟩ := dirichlet_approx_unit N hN1
    refine ⟨![p, q], ?_, ?_, ?_⟩
    · intro h
      have h1 : q = 0 := by simpa using congrFun h 1
      omega
    · dsimp [euclNorm, intToReal2]
      have hp_le : (p : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        have h1 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
        have h2 : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN
        nlinarith
      have hq_le : (q : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        have h1 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ q by omega)
        have h2 : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
        nlinarith
      have hNsq : 2 * (N : ℝ) ^ 2 ≤ M ^ 2 := by
        have h2pos : (0 : ℝ) < Real.sqrt 2 := by positivity
        have hmul : (N : ℝ) * Real.sqrt 2 ≤ M := (le_div_iff₀ h2pos).mp hN_le
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hnn : 0 ≤ (N : ℝ) * Real.sqrt 2 := by positivity
        calc 2 * (N : ℝ) ^ 2 = ((N : ℝ) * Real.sqrt 2) ^ 2 := by
              linear_combination -(N : ℝ) ^ 2 * hsq2
          _ ≤ M ^ 2 := by nlinarith [hmul, hnn]
      have hMnn : 0 ≤ M := le_trans (by norm_num) hM_ge_one
      calc Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
          ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = M := Real.sqrt_sq hMnn
    · rw [hΘ_eucl]
      simp only [intToReal2, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM_ge_one
      have hinv : 1 / (N : ℝ) ≤ 2 * Real.sqrt 2 / M := by
        rw [div_le_div_iff₀ hNpos hMpos]
        have h2pos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
        have := (div_le_iff₀ h2pos).mp hN_ge
        linarith
      have hstrict : eps * Real.sqrt 3 * |(p : ℝ) - lam * (q : ℝ)| <
          eps * Real.sqrt 3 * (2 * Real.sqrt 2) / M := by
        have hlt1 : |(p : ℝ) - lam * (q : ℝ)| < 2 * Real.sqrt 2 / M := lt_of_lt_of_le hdir hinv
        have hpos : 0 < eps * Real.sqrt 3 := mul_pos eps_pos (by positivity)
        calc eps * Real.sqrt 3 * |(p : ℝ) - lam * (q : ℝ)|
            < eps * Real.sqrt 3 * (2 * Real.sqrt 2 / M) := mul_lt_mul_of_pos_left hlt1 hpos
          _ = eps * Real.sqrt 3 * (2 * Real.sqrt 2) / M := by ring
      have hconst : (eps * Real.sqrt 3 * (2 * Real.sqrt 2)) *
          (2 * eps * phi * (1 + phi) ^ 2 * (1 + lam)) < 1 := by
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hprod_eq : (eps * Real.sqrt 3 * (2 * Real.sqrt 2)) *
            (2 * eps * phi * (1 + phi) ^ 2 * (1 + lam)) =
            (2 / 45 : ℝ) * Real.sqrt 3 * (1 + phi) ^ 2 * (1 + lam) := by
          unfold eps phi
          calc (Real.sqrt 5 / 30 * Real.sqrt 3 * (2 * Real.sqrt 2)) *
                (2 * (Real.sqrt 5 / 30) * Real.sqrt 2 * (1 + Real.sqrt 2) ^ 2 * (1 + lam))
              = (4 / 900 : ℝ) * (Real.sqrt 5) ^ 2 * (Real.sqrt 2) ^ 2 * Real.sqrt 3 *
                  (1 + Real.sqrt 2) ^ 2 * (1 + lam) := by ring
            _ = (2 / 45 : ℝ) * Real.sqrt 3 * (1 + Real.sqrt 2) ^ 2 * (1 + lam) := by
              rw [hsq5, hsq2]; ring
        rw [hprod_eq]
        have h1 : (1 + phi) ^ 2 < 6.25 := by nlinarith [phi_pos, hphi_ub]
        have h2 : (2 / 45 : ℝ) * Real.sqrt 3 < 0.08 := by linarith [h3_ub]
        have h3 : (2 / 45 : ℝ) * Real.sqrt 3 * (1 + phi) ^ 2 < 0.5 := by
          nlinarith [Real.sqrt_nonneg 3, phi_pos, h1, h2]
        nlinarith [Real.sqrt_nonneg 3, phi_pos, lam_bounds.1, h3, hlam_ub]
      have hcmp : eps * Real.sqrt 3 * (2 * Real.sqrt 2) / M <
          1 / (2 * eps * phi * (1 + phi) ^ 2 * (1 + lam) * M) := by
        have hden : 0 < 2 * eps * phi * (1 + phi) ^ 2 * (1 + lam) * M := by
          positivity [eps_pos, phi_pos, lam_bounds.1, hMpos]
        rw [div_lt_div_iff₀ hMpos hden]
        nlinarith [hconst, hMpos]
      exact lt_of_lt_of_le (lt_trans hstrict hcmp) hζ_lb

/-! ### 5. Unified Sequence Construction & Tail Span Dimension = 2 -/

/-- Axiomatized properties of a norm pair `(normX, normY)` on `ℝ²` (instantiated below
for both `supNorm` and `euclNorm`). -/
structure GoodNormPair where
  normX : (Fin 2 → ℝ) → ℝ
  normY : (Fin 2 → ℝ) → ℝ
  key : (Fin 2 → ℤ) → ℕ
  C_Y : ℝ
  C_Y_pos : 0 < C_Y
  normX_zero : normX 0 = 0
  normX_pos_of_ne : ∀ v, v ≠ 0 → 0 < normX v
  normX_smul : ∀ (c : ℝ) (v : Fin 2 → ℝ), normX (c • v) = |c| * normX v
  normY_smul : ∀ (c : ℝ) (v : Fin 2 → ℝ), normY (c • v) = |c| * normY v
  normY_neg : ∀ v, normY (-v) = normY v
  normY_unit0 : normY (intToReal2 ![1, 0]) = 1
  normY_unit1 : normY (intToReal2 ![0, 1]) = 1
  normY_int_ge_one : ∀ y : Fin 2 → ℤ, y ≠ 0 → 1 ≤ normY (intToReal2 y)
  normY_Θ₀_eq : ∀ x : Fin 2 → ℤ,
    normY (Θ₀.mulVec (intToReal2 x)) = C_Y * |(x 0 : ℝ) - lam * (x 1 : ℝ)|
  key_le_iff : ∀ x x' : Fin 2 → ℤ,
    key x ≤ key x' ↔ normX (intToReal2 x) ≤ normX (intToReal2 x')
  key_finite : ∀ k : ℕ, { x : Fin 2 → ℤ | key x ≤ k }.Finite
  exclude_nonzero_y : ∀ x y : Fin 2 → ℤ, x ≠ 0 → y ≠ 0 →
    ∃ x' : Fin 2 → ℤ, x' ≠ 0 ∧
      normX (intToReal2 x') ≤ normX (intToReal2 x) ∧
      normY (Θ₀.mulVec (intToReal2 x')) < normY (Θ₀.mulVec (intToReal2 x) - intToReal2 y)

namespace GoodNormPair

lemma key_lt_iff (P : GoodNormPair) (x x' : Fin 2 → ℤ) :
    P.key x < P.key x' ↔ P.normX (intToReal2 x) < P.normX (intToReal2 x') := by
  rw [← not_le, ← not_le, P.key_le_iff]

lemma key_eq_iff (P : GoodNormPair) (x x' : Fin 2 → ℤ) :
    P.key x = P.key x' ↔ P.normX (intToReal2 x) = P.normX (intToReal2 x') := by
  rw [le_antisymm_iff, le_antisymm_iff, P.key_le_iff, P.key_le_iff]

/-- Every best approximation vector of `Θ₀` has `x ≠ 0` and `y = 0`. -/
lemma bestApprox_x_ne_zero_and_y_eq_zero (P : GoodNormPair) {z : (Fin 2 → ℤ) × (Fin 2 → ℤ)}
    (hz : IsBestApprox Θ₀ P.normX P.normY z) : z.1 ≠ 0 ∧ z.2 = 0 := by
  have hx : z.1 ≠ 0 := by
    intro hx0
    have hy0 : z.2 ≠ 0 := by
      intro hy0; apply hz.1; exact Prod.ext hx0 hy0
    have hnormy : 1 ≤ P.normY (Θ₀.mulVec (intToReal2 z.1) - intToReal2 z.2) := by
      have : Θ₀.mulVec (intToReal2 z.1) - intToReal2 z.2 = -intToReal2 z.2 := by
        rw [hx0, intToReal2_zero, Matrix.mulVec_zero, zero_sub]
      rw [this, P.normY_neg]
      exact P.normY_int_ge_one z.2 hy0
    let za : (Fin 2 → ℤ) × (Fin 2 → ℤ) := (0, ![1, 0])
    let zb : (Fin 2 → ℤ) × (Fin 2 → ℤ) := (0, ![0, 1])
    have hza : za = 0 ∨ za = z ∨ za = -z := by
      apply hz.2 za
      · simp [za, hx0]
      · have : Θ₀.mulVec (intToReal2 za.1) - intToReal2 za.2 = -intToReal2 ![1, 0] := by
          change Θ₀.mulVec (intToReal2 0) - intToReal2 ![1, 0] = -intToReal2 ![1, 0]
          rw [intToReal2_zero, Matrix.mulVec_zero, zero_sub]
        rw [this, P.normY_neg, P.normY_unit0]
        exact hnormy
    have hzb : zb = 0 ∨ zb = z ∨ zb = -z := by
      apply hz.2 zb
      · simp [zb, hx0]
      · have : Θ₀.mulVec (intToReal2 zb.1) - intToReal2 zb.2 = -intToReal2 ![0, 1] := by
          change Θ₀.mulVec (intToReal2 0) - intToReal2 ![0, 1] = -intToReal2 ![0, 1]
          rw [intToReal2_zero, Matrix.mulVec_zero, zero_sub]
        rw [this, P.normY_neg, P.normY_unit1]
        exact hnormy
    have hza0 : za ≠ 0 := by
      intro h; have := congrFun (congrArg Prod.snd h) 0; simp [za] at this
    have hzb0 : zb ≠ 0 := by
      intro h; have := congrFun (congrArg Prod.snd h) 1; simp [zb] at this
    rcases hza.resolve_left hza0 with ha | ha <;> rcases hzb.resolve_left hzb0 with hb | hb
    · have : za = zb := ha.trans hb.symm
      have := congrFun (congrArg Prod.snd this) 0; simp [za, zb] at this
    · have : za = -zb := by rw [ha, hb]; simp
      have := congrFun (congrArg Prod.snd this) 0; simp [za, zb] at this
    · have : za = -zb := by rw [ha, hb]
      have := congrFun (congrArg Prod.snd this) 0; simp [za, zb] at this
    · have : za = zb := ha.trans hb.symm
      have := congrFun (congrArg Prod.snd this) 0; simp [za, zb] at this
  have hy : z.2 = 0 := by
    by_contra hyne
    obtain ⟨x', hx', hleX, hltY⟩ := P.exclude_nonzero_y z.1 z.2 hx hyne
    have hmem : ((x', (0 : Fin 2 → ℤ)) : (Fin 2 → ℤ) × (Fin 2 → ℤ)) = 0 ∨
        (x', (0 : Fin 2 → ℤ)) = z ∨ (x', (0 : Fin 2 → ℤ)) = -z := by
      apply hz.2 (x', 0) hleX
      rw [intToReal2_zero, sub_zero]
      exact le_of_lt hltY
    rcases hmem with h0 | heq | hneg
    · exact hx' (congrArg Prod.fst h0)
    · exact hyne (congrArg Prod.snd heq).symm
    · have : (0 : Fin 2 → ℤ) = -z.2 := congrArg Prod.snd hneg
      exact hyne (neg_eq_zero.mp this.symm)
  exact ⟨hx, hy⟩

/-- Two best approximations with the same norm are equal up to sign. -/
lemma bestApprox_unique_of_key_eq (P : GoodNormPair)
    {z z' : (Fin 2 → ℤ) × (Fin 2 → ℤ)}
    (hz : IsBestApprox Θ₀ P.normX P.normY z)
    (hz' : IsBestApprox Θ₀ P.normX P.normY z')
    (hk : P.key z.1 = P.key z'.1) : z' = z ∨ z' = -z := by
  have hM : P.normX (intToReal2 z.1) = P.normX (intToReal2 z'.1) := (P.key_eq_iff _ _).mp hk
  rcases le_total
      (P.normY (Θ₀.mulVec (intToReal2 z'.1) - intToReal2 z'.2))
      (P.normY (Θ₀.mulVec (intToReal2 z.1) - intToReal2 z.2)) with hle | hle
  · exact (hz.2 z' (le_of_eq hM.symm) hle).resolve_left hz'.1
  · rcases (hz'.2 z (le_of_eq hM) hle).resolve_left hz.1 with heq | hneg
    · exact Or.inl heq.symm
    · exact Or.inr (by rw [hneg]; simp)

/-- Equal error for `(x, 0)` and `(x', 0)` forces `x' = ± x`. -/
lemma eq_or_neg_of_abs_sub_lam_eq {x x' : Fin 2 → ℤ}
    (h : |(x' 0 : ℝ) - lam * (x' 1 : ℝ)| = |(x 0 : ℝ) - lam * (x 1 : ℝ)|) :
    x' = x ∨ x' = -x := by
  rcases abs_eq_abs.mp h with h1 | h2
  · left
    by_contra hne
    have hdiff : x' - x ≠ 0 := sub_ne_zero.mpr hne
    have hzero : ((x' - x) 0 : ℝ) - lam * ((x' - x) 1 : ℝ) = 0 := by
      simp only [Pi.sub_apply, Int.cast_sub]; linarith
    exact int_sub_lam_mul_ne_zero hdiff hzero
  · right
    by_contra hne
    have hsum : x' + x ≠ 0 := by
      intro h0; exact hne (eq_neg_of_add_eq_zero_left h0)
    have hzero : ((x' + x) 0 : ℝ) - lam * ((x' + x) 1 : ℝ) = 0 := by
      simp only [Pi.add_apply, Int.cast_add]; linarith
    exact int_sub_lam_mul_ne_zero hsum hzero

/-- The set of keys `k = P.key z.1` attained by best approximation vectors of `Θ₀`. -/
def bestKeys (P : GoodNormPair) : Set ℕ :=
  { k : ℕ | ∃ z, IsBestApprox Θ₀ P.normX P.normY z ∧ P.key z.1 = k }

/-- `bestKeys P` is infinite: for every `R : ℕ`, there exists a best approximation vector
with `key > R`. -/
lemma bestKeys_infinite (P : GoodNormPair) : (P.bestKeys).Infinite := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro R
  let F : Set (Fin 2 → ℤ) := { x : Fin 2 → ℤ | x ≠ 0 ∧ P.key x ≤ R }
  have hF_fin : F.Finite := (P.key_finite R).subset (fun _ hx => hx.2)
  let errs : Finset ℝ := hF_fin.toFinset.image (fun x => P.normY (Θ₀.mulVec (intToReal2 x)))
  let δ : ℝ := min 1 (if h : errs.Nonempty then errs.min' h else 1)
  have hδ_pos : 0 < δ := by
    apply lt_min (by norm_num)
    split_ifs with hne
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxF, rfl⟩
      have hxne : x ≠ 0 := ((hF_fin.mem_toFinset).mp hxF).1
      rw [P.normY_Θ₀_eq]
      exact mul_pos P.C_Y_pos (abs_pos.mpr (int_sub_lam_mul_ne_zero hxne))
    · norm_num
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_F : ∀ x ∈ F, δ ≤ P.normY (Θ₀.mulVec (intToReal2 x)) := by
    intro x hxF
    have hx_mem : P.normY (Θ₀.mulVec (intToReal2 x)) ∈ errs :=
      Finset.mem_image_of_mem _ (hF_fin.mem_toFinset.mpr hxF)
    have hne : errs.Nonempty := ⟨_, hx_mem⟩
    exact le_trans (min_le_right _ _) (by simp only [hne, dite_true]; exact Finset.min'_le _ _ hx_mem)
  have hex_good : ∃ k : ℕ, ∃ x : Fin 2 → ℤ, x ≠ 0 ∧ P.key x = k ∧
      P.normY (Θ₀.mulVec (intToReal2 x)) < δ := by
    let N : ℕ := max 1 (Nat.floor (P.C_Y / δ) + 1)
    have hN1 : 1 ≤ N := le_max_left _ _
    have hNgt : P.C_Y / δ < (N : ℝ) := by
      have h1 : P.C_Y / δ < (Nat.floor (P.C_Y / δ) + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have h2 : ((Nat.floor (P.C_Y / δ) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_max_right 1 (Nat.floor (P.C_Y / δ) + 1)
      linarith
    obtain ⟨p, q, hq1, _, _, _, hdir⟩ := dirichlet_approx_unit N hN1
    refine ⟨P.key ![p, q], ![p, q], ?_, rfl, ?_⟩
    · intro h
      have h1 : q = 0 := by simpa using congrFun h 1
      omega
    · rw [P.normY_Θ₀_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      calc P.C_Y * |(p : ℝ) - lam * (q : ℝ)|
          < P.C_Y * (1 / (N : ℝ)) := mul_lt_mul_of_pos_left hdir P.C_Y_pos
        _ = P.C_Y / (N : ℝ) := by ring
        _ < δ := by
          rw [div_lt_iff₀ hNpos]
          have := (div_lt_iff₀ hδ_pos).mp hNgt
          linarith
  let k_min : ℕ := Nat.find hex_good
  have hk_spec := Nat.find_spec hex_good
  have hk_min : ∀ k < k_min, ¬ ∃ x : Fin 2 → ℤ, x ≠ 0 ∧ P.key x = k ∧
      P.normY (Θ₀.mulVec (intToReal2 x)) < δ := fun k hk => Nat.find_min hex_good hk
  let G : Set (Fin 2 → ℤ) :=
    { x : Fin 2 → ℤ | x ≠ 0 ∧ P.key x = k_min ∧ P.normY (Θ₀.mulVec (intToReal2 x)) < δ }
  have hG_fin : G.Finite := (P.key_finite k_min).subset (fun _ hx => le_of_eq hx.2.1)
  have hG_ne : hG_fin.toFinset.Nonempty := by
    rcases hk_spec with ⟨x, hx⟩
    exact ⟨x, hG_fin.mem_toFinset.mpr hx⟩
  obtain ⟨x_star, hx_star_mem, hx_star_min⟩ :=
    hG_fin.toFinset.exists_min_image (fun x => P.normY (Θ₀.mulVec (intToReal2 x))) hG_ne
  have ⟨hx_ne, hx_key, hx_lt_δ⟩ := hG_fin.mem_toFinset.mp hx_star_mem
  have hk_gt_R : R < k_min := by
    by_contra hle
    have hmemF : x_star ∈ F := ⟨hx_ne, by omega⟩
    exact not_le_of_gt hx_lt_δ (hδ_le_F x_star hmemF)
  have hbest : IsBestApprox Θ₀ P.normX P.normY (x_star, 0) := by
    refine ⟨fun h => hx_ne (congrArg Prod.fst h), ?_⟩
    intro z' hleX hleY
    have hleY' : P.normY (Θ₀.mulVec (intToReal2 z'.1) - intToReal2 z'.2) ≤
        P.normY (Θ₀.mulVec (intToReal2 x_star)) := by
      simpa only [intToReal2_zero, sub_zero] using hleY
    by_cases hx'0 : z'.1 = 0
    · by_cases hy'0 : z'.2 = 0
      · exact Or.inl (Prod.ext hx'0 hy'0)
      · have h1 : 1 ≤ P.normY (Θ₀.mulVec (intToReal2 z'.1) - intToReal2 z'.2) := by
          have : Θ₀.mulVec (intToReal2 z'.1) - intToReal2 z'.2 = -intToReal2 z'.2 := by
            rw [hx'0, intToReal2_zero, Matrix.mulVec_zero, zero_sub]
          rw [this, P.normY_neg]
          exact P.normY_int_ge_one z'.2 hy'0
        linarith [hδ_le_one, hx_lt_δ, hleY']
    · by_cases hy'0 : z'.2 = 0
      · have hkey_le : P.key z'.1 ≤ k_min := by
          rw [← hx_key]; exact (P.key_le_iff _ _).mpr hleX
        have hY_z' : P.normY (Θ₀.mulVec (intToReal2 z'.1)) ≤
            P.normY (Θ₀.mulVec (intToReal2 x_star)) := by
          rwa [hy'0, intToReal2_zero, sub_zero] at hleY'
        have hkey_eq : P.key z'.1 = k_min := by
          by_contra hne
          exact hk_min (P.key z'.1) (lt_of_le_of_ne hkey_le hne)
            ⟨z'.1, hx'0, rfl, lt_of_le_of_lt hY_z' hx_lt_δ⟩
        have hz'_in_G : z'.1 ∈ hG_fin.toFinset :=
          hG_fin.mem_toFinset.mpr ⟨hx'0, hkey_eq, lt_of_le_of_lt hY_z' hx_lt_δ⟩
        have hY_ge : P.normY (Θ₀.mulVec (intToReal2 x_star)) ≤
            P.normY (Θ₀.mulVec (intToReal2 z'.1)) := hx_star_min z'.1 hz'_in_G
        have hY_eq : P.normY (Θ₀.mulVec (intToReal2 z'.1)) =
            P.normY (Θ₀.mulVec (intToReal2 x_star)) := le_antisymm hY_z' hY_ge
        rw [P.normY_Θ₀_eq, P.normY_Θ₀_eq] at hY_eq
        have habs_eq : |(z'.1 0 : ℝ) - lam * (z'.1 1 : ℝ)| =
            |(x_star 0 : ℝ) - lam * (x_star 1 : ℝ)| :=
          mul_left_cancel₀ (ne_of_gt P.C_Y_pos) hY_eq
        rcases eq_or_neg_of_abs_sub_lam_eq habs_eq with heq | hneg
        · exact Or.inr (Or.inl (Prod.ext heq hy'0))
        · exact Or.inr (Or.inr (Prod.ext hneg (by simp [hy'0])))
      · obtain ⟨x'', hx''_ne, hleX'', hltY''⟩ := P.exclude_nonzero_y z'.1 z'.2 hx'0 hy'0
        have hkey_le : P.key x'' ≤ k_min := by
          rw [← hx_key]; exact (P.key_le_iff _ _).mpr (le_trans hleX'' hleX)
        have hlt_star : P.normY (Θ₀.mulVec (intToReal2 x'')) <
            P.normY (Θ₀.mulVec (intToReal2 x_star)) := lt_of_lt_of_le hltY'' hleY'
        have hkey_eq : P.key x'' = k_min := by
          by_contra hne
          exact hk_min (P.key x'') (lt_of_le_of_ne hkey_le hne)
            ⟨x'', hx''_ne, rfl, lt_trans hlt_star hx_lt_δ⟩
        have hx''_in_G : x'' ∈ hG_fin.toFinset :=
          hG_fin.mem_toFinset.mpr ⟨hx''_ne, hkey_eq, lt_trans hlt_star hx_lt_δ⟩
        exact absurd hlt_star (not_lt_of_ge (hx_star_min x'' hx''_in_G))
  exact ⟨k_min, ⟨(x_star, 0), hbest, hx_key⟩, hk_gt_R⟩

/-- The canonical infinite sequence of best approximation vectors for `Θ₀` under norm pair `P`. -/
noncomputable def bestSeq (P : GoodNormPair) (ν : ℕ) : (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
  Classical.choose (Nat.nth_mem_of_infinite P.bestKeys_infinite ν)

lemma bestSeq_spec (P : GoodNormPair) (ν : ℕ) :
    IsBestApprox Θ₀ P.normX P.normY (P.bestSeq ν) ∧
    P.key (P.bestSeq ν).1 = Nat.nth (· ∈ P.bestKeys) ν :=
  Classical.choose_spec (Nat.nth_mem_of_infinite P.bestKeys_infinite ν)

lemma bestSeq_isBestApprox (P : GoodNormPair) (ν : ℕ) :
    IsBestApprox Θ₀ P.normX P.normY (P.bestSeq ν) :=
  (P.bestSeq_spec ν).1

lemma bestSeq_exhaustive (P : GoodNormPair) {w : (Fin 2 → ℤ) × (Fin 2 → ℤ)}
    (hw : IsBestApprox Θ₀ P.normX P.normY w) :
    ∃ ν : ℕ, w = P.bestSeq ν ∨ w = -(P.bestSeq ν) := by
  classical
  have hmem : P.key w.1 ∈ P.bestKeys := ⟨w, hw, rfl⟩
  let ν := Nat.count (· ∈ P.bestKeys) (P.key w.1)
  have hnth : Nat.nth (· ∈ P.bestKeys) ν = P.key w.1 := Nat.nth_count hmem
  have hkey_eq : P.key (P.bestSeq ν).1 = P.key w.1 := (P.bestSeq_spec ν).2.trans hnth
  exact ⟨ν, P.bestApprox_unique_of_key_eq (P.bestSeq_isBestApprox ν) hw hkey_eq⟩

lemma bestSeq_strictMono_M (P : GoodNormPair) :
    StrictMono (fun ν => P.normX (intToReal2 (P.bestSeq ν).1)) := by
  intro ν₁ ν₂ hlt
  rw [← P.key_lt_iff, (P.bestSeq_spec ν₁).2, (P.bestSeq_spec ν₂).2]
  exact Nat.nth_strictMono P.bestKeys_infinite hlt

lemma bestSeq_strictAnti_zeta (P : GoodNormPair) :
    StrictAnti (fun ν =>
      P.normY (Θ₀.mulVec (intToReal2 (P.bestSeq ν).1) - intToReal2 (P.bestSeq ν).2)) := by
  intro ν₁ ν₂ hlt
  have hMlt : P.normX (intToReal2 (P.bestSeq ν₁).1) < P.normX (intToReal2 (P.bestSeq ν₂).1) :=
    P.bestSeq_strictMono_M hlt
  by_contra hge
  push Not at hge
  have hmem := (P.bestSeq_isBestApprox ν₂).2 (P.bestSeq ν₁) (le_of_lt hMlt) hge
  rcases hmem.resolve_left (P.bestSeq_isBestApprox ν₁).1 with heq | hneg
  · rw [heq] at hMlt; exact lt_irrefl _ hMlt
  · have hM_eq : P.normX (intToReal2 (P.bestSeq ν₁).1) =
        P.normX (intToReal2 (P.bestSeq ν₂).1) := by
      have hx : intToReal2 (P.bestSeq ν₁).1 = (-1 : ℝ) • intToReal2 (P.bestSeq ν₂).1 := by
        ext i; simp [intToReal2, hneg]
      rw [hx, P.normX_smul]; simp
    exact lt_irrefl _ (hM_eq ▸ hMlt)

/-- The 2-dimensional coordinate subspace `V₂ = {v ∈ ℝ⁴ : v 2 = 0 ∧ v 3 = 0}`. -/
def V₂ : Submodule ℝ (Fin 4 → ℝ) where
  carrier := { v | v 2 = 0 ∧ v 3 = 0 }
  add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2]⟩

lemma finrank_V₂ : Module.finrank ℝ V₂ = 2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] V₂ :=
    { toFun := fun u => ⟨![u 0, u 1, 0, 0], ⟨rfl, rfl⟩⟩
      invFun := fun v => ![v.1 0, v.1 1]
      map_add' := fun u₁ u₂ => by
        ext i; fin_cases i <;> simp
      map_smul' := fun c u => by
        ext i; fin_cases i <;> simp
      left_inv := fun u => by
        ext i; fin_cases i <;> simp
      right_inv := fun v => by
        ext i
        fin_cases i
        · simp
        · simp
        · simpa using v.2.1.symm
        · simpa using v.2.2.symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- For every `ν₀ : ℕ`, the tail span `span_ℝ { z_ν : ν ≥ ν₀ }` has dimension exactly `2`. -/
lemma bestSeq_tail_finrank_eq_two (P : GoodNormPair) (ν₀ : ℕ) :
    Module.finrank ℝ
      (Submodule.span ℝ { v : Fin 4 → ℝ | ∃ ν ≥ ν₀, v = pairToR4 (P.bestSeq ν) }) = 2 := by
  set W := Submodule.span ℝ { v : Fin 4 → ℝ | ∃ ν ≥ ν₀, v = pairToR4 (P.bestSeq ν) }
  have hW_le : W ≤ V₂ := by
    rw [Submodule.span_le]
    rintro v ⟨ν, _, rfl⟩
    have hy0 := (P.bestApprox_x_ne_zero_and_y_eq_zero (P.bestSeq_isBestApprox ν)).2
    change pairToR4 (P.bestSeq ν) 2 = 0 ∧ pairToR4 (P.bestSeq ν) 3 = 0
    simp [pairToR4, hy0]
  have h_ub : Module.finrank ℝ W ≤ 2 := by
    rw [← finrank_V₂]
    exact Submodule.finrank_mono hW_le
  let u₀ : Fin 4 → ℝ := pairToR4 (P.bestSeq ν₀)
  let u₁ : Fin 4 → ℝ := pairToR4 (P.bestSeq (ν₀ + 1))
  have hu₀_mem : u₀ ∈ W := Submodule.subset_span ⟨ν₀, le_refl ν₀, rfl⟩
  have hu₁_mem : u₁ ∈ W := Submodule.subset_span ⟨ν₀ + 1, Nat.le_succ ν₀, rfl⟩
  have hli : LinearIndependent ℝ ![u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h01 : c 0 • u₀ + c 1 • u₁ = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have hx₀_ne : (P.bestSeq ν₀).1 ≠ 0 :=
      (P.bestApprox_x_ne_zero_and_y_eq_zero (P.bestSeq_isBestApprox ν₀)).1
    have hy₀_eq : (P.bestSeq ν₀).2 = 0 :=
      (P.bestApprox_x_ne_zero_and_y_eq_zero (P.bestSeq_isBestApprox ν₀)).2
    have hy₁_eq : (P.bestSeq (ν₀ + 1)).2 = 0 :=
      (P.bestApprox_x_ne_zero_and_y_eq_zero (P.bestSeq_isBestApprox (ν₀ + 1))).2
    have hc1 : c 1 = 0 := by
      by_contra h1ne
      set α : ℝ := -(c 0 / c 1)
      have hx_scale : intToReal2 (P.bestSeq (ν₀ + 1)).1 = α • intToReal2 (P.bestSeq ν₀).1 := by
        ext i
        fin_cases i
        · have hi : c 0 * ((P.bestSeq ν₀).1 0 : ℝ) + c 1 * ((P.bestSeq (ν₀ + 1)).1 0 : ℝ) = 0 := by
            have := congrFun h01 0
            simpa [u₀, u₁, pairToR4] using this
          change ((P.bestSeq (ν₀ + 1)).1 0 : ℝ) = α * ((P.bestSeq ν₀).1 0 : ℝ)
          dsimp only [α]
          field_simp [h1ne]; linarith
        · have hi : c 0 * ((P.bestSeq ν₀).1 1 : ℝ) + c 1 * ((P.bestSeq (ν₀ + 1)).1 1 : ℝ) = 0 := by
            have := congrFun h01 1
            simpa [u₀, u₁, pairToR4] using this
          change ((P.bestSeq (ν₀ + 1)).1 1 : ℝ) = α * ((P.bestSeq ν₀).1 1 : ℝ)
          dsimp only [α]
          field_simp [h1ne]; linarith
      have hM_lt : P.normX (intToReal2 (P.bestSeq ν₀).1) <
          P.normX (intToReal2 (P.bestSeq (ν₀ + 1)).1) :=
        P.bestSeq_strictMono_M (Nat.lt_succ_self ν₀)
      have hM0_pos : 0 < P.normX (intToReal2 (P.bestSeq ν₀).1) := by
        apply P.normX_pos_of_ne
        intro hzero
        apply hx₀_ne
        ext i
        have := congrFun hzero i
        dsimp [intToReal2] at this
        exact_mod_cast this
      have hα_gt1 : 1 < |α| := by
        rw [hx_scale, P.normX_smul] at hM_lt
        nlinarith
      have hζ_lt : P.normY (Θ₀.mulVec (intToReal2 (P.bestSeq (ν₀ + 1)).1)) <
          P.normY (Θ₀.mulVec (intToReal2 (P.bestSeq ν₀).1)) := by
        have hlt := P.bestSeq_strictAnti_zeta (Nat.lt_succ_self ν₀)
        dsimp only at hlt
        rwa [hy₀_eq, hy₁_eq, intToReal2_zero, sub_zero, sub_zero] at hlt
      have hζ0_pos : 0 < P.normY (Θ₀.mulVec (intToReal2 (P.bestSeq ν₀).1)) := by
        rw [P.normY_Θ₀_eq]
        exact mul_pos P.C_Y_pos (abs_pos.mpr (int_sub_lam_mul_ne_zero hx₀_ne))
      have hζ_eq : P.normY (Θ₀.mulVec (intToReal2 (P.bestSeq (ν₀ + 1)).1)) =
          |α| * P.normY (Θ₀.mulVec (intToReal2 (P.bestSeq ν₀).1)) := by
        rw [hx_scale, Matrix.mulVec_smul, P.normY_smul]
      nlinarith
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at h01
      by_contra h0ne
      have hu0_zero : u₀ = 0 := (smul_eq_zero.mp h01).resolve_left h0ne
      apply hx₀_ne
      ext i
      fin_cases i
      · have h0 : ((P.bestSeq ν₀).1 0 : ℝ) = 0 := by
          simpa [u₀, pairToR4] using congrFun hu0_zero 0
        exact_mod_cast h0
      · have h1 : ((P.bestSeq ν₀).1 1 : ℝ) = 0 := by
          simpa [u₀, pairToR4] using congrFun hu0_zero 1
        exact_mod_cast h1
    intro i
    fin_cases i <;> assumption
  have h_lb : 2 ≤ Module.finrank ℝ W := by
    let f : Fin 2 → W := ![⟨u₀, hu₀_mem⟩, ⟨u₁, hu₁_mem⟩]
    have hliW : LinearIndependent ℝ f := by
      have hcomp : (W.subtype ∘ f) = ![u₀, u₁] := by
        ext i j; fin_cases i <;> rfl
      exact LinearIndependent.of_comp W.subtype (by rwa [hcomp])
    have := hliW.fintype_card_le_finrank
    simpa using this
  exact le_antisymm h_ub h_lb

end GoodNormPair

/-! ### 6. Instantiation for Sup-Norm and Euclidean Norm -/

noncomputable def supNormPair : GoodNormPair where
  normX := supNorm
  normY := supNorm
  key := fun x => max (x 0).natAbs (x 1).natAbs
  C_Y := eps * phi
  C_Y_pos := mul_pos eps_pos phi_pos
  normX_zero := by simp [supNorm]
  normX_pos_of_ne := by
    intro v hv
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by intro h1; apply hv; ext i; fin_cases i <;> assumption
      exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_right _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr h0) (le_max_left _ _)
  normX_smul := by
    intro c v
    simp only [supNorm, Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg c)]
  normY_smul := by
    intro c v
    simp only [supNorm, Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg c)]
  normY_neg := by
    intro v; simp [supNorm]
  normY_unit0 := by simp [supNorm, intToReal2]
  normY_unit1 := by simp [supNorm, intToReal2]
  normY_int_ge_one := by
    intro y hy
    dsimp [supNorm, intToReal2]
    by_cases h0 : y 0 = 0
    · have h1 : y 1 ≠ 0 := by intro h1; apply hy; ext i; fin_cases i <;> assumption
      have : (1 : ℤ) ≤ |y 1| := Int.one_le_abs h1
      exact le_trans (by exact_mod_cast this) (le_max_right _ _)
    · have : (1 : ℤ) ≤ |y 0| := Int.one_le_abs h0
      exact le_trans (by exact_mod_cast this) (le_max_left _ _)
  normY_Θ₀_eq := by
    intro x
    simp only [supNorm, Θ₀_mulVec, intToReal2, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_mul, abs_mul, abs_of_pos eps_pos, abs_of_pos (mul_pos eps_pos phi_pos)]
    apply max_eq_right
    have hphi1 : 1 ≤ phi := by unfold phi; linarith [sqrt2_bounds.1]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (le_of_lt eps_pos) hphi1) (abs_nonneg _)
  key_le_iff := by
    intro x x'
    have hcast : ∀ w : Fin 2 → ℤ,
        ((max (w 0).natAbs (w 1).natAbs : ℕ) : ℝ) = supNorm (intToReal2 w) := by
      intro w
      dsimp [supNorm, intToReal2]
      push_cast
      rw [natAbs_cast_real, natAbs_cast_real]
    rw [← hcast x, ← hcast x']
    exact_mod_cast Iff.rfl
  key_finite := by
    intro k
    have hsub : { x : Fin 2 → ℤ | max (x 0).natAbs (x 1).natAbs ≤ k } ⊆
        Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(k : ℤ)) (k : ℤ)) := by
      intro x hx i _
      have hi : (x i).natAbs ≤ k := by
        fin_cases i
        · exact le_trans (le_max_left _ _) hx
        · exact le_trans (le_max_right _ _) hx
      have habs : |x i| ≤ (k : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hi
      exact abs_le.mp habs
    exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub
  exclude_nonzero_y := exclude_nonzero_y_supNorm

noncomputable def euclNormPair : GoodNormPair where
  normX := euclNorm
  normY := euclNorm
  key := fun x => (x 0).natAbs ^ 2 + (x 1).natAbs ^ 2
  C_Y := eps * Real.sqrt 3
  C_Y_pos := mul_pos eps_pos (by positivity)
  normX_zero := by dsimp [euclNorm]; simp
  normX_pos_of_ne := by
    intro v hv
    dsimp [euclNorm]
    apply Real.sqrt_pos.mpr
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by intro h1; apply hv; ext i; fin_cases i <;> assumption
      nlinarith [sq_pos_of_ne_zero h1]
    · nlinarith [sq_pos_of_ne_zero h0]
  normX_smul := by
    intro c v
    dsimp [euclNorm]
    have h : (c * v 0) ^ 2 + (c * v 1) ^ 2 = c ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
    rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  normY_smul := by
    intro c v
    dsimp [euclNorm]
    have h : (c * v 0) ^ 2 + (c * v 1) ^ 2 = c ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
    rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  normY_neg := by
    intro v; dsimp [euclNorm]; simp
  normY_unit0 := by simp [euclNorm, intToReal2]
  normY_unit1 := by simp [euclNorm, intToReal2]
  normY_int_ge_one := by
    intro y hy
    dsimp [euclNorm, intToReal2]
    have h1 : (1 : ℝ) ≤ (y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2 := by
      by_cases h0 : y 0 = 0
      · have h1 : y 1 ≠ 0 := by intro h1; apply hy; ext i; fin_cases i <;> assumption
        have ha : (1 : ℤ) ≤ |y 1| := Int.one_le_abs h1
        have har : (1 : ℝ) ≤ |(y 1 : ℝ)| := by exact_mod_cast ha
        nlinarith [sq_abs (y 1 : ℝ)]
      · have ha : (1 : ℤ) ≤ |y 0| := Int.one_le_abs h0
        have har : (1 : ℝ) ≤ |(y 0 : ℝ)| := by exact_mod_cast ha
        nlinarith [sq_abs (y 0 : ℝ)]
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt ((y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
  normY_Θ₀_eq := by
    intro x
    dsimp [euclNorm]
    simp only [Θ₀_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, intToReal2]
    have hsq2 : phi ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hfactor : (eps * ((x 0 : ℝ) - lam * (x 1 : ℝ))) ^ 2 +
        (eps * phi * ((x 0 : ℝ) - lam * (x 1 : ℝ))) ^ 2 =
        3 * (eps * ((x 0 : ℝ) - lam * (x 1 : ℝ))) ^ 2 := by
      calc (eps * ((x 0 : ℝ) - lam * (x 1 : ℝ))) ^ 2 +
            (eps * phi * ((x 0 : ℝ) - lam * (x 1 : ℝ))) ^ 2
          = (1 + phi ^ 2) * (eps * ((x 0 : ℝ) - lam * (x 1 : ℝ))) ^ 2 := by ring
        _ = 3 * (eps * ((x 0 : ℝ) - lam * (x 1 : ℝ))) ^ 2 := by rw [hsq2]; norm_num
    rw [hfactor, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq_eq_abs,
      abs_mul, abs_of_pos eps_pos]
    ring
  key_le_iff := by
    intro x x'
    have hcast : ∀ w : Fin 2 → ℤ,
        (((w 0).natAbs ^ 2 + (w 1).natAbs ^ 2 : ℕ) : ℝ) =
        (w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2 := by
      intro w
      push_cast
      simp [sq_abs]
    dsimp [euclNorm, intToReal2]
    rw [Real.sqrt_le_sqrt_iff (by positivity)]
    rw [← hcast x, ← hcast x']
    exact_mod_cast Iff.rfl
  key_finite := by
    intro k
    have hsub : { x : Fin 2 → ℤ | (x 0).natAbs ^ 2 + (x 1).natAbs ^ 2 ≤ k } ⊆
        Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(k : ℤ)) (k : ℤ)) := by
      intro x hx i _
      have hsq : (x i).natAbs ^ 2 ≤ k := by
        fin_cases i
        · exact le_trans (Nat.le_add_right _ _) hx
        · exact le_trans (Nat.le_add_left _ _) hx
      have hi : (x i).natAbs ≤ k := le_trans (Nat.le_self_pow (by decide) _) hsq
      have habs : |x i| ≤ (k : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hi
      exact abs_le.mp habs
    exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub
  exclude_nonzero_y := exclude_nonzero_y_euclNorm

/-! ### 7. Main Theorem Resolving Section 2.2 of Moshchevitin (arXiv:1202.4539v5) -/

/-- **Main Theorem (Affirmative resolution of Moshchevitin Section 2.2, both sup-norm and Euclidean norm):**
There exists a `2 × 2` real matrix `Θ` with `det Θ = 0`, satisfying condition (6) (as well as
its transpose condition (6*) and `ℚ`-linear independence of `{1, Θ₀₀, Θ₀₁, Θ₁₀, Θ₁₁}`), such that
for **both** the sup-norm and the Euclidean norm on `ℝ²`, the complete infinite sequence
`z : ℕ → ℤ² × ℤ²` of best approximation vectors (unique up to sign, with strictly increasing
norms `M_ν` and strictly decreasing errors `ζ_ν`) satisfies
$$\dim_{\mathbb{R}} \operatorname{span}_{\mathbb{R}}\{\mathbf{z}_\nu : \nu \ge \nu_0\} = 2$$
for every `ν₀ : ℕ`. -/
theorem moshchevitin_section_2_2_resolved :
    ∃ Θ : Matrix (Fin 2) (Fin 2) ℝ,
      Θ.det = 0 ∧
      SatisfiesCond6 Θ ∧
      SatisfiesCond6Transpose Θ ∧
      LinearIndependent ℚ ![1, Θ 0 0, Θ 0 1, Θ 1 0, Θ 1 1] ∧
      (∃ z : ℕ → (Fin 2 → ℤ) × (Fin 2 → ℤ),
        (∀ ν, IsBestApprox Θ supNorm supNorm (z ν)) ∧
        (∀ w, IsBestApprox Θ supNorm supNorm w → ∃ ν, w = z ν ∨ w = -(z ν)) ∧
        StrictMono (fun ν => supNorm (intToReal2 (z ν).1)) ∧
        StrictAnti (fun ν => supNorm (Θ.mulVec (intToReal2 (z ν).1) - intToReal2 (z ν).2)) ∧
        (∀ ν₀ : ℕ, Module.finrank ℝ
          (Submodule.span ℝ { v : Fin 4 → ℝ | ∃ ν ≥ ν₀, v = pairToR4 (z ν) }) = 2)) ∧
      (∃ z : ℕ → (Fin 2 → ℤ) × (Fin 2 → ℤ),
        (∀ ν, IsBestApprox Θ euclNorm euclNorm (z ν)) ∧
        (∀ w, IsBestApprox Θ euclNorm euclNorm w → ∃ ν, w = z ν ∨ w = -(z ν)) ∧
        StrictMono (fun ν => euclNorm (intToReal2 (z ν).1)) ∧
        StrictAnti (fun ν => euclNorm (Θ.mulVec (intToReal2 (z ν).1) - intToReal2 (z ν).2)) ∧
        (∀ ν₀ : ℕ, Module.finrank ℝ
          (Submodule.span ℝ { v : Fin 4 → ℝ | ∃ ν ≥ ν₀, v = pairToR4 (z ν) }) = 2)) := by
  refine ⟨Θ₀, Θ₀_det_eq_zero, Θ₀_satisfies_cond6, Θ₀_satisfies_cond6_transpose,
    Θ₀_entries_linearIndependent_rat, ?_, ?_⟩
  · exact ⟨supNormPair.bestSeq, supNormPair.bestSeq_isBestApprox,
      fun _ hw => supNormPair.bestSeq_exhaustive hw,
      supNormPair.bestSeq_strictMono_M, supNormPair.bestSeq_strictAnti_zeta,
      supNormPair.bestSeq_tail_finrank_eq_two⟩
  · exact ⟨euclNormPair.bestSeq, euclNormPair.bestSeq_isBestApprox,
      fun _ hw => euclNormPair.bestSeq_exhaustive hw,
      euclNormPair.bestSeq_strictMono_M, euclNormPair.bestSeq_strictAnti_zeta,
      euclNormPair.bestSeq_tail_finrank_eq_two⟩

end MoshchevitinDim2
