import Mathlib

open Function
open scoped Matrix

namespace ARXM30120

abbrev A := MvPowerSeries (Fin 4) ℂ

noncomputable section

open MvPowerSeries

private abbrev d (i : Fin 4) : Derivation ℂ A A := pderiv i
private abbrev J : A := C Complex.I

private theorem imag_sq : J ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private def u : A := X 0 + J * X 1
private def v : A := X 0 - J * X 1
private def s : A := X 2 + J * X 3
private def g : A := (1 - u)⁻¹

/-- Four-variable counterexample to Zhao's Open Problem 5.2. -/
def P : A := g - 1 - u + v * s ^ 2

private theorem g_inv : g * (1 - u) = 1 := by
  apply MvPowerSeries.inv_mul_cancel
  simp [u]

private theorem g_ne : g ≠ 0 := by
  intro h
  simpa [h] using g_inv

private theorem P_order : 2 ≤ P.order := by
  have hf : g - 1 - u = u ^ 2 * g := by
    linear_combination (1 + u) * g_inv
  have hu : constantCoeff u = 0 := by simp [u]
  have hs : constantCoeff s = 0 := by simp [s]
  have ha : 2 ≤ (u ^ 2 * g).order :=
    (le_order_pow_of_constantCoeff_eq_zero 2 hu).trans
      (le_self_add.trans le_order_mul)
  have hb : 2 ≤ (v * s ^ 2).order :=
    (le_order_pow_of_constantCoeff_eq_zero 2 hs).trans
      (le_add_self.trans le_order_mul)
  rw [P, hf]
  exact (le_min ha hb).trans min_order_le_add

private theorem P_nonpolynomial : ¬ ∃ p : MvPolynomial (Fin 4) ℂ, (p : A) = P := by
  rintro ⟨p, hp⟩
  let up : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
  let vp : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1
  let sp : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.X 2 + MvPolynomial.C Complex.I * MvPolynomial.X 3
  let gp := p + 1 + up - vp * sp ^ 2
  let incl : MvPolynomial (Fin 4) ℂ →+* A := MvPolynomial.coeToMvPowerSeries.ringHom
  have hu : incl up = u := by
    change MvPolynomial.coeToMvPowerSeries.ringHom up = u
    simp [up, u]
  have hv : incl vp = v := by
    change MvPolynomial.coeToMvPowerSeries.ringHom
      (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) = v
    rw [map_sub]
    simp [v]
  have hs : incl sp = s := by
    change MvPolynomial.coeToMvPowerSeries.ringHom sp = s
    simp [sp, s]
  have hg : incl gp = g := by
    change incl (p + 1 + up - vp * sp ^ 2) = g
    rw [map_sub, map_add, map_add, map_one, map_mul, map_pow, hu, hv, hs]
    change (p : A) + 1 + u - v * s ^ 2 = g
    rw [hp, P]
    ring
  have hg' : gp * (1 - up) = 1 := by
    apply MvPolynomial.coe_injective (Fin 4) ℂ
    change incl (gp * (1 - up)) = incl 1
    rw [map_mul, hg, map_sub, map_one, hu]
    exact g_inv
  have hunit : IsUnit (1 - up) := isUnit_iff_dvd_one.mpr ⟨gp, by simpa [mul_comm] using hg'.symm⟩
  have h := (MvPolynomial.isUnit_iff.mp hunit).2 (Finsupp.single (0 : Fin 4) 1) (by simp)
  have hc : (1 - up).coeff (Finsupp.single (0 : Fin 4) 1) = -1 := by
    have h0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro he
      have hv := congrArg (fun n : Fin 4 →₀ ℕ => n 0) he
      simp at hv
    have h1 : Finsupp.single (1 : Fin 4) (1 : ℕ) ≠ Finsupp.single 0 1 := by
      intro he
      have hv := congrArg (fun n : Fin 4 →₀ ℕ => n 0) he
      simp at hv
    simp [up, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_one, h0, h1]
  rw [hc] at h
  exact (show (-1 : ℂ) ≠ 0 by norm_num) (isNilpotent_iff_eq_zero.mp h)

private theorem deriv_g (D : Derivation ℂ A A) : D g = g ^ 2 * D u := by
  rw [D.leibniz_of_mul_eq_one g_inv, map_sub, D.map_one_eq_zero, zero_sub, smul_eq_mul]
  ring

private theorem D_pow (D : Derivation ℂ A A) (f : A) (n : ℕ) :
    D (f ^ n) = (n : A) * f ^ (n - 1) * D f := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, mul_assoc]

private theorem deriv_P (D : Derivation ℂ A A) :
    D P = (g ^ 2 - 1) * D u + s ^ 2 * D v + (2 * v * s) * D s := by
  simp [P, deriv_g, D.map_one_eq_zero, Derivation.leibniz, smul_eq_mul]
  ring

private theorem D_two (D : Derivation ℂ A A) : D (2 : A) = 0 := D.map_natCast 2

private def a : Fin 4 → A := ![1, J, 0, 0]
private def b : Fin 4 → A := ![1, -J, 0, 0]
private def c : Fin 4 → A := ![0, 0, 1, J]

private theorem d_u (i) : d i u = a i := by
  fin_cases i <;> simp [u, a, Derivation.leibniz, smul_eq_mul]

private theorem d_v (i) : d i v = b i := by
  fin_cases i <;> simp [v, b, Derivation.leibniz, smul_eq_mul]

private theorem d_s (i) : d i s = c i := by
  fin_cases i <;> simp [s, c, Derivation.leibniz, smul_eq_mul]

private theorem d_g (i) : d i g = g ^ 2 * a i := by rw [deriv_g, d_u]

private theorem d_P (i) :
    d i P = (g ^ 2 - 1) * a i + s ^ 2 * b i + (2 * v * s) * c i := by
  rw [deriv_P, d_u, d_v, d_s]

private theorem d_a (i j) : d i (a j) = 0 := by fin_cases j <;> simp [a]
private theorem d_b (i j) : d i (b j) = 0 := by fin_cases j <;> simp [b]
private theorem d_c (i j) : d i (c j) = 0 := by fin_cases j <;> simp [c]

/-- The Hessian in the original coordinates. -/
def hessian (f : A) : Matrix (Fin 4) (Fin 4) A := fun i j => d i (d j f)

private theorem hessian_formula :
    hessian P =
      Matrix.vecMulVec ((2 * g ^ 3) • a) a +
      Matrix.vecMulVec ((2 * s) • b) c +
      Matrix.vecMulVec ((2 * s) • c) b +
      Matrix.vecMulVec ((2 * v) • c) c := by
  apply Matrix.ext
  intro i j
  simp [hessian, d_P, d_a, d_b, d_c, d_g, d_s, d_v, D_two,
    Derivation.leibniz, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

private theorem jmul : J * J = -1 := by simpa [pow_two] using imag_sq

private theorem dot_aa : a ⬝ᵥ a = 0 := by
  simp [dotProduct, Fin.sum_univ_four, a, jmul]
private theorem dot_bb : b ⬝ᵥ b = 0 := by
  simp [dotProduct, Fin.sum_univ_four, b, jmul]
private theorem dot_cc : c ⬝ᵥ c = 0 := by
  simp [dotProduct, Fin.sum_univ_four, c, jmul]
private theorem dot_ab : a ⬝ᵥ b = 2 := by
  simp [dotProduct, Fin.sum_univ_four, a, b, jmul, ← two_mul]
private theorem dot_ba : b ⬝ᵥ a = 2 := by rw [dotProduct_comm, dot_ab]
private theorem dot_ac : a ⬝ᵥ c = 0 := by simp [dotProduct, Fin.sum_univ_four, a, c]
private theorem dot_ca : c ⬝ᵥ a = 0 := by rw [dotProduct_comm, dot_ac]
private theorem dot_bc : b ⬝ᵥ c = 0 := by simp [dotProduct, Fin.sum_univ_four, b, c]
private theorem dot_cb : c ⬝ᵥ b = 0 := by rw [dotProduct_comm, dot_bc]

private theorem hessian_nilpotent : IsNilpotent (hessian P) := by
  refine ⟨4, ?_⟩
  have h2 : hessian P ^ 2 =
      Matrix.vecMulVec ((2 * g ^ 3) • a) (((2 * s) * 2) • c) +
      Matrix.vecMulVec ((2 * s) • c) (((2 * g ^ 3) * 2) • a) := by
    simp [hessian_formula, pow_two, add_mul, mul_add, Matrix.vecMulVec_mul_vecMulVec,
      dot_aa, dot_bb, dot_cc, dot_ab, dot_ba, dot_ac, dot_ca, dot_bc, dot_cb]
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hpow := pow_mul (hessian P) 2 2
  simp only [Nat.reduceMul] at hpow
  rw [hpow, h2, pow_two]
  simp [add_mul, mul_add, Matrix.vecMulVec_mul_vecMulVec, dot_aa, dot_cc, dot_ac, dot_ca]

private def mix (i j : Fin 4) (z : ℂ) : Derivation ℂ A A := d i + z • d j

private theorem d_comm (i j : Fin 4) (f : A) : d i (d j f) = d j (d i f) := by
  ext n
  simp only [coeff_pderiv]
  by_cases h : i = j
  · subst j; rfl
  · rw [add_right_comm n]
    simp [Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h)]
    ring

private theorem mix_comm (i j k l : Fin 4) (a b : ℂ) :
    Function.Commute (mix i j a : A → A) (mix k l b : A → A) := by
  intro f
  simp only [mix, add_apply, smul_apply, map_add, Derivation.map_smul]
  rw [d_comm i k, d_comm i l, d_comm j k, d_comm j l]
  have h (x : A) : a • (b • x) = b • (a • x) := smul_comm a b x
  simp only [h]
  abel

private theorem factor (i j : Fin 4) (f : A) :
    mix i j (-Complex.I) (mix i j Complex.I f) = d i (d i f) + d j (d j f) := by
  simp only [mix, add_apply, smul_apply, map_add, Derivation.map_smul]
  have hI (x : A) : (-Complex.I) • (Complex.I • x) = x := by
    rw [← mul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [d_comm i j f, hI]
  simp only [neg_smul]
  abel

private def U := mix 0 1 (-Complex.I)
private def V := mix 0 1 Complex.I
private def T := mix 2 3 Complex.I

/-- The standard Laplacian in the original coordinates. -/
def laplacian (f : A) : A := ∑ i : Fin 4, d i (d i f)

private theorem laplacian_factor (f : A) :
    laplacian f = U (V f) + mix 2 3 (-Complex.I) (T f) := by
  rw [U, V, T, factor, factor]
  simp [laplacian, Fin.sum_univ_four]
  abel

private theorem laplacian_iterate (f : A) (hf : T f = 0) (m : ℕ) :
    laplacian^[m] f = U^[m] (V^[m] f) := by
  let move : A → A := U ∘ V
  have hcomm : Function.Commute (T : A → A) move := by
    intro x
    have hTU : Function.Commute (T : A → A) U := mix_comm 2 3 0 1 Complex.I (-Complex.I)
    have hTV : Function.Commute (T : A → A) V := mix_comm 2 3 0 1 Complex.I Complex.I
    exact (hTU (V x)).trans (congrArg (U : A → A) (hTV x))
  have hm (n : ℕ) : T (move^[n] f) = 0 := by
    rw [hcomm.iterate_right n f, hf]
    exact iterate_fixed (f := move) (by simp [move]) n
  have hmove (n : ℕ) : laplacian^[n] f = move^[n] f := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [iterate_succ_apply', ih, laplacian_factor, hm, map_zero, add_zero]
      rfl
  rw [hmove]
  exact congrFun ((mix_comm 0 1 0 1 (-Complex.I) Complex.I).comp_iterate m) f

private theorem U_u : U u = 2 := by
  simp [U, mix, MvPowerSeries.smul_eq_C_mul, d_u, a, jmul]
  ring

private theorem U_v : U v = 0 := by
  simp [U, mix, MvPowerSeries.smul_eq_C_mul, d_v, b, jmul]

private theorem U_s : U s = 0 := by
  simp [U, mix, d_s, c]

private theorem V_u : V u = 0 := by
  simp [V, mix, MvPowerSeries.smul_eq_C_mul, d_u, a, jmul]

private theorem V_v : V v = 2 := by
  simp [V, mix, MvPowerSeries.smul_eq_C_mul, d_v, b, jmul]
  ring

private theorem V_s : V s = 0 := by
  simp [V, mix, d_s, c]

private theorem T_u : T u = 0 := by
  simp [T, mix, d_u, a]

private theorem T_v : T v = 0 := by
  simp [T, mix, d_v, b]

private theorem T_s : T s = 0 := by
  simp [T, mix, MvPowerSeries.smul_eq_C_mul, d_s, c, jmul]

private def q : A := 2 * s ^ 2

private theorem natCast_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : A) ≠ 0 := by
  intro h
  apply (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0)
  simpa only [map_natCast, map_zero] using congrArg (constantCoeff : A →+* ℂ) h

private theorem two_ne : (2 : A) ≠ 0 := natCast_ne_zero (by decide : 2 ≠ 0)

private theorem q_ne : q ≠ 0 := by
  have hs : s ≠ 0 := by
    intro h
    simpa [h, c] using d_s 2
  exact mul_ne_zero two_ne (pow_ne_zero _ hs)

private theorem U_q : U q = 0 := by
  simp [q, Derivation.leibniz, D_two U, U_s]

private theorem V_q : V q = 0 := by
  simp [q, Derivation.leibniz, D_two V, V_s]

private theorem V_P : V P = q := by
  simp [deriv_P, V_u, V_v, V_s, q, mul_comm]

private theorem U_P : U P = 2 * (g ^ 2 - 1) := by
  simp [deriv_P, U_u, U_v, U_s, mul_comm]

private theorem U_g : U g = 2 * g ^ 2 := by
  rw [deriv_g, U_u, mul_comm]

private theorem T_P : T P = 0 := by
  simp [deriv_P, T_u, T_v, T_s]

private theorem iterate_mul_left (D : Derivation ℂ A A) (f h : A) (hh : D h = 0) (m : ℕ) :
    D^[m] (h * f) = h * D^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, D.leibniz, hh]
    simp [smul_eq_mul]

private theorem V_iterate (m : ℕ) :
    V^[m] (P ^ (m + 1)) = ((m + 1).factorial : A) * q ^ m * P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply, D_pow, V_P]
    have h : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h]
    rw [show (↑(m + 1 + 1) : A) * P ^ (m + 1) * q =
      ((↑(m + 1 + 1) : A) * q) * P ^ (m + 1) by ring]
    rw [iterate_mul_left _ _ _ (by simp [V.leibniz, V.map_natCast, V_q]), ih,
      Nat.factorial_succ (m + 1), Nat.cast_mul, pow_succ q m]
    ring

private theorem U_iterate (m : ℕ) :
    U^[m + 2] P = (2 : A) ^ (m + 2) * ((m + 2).factorial : A) * g ^ (m + 3) := by
  induction m with
  | zero =>
    simp [iterate_succ_apply', U_P, U_g, Derivation.leibniz, smul_eq_mul,
      D_two U, U.map_one_eq_zero]
    ring
  | succ m ih =>
    change U^[m + 2 + 1] P = (2 : A) ^ (m + 2 + 1) *
      ((m + 2 + 1).factorial : A) * g ^ (m + 3 + 1)
    rw [iterate_succ_apply', ih]
    simp only [Derivation.leibniz, smul_eq_mul, D_pow, U.map_natCast, D_two U,
      U_g, mul_zero, add_zero]
    rw [Nat.factorial_succ (m + 2), Nat.cast_mul, pow_succ (2 : A) (m + 2), pow_succ g (m + 3)]
    push_cast
    ring

/-- All Laplacian iterates from the second onward are nonzero. -/
theorem fails_vanishing (m : ℕ) :
    laplacian^[m + 2] (P ^ (m + 3)) ≠ 0 := by
  have ht : T (P ^ (m + 3)) = 0 := by rw [D_pow, T_P, mul_zero]
  rw [laplacian_iterate _ ht, V_iterate]
  rw [iterate_mul_left _ _ _ (by simp [U.leibniz, U.map_natCast, U_q]), U_iterate]
  exact mul_ne_zero
    (mul_ne_zero (natCast_ne_zero (Nat.factorial_ne_zero _)) (pow_ne_zero _ q_ne))
    (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ two_ne) (natCast_ne_zero (Nat.factorial_ne_zero _)))
      (pow_ne_zero _ g_ne))

theorem counterexample_open_problem_5_2 :
    ∃ f : A, 2 ≤ f.order ∧ (¬ ∃ p : MvPolynomial (Fin 4) ℂ, (p : A) = f) ∧
      IsNilpotent (hessian f) ∧ ∀ N : ℕ, ∃ m ≥ N, laplacian^[m] (f ^ (m + 1)) ≠ 0 := by
  exact ⟨P, P_order, P_nonpolynomial, hessian_nilpotent,
    fun N => ⟨N + 2, by omega, fails_vanishing N⟩⟩

end

end ARXM30120
