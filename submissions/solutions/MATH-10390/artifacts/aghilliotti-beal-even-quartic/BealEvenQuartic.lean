import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.LinearCombination

/-
The FermatTriangle namespace below is adapted from yachi, lean-playground,
LeanPlayground/PerfectCuboid/FermatTriangle.lean, blob a403e9332678ade2d043a55d14bbde1d99ccb82b.
https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/FermatTriangle.lean

The source is licensed under the Apache License, Version 2.0. See LICENSE.
This adaptation removes module annotations, perfect-cuboid context, and
unneeded corollaries to keep the file standalone. The square/fourth-power
corollary in BealEvenQuartic uses the construction in the same author's
LeechEdge.lean, blob edf0bd0802f590c2e26d729e077a94ccee72dbfe. The
exponent-family statements and scope checks are new.
-/

namespace FermatTriangle

/-- A Pythagorean triangle with integer legs `x, y`, hypotenuse `z` and area `s²`: so
`x² + y² = z²` and `x y / 2 = s²`. Fermat's theorem says there is none. -/
def IsSqAreaTriangle (x y z s : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < s ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y = 2 * s ^ 2

namespace IsSqAreaTriangle

variable {x y z s : ℤ}

theorem swap (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle y x z s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hy, hx, hs, by linear_combination h1, by linear_combination h2⟩

theorem abs_hyp (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle x y |z| s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hx, hy, hs, by rw [sq_abs]; exact h1, h2⟩

theorem hyp_pos (h : IsSqAreaTriangle x y z s) (hz : 0 ≤ z) : 0 < z := by
  obtain ⟨hx, hy, -, h1, -⟩ := h
  rcases hz.lt_or_eq with hz | rfl
  · exact hz
  · nlinarith

end IsSqAreaTriangle

/-! ### Coprime factors of a square are squares -/

/-- If `a b = c²` with `a, b` coprime and `a > 0`, then `a` is the square of a positive integer. -/
theorem exists_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) : ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime h heq
  · refine ⟨|r|, abs_pos.mpr ?_, by rw [sq_abs, hr]⟩
    rintro rfl
    simp at hr
    omega
  · nlinarith [sq_nonneg r]

/-- If `a b = c²` with `a, b` coprime and positive, then both are squares. -/
theorem exists_sq_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) (hb : 0 < b) : ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ a = r ^ 2 ∧ b = t ^ 2 := by
  obtain ⟨r, hr, hr'⟩ := exists_sq_eq_of_isCoprime h heq ha
  obtain ⟨t, ht, ht'⟩ := exists_sq_eq_of_isCoprime h.symm (by rw [mul_comm]; exact heq) hb
  exact ⟨r, t, hr, ht, hr', ht'⟩

/-! ### Coprimality of `m, n, m - n, m + n` -/

theorem isCoprime_left_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, -v, by linear_combination huv⟩

theorem isCoprime_left_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u - v, v, by linear_combination huv⟩

theorem isCoprime_right_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v + u, u, by linear_combination huv⟩

theorem isCoprime_right_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v - u, u, by linear_combination huv⟩

/-- For coprime `m, n` of opposite parity, `m - n` and `m + n` are coprime. -/
theorem isCoprime_sub_add_of_odd {m n : ℤ} (h : IsCoprime m n) (hodd : Odd (m - n)) :
    IsCoprime (m - n) (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hodd
  exact ⟨1 - k * (u - v), -(k * (u + v)), by linear_combination (-2 * k) * huv + hk⟩

/-- Coprime `u + v` and `u - v` force coprime `u` and `v`. -/
theorem isCoprime_of_isCoprime_add_sub {u v : ℤ} (h : IsCoprime (u + v) (u - v)) :
    IsCoprime u v := by
  obtain ⟨α, β, hαβ⟩ := h
  exact ⟨α + β, α - β, by linear_combination hαβ⟩

/-! ### The descent step -/

/-- One step of Fermat's descent, for a primitive triangle whose odd leg is `x`. -/
theorem descent_of_odd {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z)
    (hc : IsCoprime x y) (hx : x % 2 = 1) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  obtain ⟨hx0, hy0, hs0, h1, h2⟩ := h
  have hpt : PythagoreanTriple x y z := by unfold PythagoreanTriple; linear_combination h1
  obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hx hz
  have hm : 0 < m := by
    rcases hm0.lt_or_eq with hm | rfl
    · exact hm
    · simp at hy0
  have hn : 0 < n := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  have hnm : n < m := by
    by_contra hnm
    rw [not_lt] at hnm
    nlinarith
  have hcop : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hodd : Odd (m - n) := by
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hprod : m * (n * ((m - n) * (m + n))) = s ^ 2 := by
    have : 2 * (m * (n * ((m - n) * (m + n)))) = 2 * s ^ 2 := by linear_combination h2
    exact mul_left_cancel₀ two_ne_zero this
  have hsub : 0 < m - n := by omega
  have hadd : 0 < m + n := by omega
  -- the four pairwise coprime factors are squares
  have hc1 : IsCoprime m (n * ((m - n) * (m + n))) :=
    hcop.mul_right ((isCoprime_left_sub hcop).mul_right (isCoprime_left_add hcop))
  obtain ⟨a, e, ha, -, ham, hen⟩ := exists_sq_sq_eq_of_isCoprime hc1 hprod hm (by positivity)
  have hc2 : IsCoprime n ((m - n) * (m + n)) :=
    (isCoprime_right_sub hcop).mul_right (isCoprime_right_add hcop)
  obtain ⟨b, f, hb, -, hbn, hf⟩ := exists_sq_sq_eq_of_isCoprime hc2 hen hn (by positivity)
  have hc3 : IsCoprime (m - n) (m + n) := isCoprime_sub_add_of_odd hcop hodd
  obtain ⟨d, c, hd, hc, hdmn, hcmn⟩ := exists_sq_sq_eq_of_isCoprime hc3 hf hsub hadd
  -- `c` and `d` have the same parity, so `u = (c + d)/2` and `v = (c - d)/2` are integers
  have hcd : Even (c + d) := by
    have h2m : Even (c ^ 2 + d ^ 2) := ⟨m, by linear_combination -hcmn - hdmn⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2m
    exact Int.even_add.mpr h2m
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, c = u + v := ⟨c - u, by ring⟩
  obtain rfl : d = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  -- the new triangle
  have hsq : u ^ 2 + v ^ 2 = a ^ 2 := by
    have : 2 * (u ^ 2 + v ^ 2) = 2 * a ^ 2 := by linear_combination -hcmn - hdmn + 2 * ham
    exact mul_left_cancel₀ two_ne_zero this
  have h2uv : 2 * (u * v) = b ^ 2 := by
    have : 2 * (2 * (u * v)) = 2 * b ^ 2 := by linear_combination hdmn - hcmn + 2 * hbn
    exact mul_left_cancel₀ two_ne_zero this
  have hbe : Even b := by
    rw [← Int.even_pow' two_ne_zero, ← h2uv]
    exact even_two_mul _
  obtain ⟨b', rfl⟩ := hbe
  have hb' : 0 < b' := by omega
  have huv : u * v = 2 * b' ^ 2 := by
    have : 2 * (u * v) = 2 * (2 * b' ^ 2) := by linear_combination h2uv
    exact mul_left_cancel₀ two_ne_zero this
  have hcop' : IsCoprime u v := by
    apply isCoprime_of_isCoprime_add_sub
    have := hc3.symm
    rw [hcmn, hdmn] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)
  have hlt : a < m ^ 2 + n ^ 2 := by
    have h1 : a ≤ a ^ 2 := by rw [sq]; exact le_mul_of_one_le_left ha.le (by omega)
    have h2 : m ≤ m ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hm.le (by omega)
    have h3 : 1 ≤ n ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    linarith
  exact ⟨u, v, a, b', ⟨hu0, hv, hb', hsq, huv⟩, ha, hcop', hlt⟩

/-- One step of Fermat's descent: a primitive triangle with square area and hypotenuse `z`
gives one with hypotenuse `z' < z`. -/
theorem descent {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z) (hc : IsCoprime x y) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · rcases Int.emod_two_eq_zero_or_one y with hy | hy
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy)
      rw [Int.isUnit_iff] at this
      omega
    · exact descent_of_odd h.swap hz hc.symm hy
  · exact descent_of_odd h hz hc hx

/-- No primitive triangle with square area: the descent cannot go on forever. -/
theorem not_isSqAreaTriangle_of_isCoprime :
    ∀ (k : ℕ) {x y z s : ℤ}, 0 < z → z ≤ k → IsSqAreaTriangle x y z s → IsCoprime x y → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z s hz hzk h hc
    obtain ⟨x', y', z', s', h', hz', hc', hlt⟩ := descent h hz hc
    refine ih z'.toNat ?_ hz' (Int.self_le_toNat z') h' hc'
    omega

/-! ### Removing a common factor -/

/-- Dividing a triangle with square area by `gcd (x, y)` gives a primitive one. -/
theorem IsSqAreaTriangle.exists_isCoprime {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ IsCoprime x' y' := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := by
    by_contra hx'
    rw [not_lt] at hx'
    nlinarith
  have hy' : 0 < y' := by
    by_contra hy'
    rw [not_lt] at hy'
    nlinarith
  -- `g ∣ z`
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -h1⟩
  have h1' : x' ^ 2 + y' ^ 2 = z' ^ 2 := by
    have : (g : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2) = (g : ℤ) ^ 2 * z' ^ 2 := by linear_combination h1
    exact mul_left_cancel₀ hg2 this
  -- `g ∣ s`, in two steps: `g ∣ 2 s`, and the quotient is even
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ 2 * s := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨2 * (x' * y'), by linear_combination -2 * h2⟩
  have ht2 : t ^ 2 = 2 * (x' * y') := by
    have : (g : ℤ) ^ 2 * t ^ 2 = (g : ℤ) ^ 2 * (2 * (x' * y')) := by
      linear_combination -(2 * s + g * t) * ht - 2 * h2
    exact mul_left_cancel₀ hg2 this
  have hte : Even t := by
    rw [← Int.even_pow' two_ne_zero, ht2]
    exact even_two_mul _
  obtain ⟨t', rfl⟩ := hte
  have hs' : s = g * t' := by
    have : 2 * s = 2 * (g * t') := by linear_combination ht
    exact mul_left_cancel₀ two_ne_zero this
  have hxy : x' * y' = 2 * t' ^ 2 := by
    have : 2 * (x' * y') = 2 * (2 * t' ^ 2) := by linear_combination -ht2
    exact mul_left_cancel₀ two_ne_zero this
  have ht' : 0 < t' := by
    by_contra ht'
    rw [not_lt] at ht'
    nlinarith
  exact ⟨x', y', z', t', ⟨hx', hy', ht', h1', hxy⟩, Int.isCoprime_iff_gcd_eq_one.mpr hcop⟩

/-! ### Fermat's theorem -/

/-- **Fermat's right triangle theorem.** No Pythagorean triangle with integer sides has an area
that is a perfect square. -/
theorem not_isSqAreaTriangle (x y z s : ℤ) : ¬ IsSqAreaTriangle x y z s := by
  intro h
  obtain ⟨x', y', z', s', h', hc⟩ := h.exists_isCoprime
  have h'' := h'.abs_hyp
  exact not_isSqAreaTriangle_of_isCoprime |z'|.toNat (h''.hyp_pos (abs_nonneg _))
    (Int.self_le_toNat _) h'' hc


end FermatTriangle

namespace BealEvenQuartic

/-- Fermat's right-triangle theorem excludes a square plus a fourth power
    being a fourth power for nonzero integer bases. -/
theorem square_add_fourth_ne_fourth {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ 4 := by
  intro h
  have hd : c ^ 4 - b ^ 4 = a ^ 2 := by linear_combination -h
  refine FermatTriangle.not_isSqAreaTriangle (c ^ 4 - b ^ 4) (2 * c ^ 2 * b ^ 2)
    (c ^ 4 + b ^ 4) |a * b * c| ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    positivity
  · positivity
  · exact abs_pos.mpr (mul_ne_zero (mul_ne_zero ha hb) hc)
  · ring
  · rw [sq_abs]
    linear_combination 2 * c ^ 2 * b ^ 2 * hd

/-- One summand exponent is even, while the other summand exponent and
    the result exponent are multiples of four. -/
theorem no_solution_even_left {a b c : ℤ} {x y z : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : 2 ∣ x) (hy : 4 ∣ y) (hz : 4 ∣ z) :
    a ^ x + b ^ y ≠ c ^ z := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  obtain ⟨r, rfl⟩ := hz
  simpa only [← pow_mul, mul_comm p 2, mul_comm q 4, mul_comm r 4] using
    (square_add_fourth_ne_fourth (pow_ne_zero p ha) (pow_ne_zero q hb) (pow_ne_zero r hc))

/-- The same obstruction with the summands exchanged. -/
theorem no_solution_even_right {a b c : ℤ} {x y z : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : 4 ∣ x) (hy : 2 ∣ y) (hz : 4 ∣ z) :
    a ^ x + b ^ y ≠ c ^ z := by
  simpa only [add_comm (a ^ x)] using no_solution_even_left hb ha hc hy hx hz

/-- The two orientations comprise the even/quartic family. Nonzero
    bases cannot solve any member of the family, primitive or otherwise. -/
theorem no_solution {a b c : ℤ} {x y z : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : (2 ∣ x ∧ 4 ∣ y) ∨ (4 ∣ x ∧ 2 ∣ y)) (hz : 4 ∣ z) :
    a ^ x + b ^ y ≠ c ^ z := by
  rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact no_solution_even_left ha hb hc hx hy hz
  · exact no_solution_even_right ha hb hc hx hy hz

/-- One representative outside the already submitted cubic and
    quartic-summand/even-result families. -/
theorem no_solution_six_four_four {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 6 + b ^ 4 ≠ c ^ 4 :=
  no_solution_even_left ha hb hc (by decide) (by decide) (by decide)

/-- A three-parameter subfamily wholly outside the cubic family and the
    quartic-summand/even-result family in the previous submission. -/
theorem mixed_residue_family {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (p q r : ℕ) :
    let x := 12 * p + 10
    let y := 4 * q + 4
    let z := 4 * r + 4
    2 < x ∧ 2 < y ∧ 2 < z ∧
      ¬ (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∧ ¬ (4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z) ∧
      a ^ x + b ^ y ≠ c ^ z := by
  dsimp
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rintro ⟨⟨k, hk⟩, _, _⟩
    omega
  · rintro ⟨⟨k, hk⟩, _, _⟩
    omega
  · exact no_solution_even_left ha hb hc ⟨6 * p + 5, by omega⟩
      ⟨q + 1, by omega⟩ ⟨r + 1, by omega⟩

end BealEvenQuartic
