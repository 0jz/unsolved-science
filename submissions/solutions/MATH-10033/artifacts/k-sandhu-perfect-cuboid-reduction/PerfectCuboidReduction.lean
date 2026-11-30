import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-!
# Existence of Perfect Cuboids (`MATH-10033`): Primitive, Rational-Surface, Saunderson & Divisibility Reductions

This file formalizes rigorous structural, algebraic, rational-surface, and modular/adic reductions
for the **Perfect Cuboid Conjecture** (`MATH-10033`; Euler 1719):

> Does there exist `(a, b, c, d, e, f, g) ∈ ℕ^7` with `0 < a, b, c` such that
> `a^2 + b^2 = d^2`, `b^2 + c^2 = e^2`, `c^2 + a^2 = f^2`, and `a^2 + b^2 + c^2 = g^2`?

(Open in full generality; exhaustive searches confirm no primitive solution with smallest edge ≤ 5×10¹¹.)

We formalize in Lean 4.36.0 + Mathlib v4.36.0 (zero `sorry`, standard axioms only):
1. **Primitive & Duality Reductions (`primitive_perfect_cuboid_reduction`, `euler_brick_dual`, `perfect_cuboid_symm_identity`):**
   - Any perfect cuboid reduces to a primitive perfect cuboid (`Nat.gcd a (Nat.gcd b c) = 1`).
   - Every Euler brick `(a, b, c, d, e, f)` induces a dual Euler brick `(b*c, c*a, a*b, c*d, a*e, b*f)`,
     and every perfect cuboid satisfies `(d*e*f)^2 + (a*b*c)^2 = g^2 * ((b*c)^2 + (c*a)^2 + (a*b)^2)`.
2. **Exact Rational Cuboid Surface Equivalence (`int_iff_rat_perfect_cuboid`, `perfect_cuboid_iff_rational_surface`):**
   - Proves existence of an integer perfect cuboid iff there exist `t, u ∈ ℚ` (`0 < t < 1`, `0 < u < 1`)
     making BOTH `u^2 * (1 - t^2)^2 + t^2 * (1 - u^2)^2` and `(t^2 + u^2) * (1 + t^2 * u^2)` squares in `ℚ`.
3. **Saunderson's Parametric Brick Family (`saunderson_is_euler_brick`, `saunderson_space_diagonal_eq`):**
   - Proves that for every Pythagorean triple `x^2 + y^2 = z^2`, Saunderson's parametrization
     `(x*(4y^2 - z^2), y*(4x^2 - z^2), 4*x*y*z)` yields an Euler brick whose space diagonal squared is
     `(x^2 + y^2) * (x^4 + 18*x^2*y^2 + y^4)`.
4. **Complete `2`-adic and `3`-adic Divisibility (`primitive_euler_brick_two_adic`, `primitive_euler_brick_three_adic`):**
   - In every primitive Euler brick, two edges are divisible by `4` (one by `16`) and one is odd (`64 ∣ a*b*c`),
     two edges are divisible by `3` (one by `9`) and one is not (`27 ∣ a*b*c`), and `g` is coprime to `6`.
5. **Odd-Prime Obstructions & Combined Divisor Theorem (`primitive_perfect_cuboid_necessary_conditions`):**
   - Via normalized `ZMod p` reduction and kernel `decide`, proves `5 ∣ a*b*c`, `7 ∣ a*b*c`, `11 ∣ a*b*c`,
     `19 ∣ a*b*c`, and `¬ 7 ∣ g`, `¬ 11 ∣ g`, `¬ 19 ∣ g`, combining unconditionally to
     `12640320 ∣ a * b * c` (`64 * 27 * 5 * 7 * 11 * 19 ∣ a * b * c`) and `Nat.Coprime g (2 * 3 * 7 * 11 * 19)`.
-/

namespace MATH10033

/-- An integer Euler brick `(a, b, c, d, e, f)` with positive edges and integer face diagonals. -/
def IsEulerBrick (a b c d e f : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
  a ^ 2 + b ^ 2 = d ^ 2 ∧
  b ^ 2 + c ^ 2 = e ^ 2 ∧
  c ^ 2 + a ^ 2 = f ^ 2

/-- An integer perfect cuboid: an Euler brick with integer space diagonal `g`. -/
def IsPerfectCuboid (a b c d e f g : ℕ) : Prop :=
  IsEulerBrick a b c d e f ∧ a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2

/-- A brick/cuboid is primitive when the overall gcd of its three edges is `1`. -/
def IsPrimitiveBrick (a b c : ℕ) : Prop :=
  Nat.gcd a (Nat.gcd b c) = 1

/-- A rational perfect cuboid `(a, b, c, d, e, f, g) ∈ ℚ^7` with positive edges. -/
def IsRationalPerfectCuboid (a b c d e f g : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
  a ^ 2 + b ^ 2 = d ^ 2 ∧
  b ^ 2 + c ^ 2 = e ^ 2 ∧
  c ^ 2 + a ^ 2 = f ^ 2 ∧
  a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2

/-! ### Part 1: Primitive Reduction & Duality Identities -/

lemma dvd_of_sq_dvd_sq {k d : ℕ} (h : k ^ 2 ∣ d ^ 2) : k ∣ d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp_all
  · let g := Nat.gcd k d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hk
    have hgk : g ∣ k := Nat.gcd_dvd_left k d
    have hgd : g ∣ d := Nat.gcd_dvd_right k d
    have hcop : Nat.Coprime (k / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdiv : (k / g) ^ 2 ∣ (d / g) ^ 2 := by
      rw [← Nat.mul_dvd_mul_iff_left (pow_pos hg_pos 2)]
      calc g ^ 2 * (k / g) ^ 2 = (g * (k / g)) ^ 2 := by ring
        _ = k ^ 2 := by rw [Nat.mul_div_cancel' hgk]
        _ ∣ d ^ 2 := h
        _ = (g * (d / g)) ^ 2 := by rw [Nat.mul_div_cancel' hgd]
        _ = g ^ 2 * (d / g) ^ 2 := by ring
    have h1 : (k / g) ^ 2 = 1 := by
      have hd : (k / g) ^ 2 ∣ Nat.gcd ((k / g) ^ 2) ((d / g) ^ 2) := Nat.dvd_gcd dvd_rfl hdiv
      rw [(hcop.pow 2 2).gcd_eq_one] at hd
      exact Nat.dvd_one.mp hd
    have hkg1 : k / g = 1 := by
      have hle : k / g ≤ 1 := by nlinarith
      interval_cases h0 : k / g <;> simp_all
    rw [← Nat.mul_div_cancel' hgk, hkg1, mul_one]
    exact hgd

lemma gcd_three_div_eq_one (a b c : ℕ) (ha : 0 < a) :
    let k := Nat.gcd a (Nat.gcd b c)
    Nat.gcd (a / k) (Nat.gcd (b / k) (c / k)) = 1 := by
  intro k
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left _ ha
  have hka : k ∣ a := Nat.gcd_dvd_left a _
  have hkb : k ∣ b := dvd_trans (Nat.gcd_dvd_right a _) (Nat.gcd_dvd_left b c)
  have hkc : k ∣ c := dvd_trans (Nat.gcd_dvd_right a _) (Nat.gcd_dvd_right b c)
  rw [← Nat.mul_right_inj (Nat.ne_of_gt hk_pos), mul_one]
  calc k * Nat.gcd (a / k) (Nat.gcd (b / k) (c / k))
      = Nat.gcd (k * (a / k)) (Nat.gcd (k * (b / k)) (k * (c / k))) := by
          simp only [Nat.gcd_mul_left]
    _ = Nat.gcd a (Nat.gcd b c) := by
        rw [Nat.mul_div_cancel' hka, Nat.mul_div_cancel' hkb, Nat.mul_div_cancel' hkc]

private lemma sq_add_sq_div_eq {x y z k : ℕ} (hx : k ∣ x) (hy : k ∣ y)
    (hxy : x ^ 2 + y ^ 2 = z ^ 2) :
    (x / k) ^ 2 + (y / k) ^ 2 = (z / k) ^ 2 ∧ k ∣ z := by
  have hk_sq : k ^ 2 ∣ z ^ 2 := by
    rw [← hxy]
    exact dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2)
  have hkz : k ∣ z := dvd_of_sq_dvd_sq hk_sq
  refine ⟨?_, hkz⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp_all
  · have hmul : k ^ 2 * ((x / k) ^ 2 + (y / k) ^ 2) = k ^ 2 * (z / k) ^ 2 := by
      calc k ^ 2 * ((x / k) ^ 2 + (y / k) ^ 2)
          = (k * (x / k)) ^ 2 + (k * (y / k)) ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 := by rw [Nat.mul_div_cancel' hx, Nat.mul_div_cancel' hy]
        _ = z ^ 2 := hxy
        _ = (k * (z / k)) ^ 2 := by rw [Nat.mul_div_cancel' hkz]
        _ = k ^ 2 * (z / k) ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hk_pos 2) hmul

/-- **Primitive Reduction:** A perfect cuboid exists if and only if a primitive perfect cuboid
(`gcd a (gcd b c) = 1`) exists. -/
theorem primitive_perfect_cuboid_reduction :
    (∃ a b c d e f g : ℕ, IsPerfectCuboid a b c d e f g) ↔
      (∃ a b c d e f g : ℕ, IsPerfectCuboid a b c d e f g ∧ IsPrimitiveBrick a b c) := by
  constructor
  · rintro ⟨a, b, c, d, e, f, g, ⟨⟨ha, hb, hc, hab, hbc, hca⟩, hdiag⟩⟩
    let k := Nat.gcd a (Nat.gcd b c)
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left _ ha
    have hka : k ∣ a := Nat.gcd_dvd_left a _
    have hkb : k ∣ b := dvd_trans (Nat.gcd_dvd_right a _) (Nat.gcd_dvd_left b c)
    have hkc : k ∣ c := dvd_trans (Nat.gcd_dvd_right a _) (Nat.gcd_dvd_right b c)
    rcases sq_add_sq_div_eq hka hkb hab with ⟨hab', _⟩
    rcases sq_add_sq_div_eq hkb hkc hbc with ⟨hbc', _⟩
    rcases sq_add_sq_div_eq hkc hka hca with ⟨hca', _⟩
    have hkg_sq : k ^ 2 ∣ g ^ 2 := by
      rw [← hdiag]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hka 2) (pow_dvd_pow_of_dvd hkb 2))
        (pow_dvd_pow_of_dvd hkc 2)
    have hkg : k ∣ g := dvd_of_sq_dvd_sq hkg_sq
    have hdiag' : (a / k) ^ 2 + (b / k) ^ 2 + (c / k) ^ 2 = (g / k) ^ 2 := by
      have hmul : k ^ 2 * ((a / k) ^ 2 + (b / k) ^ 2 + (c / k) ^ 2) = k ^ 2 * (g / k) ^ 2 := by
        calc k ^ 2 * ((a / k) ^ 2 + (b / k) ^ 2 + (c / k) ^ 2)
            = (k * (a / k)) ^ 2 + (k * (b / k)) ^ 2 + (k * (c / k)) ^ 2 := by ring
          _ = a ^ 2 + b ^ 2 + c ^ 2 := by
              rw [Nat.mul_div_cancel' hka, Nat.mul_div_cancel' hkb, Nat.mul_div_cancel' hkc]
          _ = g ^ 2 := hdiag
          _ = (k * (g / k)) ^ 2 := by rw [Nat.mul_div_cancel' hkg]
          _ = k ^ 2 * (g / k) ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hk_pos 2) hmul
    refine ⟨a / k, b / k, c / k, d / k, e / k, f / k, g / k, ⟨⟨?_, ?_, ?_, hab', hbc', hca'⟩, hdiag'⟩,
      gcd_three_div_eq_one a b c ha⟩
    · exact Nat.div_pos (Nat.le_of_dvd ha hka) hk_pos
    · exact Nat.div_pos (Nat.le_of_dvd hb hkb) hk_pos
    · exact Nat.div_pos (Nat.le_of_dvd hc hkc) hk_pos
  · rintro ⟨a, b, c, d, e, f, g, h, _⟩
    exact ⟨a, b, c, d, e, f, g, h⟩

/-- **Euler Brick Inversion / Duality:** Every Euler brick `(a, b, c, d, e, f)` induces a dual
Euler brick `(b*c, c*a, a*b, c*d, a*e, b*f)`. -/
theorem euler_brick_dual {a b c d e f : ℕ} (h : IsEulerBrick a b c d e f) :
    IsEulerBrick (b * c) (c * a) (a * b) (c * d) (a * e) (b * f) := by
  rcases h with ⟨ha, hb, hc, hab, hbc, hca⟩
  refine ⟨Nat.mul_pos hb hc, Nat.mul_pos hc ha, Nat.mul_pos ha hb, ?_, ?_, ?_⟩
  · calc (b * c) ^ 2 + (c * a) ^ 2 = c ^ 2 * (a ^ 2 + b ^ 2) := by ring
      _ = c ^ 2 * d ^ 2 := by rw [hab]
      _ = (c * d) ^ 2 := by ring
  · calc (c * a) ^ 2 + (a * b) ^ 2 = a ^ 2 * (b ^ 2 + c ^ 2) := by ring
      _ = a ^ 2 * e ^ 2 := by rw [hbc]
      _ = (a * e) ^ 2 := by ring
  · calc (a * b) ^ 2 + (b * c) ^ 2 = b ^ 2 * (c ^ 2 + a ^ 2) := by ring
      _ = b ^ 2 * f ^ 2 := by rw [hca]
      _ = (b * f) ^ 2 := by ring

/-- **Symmetric Cuboid Identity:** For any perfect cuboid, the dual brick's space-diagonal sum
satisfies `g^2 * ((b*c)^2 + (c*a)^2 + (a*b)^2) = (d*e*f)^2 + (a*b*c)^2`, forcing
`g^2 ∣ (d*e*f)^2 + (a*b*c)^2`. -/
theorem perfect_cuboid_symm_identity {a b c d e f g : ℕ} (h : IsPerfectCuboid a b c d e f g) :
    (d * e * f) ^ 2 + (a * b * c) ^ 2 = g ^ 2 * ((b * c) ^ 2 + (c * a) ^ 2 + (a * b) ^ 2) ∧
      g ^ 2 ∣ (d * e * f) ^ 2 + (a * b * c) ^ 2 := by
  rcases h with ⟨⟨_, _, _, hab, hbc, hca⟩, hdiag⟩
  have hid : (d * e * f) ^ 2 + (a * b * c) ^ 2 =
      g ^ 2 * ((b * c) ^ 2 + (c * a) ^ 2 + (a * b) ^ 2) := by
    calc (d * e * f) ^ 2 + (a * b * c) ^ 2
        = d ^ 2 * e ^ 2 * f ^ 2 + (a * b * c) ^ 2 := by ring
      _ = (a ^ 2 + b ^ 2) * (b ^ 2 + c ^ 2) * (c ^ 2 + a ^ 2) + (a * b * c) ^ 2 := by
          rw [hab, hbc, hca]
      _ = (a ^ 2 + b ^ 2 + c ^ 2) * ((b * c) ^ 2 + (c * a) ^ 2 + (a * b) ^ 2) := by ring
      _ = g ^ 2 * ((b * c) ^ 2 + (c * a) ^ 2 + (a * b) ^ 2) := by rw [hdiag]
  exact ⟨hid, ⟨_, hid⟩⟩

/-! ### Part 2: Exact Rational Cuboid Surface Equivalence -/

private lemma rat_clear_pos {q : ℚ} {D : ℕ} (hD_pos : 0 < D) (hqD : q.den ∣ D) (hq_pos : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ q * (D : ℚ) = (n : ℚ) := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hD_eq : (D : ℚ) = (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hqD).symm
  have hnum_eq : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hnum_pos)).symm
  refine ⟨q.num.natAbs * (D / q.den),
    Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_gt hnum_pos))
      (Nat.div_pos (Nat.le_of_dvd hD_pos hqD) (Nat.pos_of_ne_zero q.den_nz)), ?_⟩
  calc q * (D : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * ((q.den : ℚ) * ((D / q.den : ℕ) : ℚ)) := by
        rw [← hq_eq, hD_eq]
    _ = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by field_simp [hden_ne]
    _ = ((q.num.natAbs * (D / q.den) : ℕ) : ℚ) := by
        push_cast; rw [← Int.cast_natCast (q.num.natAbs), ← hnum_eq]

/-- **Integer vs. Rational Equivalence:** An integer perfect cuboid exists iff a rational perfect
cuboid exists (by clearing denominators). -/
theorem int_iff_rat_perfect_cuboid :
    (∃ a b c d e f g : ℕ, IsPerfectCuboid a b c d e f g) ↔
      (∃ a b c d e f g : ℚ, IsRationalPerfectCuboid a b c d e f g) := by
  constructor
  · rintro ⟨a, b, c, d, e, f, g, ⟨⟨ha, hb, hc, hab, hbc, hca⟩, hdiag⟩⟩
    refine ⟨a, b, c, d, e, f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast ha
    · exact_mod_cast hb
    · exact_mod_cast hc
    · exact_mod_cast hab
    · exact_mod_cast hbc
    · exact_mod_cast hca
    · exact_mod_cast hdiag
  · rintro ⟨a, b, c, d, e, f, g, ha, hb, hc, hab, hbc, hca, hdiag⟩
    let d' := |d|; let e' := |e|; let f' := |f|; let g' := |g|
    have hd'_pos : 0 < d' := abs_pos.mpr (by nlinarith)
    have he'_pos : 0 < e' := abs_pos.mpr (by nlinarith)
    have hf'_pos : 0 < f' := abs_pos.mpr (by nlinarith)
    have hg'_pos : 0 < g' := abs_pos.mpr (by nlinarith)
    let D : ℕ := a.den * b.den * c.den * d'.den * e'.den * f'.den * g'.den
    have hD_pos : 0 < D := by
      refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;>
        exact Nat.pos_of_ne_zero (Rat.den_nz _)
    have haD : a.den ∣ D := by dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _
    have hbD : b.den ∣ D := by dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    have hcD : c.den ∣ D := by dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    have hdD : d'.den ∣ D := by dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    have heD : e'.den ∣ D := by dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have hfD : f'.den ∣ D := by dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hgD : g'.den ∣ D := by dsimp [D]; exact dvd_mul_left _ _
    rcases rat_clear_pos hD_pos haD ha with ⟨na, hna, hqa⟩
    rcases rat_clear_pos hD_pos hbD hb with ⟨nb, hnb, hqb⟩
    rcases rat_clear_pos hD_pos hcD hc with ⟨nc, hnc, hqc⟩
    rcases rat_clear_pos hD_pos hdD hd'_pos with ⟨nd, _, hqd⟩
    rcases rat_clear_pos hD_pos heD he'_pos with ⟨ne, _, hqe⟩
    rcases rat_clear_pos hD_pos hfD hf'_pos with ⟨nf, _, hqf⟩
    rcases rat_clear_pos hD_pos hgD hg'_pos with ⟨ng, _, hqg⟩
    have lift_sq : ∀ x y z : ℕ, ∀ qx qy qz : ℚ,
        qx * (D : ℚ) = (x : ℚ) → qy * (D : ℚ) = (y : ℚ) → qz * (D : ℚ) = (z : ℚ) →
        qx ^ 2 + qy ^ 2 = qz ^ 2 → x ^ 2 + y ^ 2 = z ^ 2 := by
      intro x y z qx qy qz hx hy hz hsq
      have hq : ((x ^ 2 + y ^ 2 : ℕ) : ℚ) = ((z ^ 2 : ℕ) : ℚ) := by
        push_cast
        rw [← hx, ← hy, ← hz]
        calc (qx * (D : ℚ)) ^ 2 + (qy * (D : ℚ)) ^ 2 = (qx ^ 2 + qy ^ 2) * (D : ℚ) ^ 2 := by ring
          _ = qz ^ 2 * (D : ℚ) ^ 2 := by rw [hsq]
          _ = (qz * (D : ℚ)) ^ 2 := by ring
      exact_mod_cast hq
    refine ⟨na, nb, nc, nd, ne, nf, ng, ⟨⟨hna, hnb, hnc, ?_, ?_, ?_⟩, ?_⟩⟩
    · exact lift_sq na nb nd a b d' hqa hqb hqd (by simpa [d', sq_abs] using hab)
    · exact lift_sq nb nc ne b c e' hqb hqc hqe (by simpa [e', sq_abs] using hbc)
    · exact lift_sq nc na nf c a f' hqc hqa hqf (by simpa [f', sq_abs] using hca)
    · have hq : ((na ^ 2 + nb ^ 2 + nc ^ 2 : ℕ) : ℚ) = ((ng ^ 2 : ℕ) : ℚ) := by
        push_cast
        rw [← hqa, ← hqb, ← hqc, ← hqg]
        have hg_sq : g' ^ 2 = g ^ 2 := sq_abs g
        calc (a * (D : ℚ)) ^ 2 + (b * (D : ℚ)) ^ 2 + (c * (D : ℚ)) ^ 2
            = (a ^ 2 + b ^ 2 + c ^ 2) * (D : ℚ) ^ 2 := by ring
          _ = g' ^ 2 * (D : ℚ) ^ 2 := by rw [hdiag, hg_sq]
          _ = (g' * (D : ℚ)) ^ 2 := by ring
      exact_mod_cast hq

/-- **Rational Cuboid Surface Equivalence (Euler / van Luijk Stereographic Reduction):**
A perfect cuboid exists over `ℚ` (hence over `ℕ`) iff there exist `t, u ∈ ℚ` (`0 < t < 1`, `0 < u < 1`)
such that BOTH `u^2 * (1 - t^2)^2 + t^2 * (1 - u^2)^2` and `(t^2 + u^2) * (1 + t^2 * u^2)` are
squares in `ℚ`. -/
theorem perfect_cuboid_iff_rational_surface :
    (∃ a b c d e f g : ℚ, IsRationalPerfectCuboid a b c d e f g) ↔
      (∃ t u : ℚ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
        IsSquare (u ^ 2 * (1 - t ^ 2) ^ 2 + t ^ 2 * (1 - u ^ 2) ^ 2) ∧
        IsSquare ((t ^ 2 + u ^ 2) * (1 + t ^ 2 * u ^ 2))) := by
  constructor
  · rintro ⟨a, b, c, d, e, f, g, ha, hb, hc, hab, hbc, hca, hdiag⟩
    let e' := |e|; let f' := |f|
    have he'_sq : e' ^ 2 = b ^ 2 + c ^ 2 := by simpa [e', sq_abs] using hbc.symm
    have hf'_sq : f' ^ 2 = c ^ 2 + a ^ 2 := by simpa [f', sq_abs] using hca.symm
    have he'_pos : 0 < e' := abs_pos.mpr (by nlinarith)
    have hf'_pos : 0 < f' := abs_pos.mpr (by nlinarith)
    have hc_lt_f : c < f' := by nlinarith [sq_nonneg (f' - c), mul_pos hc hf'_pos]
    have hc_lt_e : c < e' := by nlinarith [sq_nonneg (e' - c), mul_pos hc he'_pos]
    let t : ℚ := c / (f' + a)
    let u : ℚ := c / (e' + b)
    have hfa_pos : 0 < f' + a := by linarith
    have heb_pos : 0 < e' + b := by linarith
    have ht0 : 0 < t := div_pos hc hfa_pos
    have ht1 : t < 1 := (div_lt_one hfa_pos).mpr (by linarith)
    have hu0 : 0 < u := div_pos hc heb_pos
    have hu1 : u < 1 := (div_lt_one heb_pos).mpr (by linarith)
    have hta : a / c = (1 - t ^ 2) / (2 * t) := by
      have hfa_ne : f' + a ≠ 0 := ne_of_gt hfa_pos
      have hc_ne : c ≠ 0 := ne_of_gt hc
      dsimp only [t]
      field_simp [hfa_ne, hc_ne]
      nlinarith [hf'_sq]
    have hub : b / c = (1 - u ^ 2) / (2 * u) := by
      have heb_ne : e' + b ≠ 0 := ne_of_gt heb_pos
      have hc_ne : c ≠ 0 := ne_of_gt hc
      dsimp only [u]
      field_simp [heb_ne, hc_ne]
      nlinarith [he'_sq]
    have hsq1 : IsSquare (u ^ 2 * (1 - t ^ 2) ^ 2 + t ^ 2 * (1 - u ^ 2) ^ 2) := by
      refine ⟨2 * t * u * (d / c), ?_⟩
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      have hu_ne : u ≠ 0 := ne_of_gt hu0
      calc u ^ 2 * (1 - t ^ 2) ^ 2 + t ^ 2 * (1 - u ^ 2) ^ 2
          = 4 * t ^ 2 * u ^ 2 * (((1 - t ^ 2) / (2 * t)) ^ 2 + ((1 - u ^ 2) / (2 * u)) ^ 2) := by
              field_simp [ht_ne, hu_ne]; ring
        _ = 4 * t ^ 2 * u ^ 2 * ((a / c) ^ 2 + (b / c) ^ 2) := by rw [← hta, ← hub]
        _ = 4 * t ^ 2 * u ^ 2 * (d / c) ^ 2 := by
              have hdiv : (a / c) ^ 2 + (b / c) ^ 2 = (d / c) ^ 2 := by
                field_simp [hc_ne]; exact hab
              rw [hdiv]
        _ = (2 * t * u * (d / c)) * (2 * t * u * (d / c)) := by ring
    have hsq2 : IsSquare ((t ^ 2 + u ^ 2) * (1 + t ^ 2 * u ^ 2)) := by
      refine ⟨2 * t * u * (g / c), ?_⟩
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      have hu_ne : u ≠ 0 := ne_of_gt hu0
      have hfac : (t ^ 2 + u ^ 2) * (1 + t ^ 2 * u ^ 2) =
          u ^ 2 * (1 - t ^ 2) ^ 2 + t ^ 2 * (1 - u ^ 2) ^ 2 + 4 * t ^ 2 * u ^ 2 := by ring
      rw [hfac]
      calc u ^ 2 * (1 - t ^ 2) ^ 2 + t ^ 2 * (1 - u ^ 2) ^ 2 + 4 * t ^ 2 * u ^ 2
          = 4 * t ^ 2 * u ^ 2 * (((1 - t ^ 2) / (2 * t)) ^ 2 + ((1 - u ^ 2) / (2 * u)) ^ 2 + 1) := by
              field_simp [ht_ne, hu_ne]; ring
        _ = 4 * t ^ 2 * u ^ 2 * ((a / c) ^ 2 + (b / c) ^ 2 + 1) := by rw [← hta, ← hub]
        _ = 4 * t ^ 2 * u ^ 2 * (g / c) ^ 2 := by
              have hdiv : (a / c) ^ 2 + (b / c) ^ 2 + 1 = (g / c) ^ 2 := by
                field_simp [hc_ne]; exact hdiag
              rw [hdiv]
        _ = (2 * t * u * (g / c)) * (2 * t * u * (g / c)) := by ring
    exact ⟨t, u, ht0, ht1, hu0, hu1, hsq1, hsq2⟩
  · rintro ⟨t, u, ht0, ht1, hu0, hu1, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hu_ne : u ≠ 0 := ne_of_gt hu0
    refine ⟨(1 - t ^ 2) / (2 * t), (1 - u ^ 2) / (2 * u), 1,
      r1 / (2 * t * u), (1 + u ^ 2) / (2 * u), (1 + t ^ 2) / (2 * t), r2 / (2 * t * u),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_pos (by nlinarith) (by linarith)
    · exact div_pos (by nlinarith) (by linarith)
    · norm_num
    · field_simp [ht_ne, hu_ne]
      linear_combination hr1
    · field_simp [hu_ne]; ring
    · field_simp [ht_ne]; ring
    · field_simp [ht_ne, hu_ne]
      linear_combination hr2

/-! ### Part 3: Saunderson's Parametric Euler Brick Family -/

/-- **Saunderson's Euler Brick Family (1740):** For any integers `x, y, z` satisfying `x^2 + y^2 = z^2`,
`(x * (4*y^2 - z^2), y * (4*x^2 - z^2), 4*x*y*z)` has all three face diagonals as exact integer squares. -/
theorem saunderson_is_euler_brick (x y z : ℤ) (hpy : x ^ 2 + y ^ 2 = z ^ 2) :
    let a := x * (4 * y ^ 2 - z ^ 2)
    let b := y * (4 * x ^ 2 - z ^ 2)
    let c := 4 * x * y * z
    a ^ 2 + b ^ 2 = (z ^ 3) ^ 2 ∧
    b ^ 2 + c ^ 2 = (y * (4 * x ^ 2 + z ^ 2)) ^ 2 ∧
    c ^ 2 + a ^ 2 = (x * (4 * y ^ 2 + z ^ 2)) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (z ^ 3) ^ 2 = (z ^ 2) ^ 3 by ring, ← hpy]
    ring
  · rw [show (4 * x * y * z) ^ 2 = 16 * x ^ 2 * y ^ 2 * z ^ 2 by ring, ← hpy]
    ring
  · rw [show (4 * x * y * z) ^ 2 = 16 * x ^ 2 * y ^ 2 * z ^ 2 by ring, ← hpy]
    ring

/-- **Saunderson Space-Diagonal Reduction:** For any Pythagorean triple `x^2 + y^2 = z^2`, the
space-diagonal squared of Saunderson's Euler brick equals `(x^2 + y^2) * (x^4 + 18*x^2*y^2 + y^4)`,
equivalently `z^2 * ((z^2)^2 + (4*x*y)^2)`. -/
theorem saunderson_space_diagonal_eq (x y z : ℤ) (hpy : x ^ 2 + y ^ 2 = z ^ 2) :
    let a := x * (4 * y ^ 2 - z ^ 2)
    let b := y * (4 * x ^ 2 - z ^ 2)
    let c := 4 * x * y * z
    a ^ 2 + b ^ 2 + c ^ 2 = z ^ 2 * (z ^ 4 + 16 * x ^ 2 * y ^ 2) ∧
    a ^ 2 + b ^ 2 + c ^ 2 = (x ^ 2 + y ^ 2) * (x ^ 4 + 18 * x ^ 2 * y ^ 2 + y ^ 4) := by
  refine ⟨?_, ?_⟩
  · have h1 : (x * (4 * y ^ 2 - z ^ 2)) ^ 2 + (y * (4 * x ^ 2 - z ^ 2)) ^ 2 = z ^ 6 := by
      rw [show z ^ 6 = (z ^ 2) ^ 3 by ring, ← hpy]; ring
    calc (x * (4 * y ^ 2 - z ^ 2)) ^ 2 + (y * (4 * x ^ 2 - z ^ 2)) ^ 2 + (4 * x * y * z) ^ 2
        = z ^ 6 + 16 * x ^ 2 * y ^ 2 * z ^ 2 := by rw [h1]; ring
      _ = z ^ 2 * (z ^ 4 + 16 * x ^ 2 * y ^ 2) := by ring
  · rw [show (4 * x * y * z) ^ 2 = 16 * x ^ 2 * y ^ 2 * z ^ 2 by ring, ← hpy]
    ring

/-! ### Part 4: Complete `2`-adic & `3`-adic Divisibility Theorems -/

private lemma pyth_mod8_fin : ∀ u v w : Fin 8,
    (u.val ^ 2 + v.val ^ 2) % 8 = w.val ^ 2 % 8 →
    ¬ (u.val % 2 = 0 ∧ v.val % 2 = 0) →
    (u.val % 4 = 0 ∧ v.val % 2 = 1) ∨ (v.val % 4 = 0 ∧ u.val % 2 = 1) := by
  decide

private lemma pyth_mod4_fin : ∀ u v w : Fin 4,
    (u.val ^ 2 + v.val ^ 2) % 4 = w.val ^ 2 % 4 →
    u.val % 2 = 0 ∨ v.val % 2 = 0 := by
  decide

private lemma pyth_mod3_fin : ∀ u v w : Fin 3,
    (u.val ^ 2 + v.val ^ 2) % 3 = w.val ^ 2 % 3 →
    u.val = 0 ∨ v.val = 0 := by
  decide

private lemma pyth_mod8_nat {u v w : ℕ} (h : u ^ 2 + v ^ 2 = w ^ 2)
    (hnp : ¬ (2 ∣ u ∧ 2 ∣ v)) :
    (4 ∣ u ∧ v % 2 = 1) ∨ (4 ∣ v ∧ u % 2 = 1) := by
  let u0 : Fin 8 := ⟨u % 8, Nat.mod_lt _ (by decide)⟩
  let v0 : Fin 8 := ⟨v % 8, Nat.mod_lt _ (by decide)⟩
  let w0 : Fin 8 := ⟨w % 8, Nat.mod_lt _ (by decide)⟩
  have hmod : (u0.val ^ 2 + v0.val ^ 2) % 8 = w0.val ^ 2 % 8 := by
    change ((u % 8) ^ 2 + (v % 8) ^ 2) % 8 = (w % 8) ^ 2 % 8
    rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, h, Nat.pow_mod]
  have hu2 : u0.val % 2 = u % 2 := Nat.mod_mod_of_dvd u (by decide : 2 ∣ 8)
  have hv2 : v0.val % 2 = v % 2 := Nat.mod_mod_of_dvd v (by decide : 2 ∣ 8)
  have hu4 : u0.val % 4 = u % 4 := Nat.mod_mod_of_dvd u (by decide : 4 ∣ 8)
  have hv4 : v0.val % 4 = v % 4 := Nat.mod_mod_of_dvd v (by decide : 4 ∣ 8)
  have hnp0 : ¬ (u0.val % 2 = 0 ∧ v0.val % 2 = 0) := by
    rw [hu2, hv2]; simp only [Nat.dvd_iff_mod_eq_zero] at hnp; exact hnp
  rcases pyth_mod8_fin u0 v0 w0 hmod hnp0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨Nat.dvd_of_mod_eq_zero (by rw [← hu4]; exact h1), by rw [← hv2]; exact h2⟩
  · right; exact ⟨Nat.dvd_of_mod_eq_zero (by rw [← hv4]; exact h1), by rw [← hu2]; exact h2⟩

private lemma pyth_even_leg {u v w : ℕ} (h : u ^ 2 + v ^ 2 = w ^ 2) :
    2 ∣ u ∨ 2 ∣ v := by
  let u0 : Fin 4 := ⟨u % 4, Nat.mod_lt _ (by decide)⟩
  let v0 : Fin 4 := ⟨v % 4, Nat.mod_lt _ (by decide)⟩
  let w0 : Fin 4 := ⟨w % 4, Nat.mod_lt _ (by decide)⟩
  have hmod : (u0.val ^ 2 + v0.val ^ 2) % 4 = w0.val ^ 2 % 4 := by
    change ((u % 4) ^ 2 + (v % 4) ^ 2) % 4 = (w % 4) ^ 2 % 4
    rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, h, Nat.pow_mod]
  have hu2 : u0.val % 2 = u % 2 := Nat.mod_mod_of_dvd u (by decide : 2 ∣ 4)
  have hv2 : v0.val % 2 = v % 2 := Nat.mod_mod_of_dvd v (by decide : 2 ∣ 4)
  rcases pyth_mod4_fin u0 v0 w0 hmod with h1 | h1
  · left; exact Nat.dvd_of_mod_eq_zero (by rw [← hu2]; exact h1)
  · right; exact Nat.dvd_of_mod_eq_zero (by rw [← hv2]; exact h1)

private lemma pyth_three_dvd_leg {u v w : ℕ} (h : u ^ 2 + v ^ 2 = w ^ 2) :
    3 ∣ u ∨ 3 ∣ v := by
  let u0 : Fin 3 := ⟨u % 3, Nat.mod_lt _ (by decide)⟩
  let v0 : Fin 3 := ⟨v % 3, Nat.mod_lt _ (by decide)⟩
  let w0 : Fin 3 := ⟨w % 3, Nat.mod_lt _ (by decide)⟩
  have hmod : (u0.val ^ 2 + v0.val ^ 2) % 3 = w0.val ^ 2 % 3 := by
    change ((u % 3) ^ 2 + (v % 3) ^ 2) % 3 = (w % 3) ^ 2 % 3
    rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, h, Nat.pow_mod]
  rcases pyth_mod3_fin u0 v0 w0 hmod with h1 | h1
  · left; exact Nat.dvd_of_mod_eq_zero h1
  · right; exact Nat.dvd_of_mod_eq_zero h1

/-- **Coprime Pythagorean Triple Divisibility:** Every coprime Pythagorean triple
`u^2 + v^2 = w^2` (`gcd u v = 1`) has one leg divisible by `4` (and the other odd) and at least
one leg divisible by `3`. -/
theorem pythagorean_coprime_four_and_three_dvd {u v w : ℕ} (h : u ^ 2 + v ^ 2 = w ^ 2)
    (hgcd : Nat.gcd u v = 1) :
    ((4 ∣ u ∧ v % 2 = 1) ∨ (4 ∣ v ∧ u % 2 = 1)) ∧ (3 ∣ u ∨ 3 ∣ v) := by
  refine ⟨pyth_mod8_nat h ?_, pyth_three_dvd_leg h⟩
  rintro ⟨hu, hv⟩
  have h2 : 2 ∣ Nat.gcd u v := Nat.dvd_gcd hu hv
  rw [hgcd] at h2
  omega

private lemma brick_two_adic_ordered {a b c d e f : ℕ}
    (ha : 0 < a) (hab : a ^ 2 + b ^ 2 = d ^ 2) (hbc : b ^ 2 + c ^ 2 = e ^ 2)
    (hca : c ^ 2 + a ^ 2 = f ^ 2) (h2a : 2 ∣ a) (h2b : 2 ∣ b) (hc_odd : c % 2 = 1) :
    4 ∣ a ∧ 4 ∣ b ∧ (16 ∣ a ∨ 16 ∣ b) := by
  have h4a : 4 ∣ a := by
    rcases pyth_mod8_nat hca (fun ⟨_, h2a'⟩ => by omega) with ⟨_, ha_odd⟩ | ⟨h4, _⟩
    · have : a % 2 = 0 := Nat.mod_eq_zero_of_dvd h2a; omega
    · exact h4
  have h4b : 4 ∣ b := by
    rcases pyth_mod8_nat hbc (fun ⟨_, h2c⟩ => by omega) with ⟨h4, _⟩ | ⟨_, hb_odd⟩
    · exact h4
    · have : b % 2 = 0 := Nat.mod_eq_zero_of_dvd h2b; omega
  refine ⟨h4a, h4b, ?_⟩
  let k := Nat.gcd a b
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left b ha
  have h4k : 4 ∣ k := Nat.dvd_gcd h4a h4b
  have hka : k ∣ a := Nat.gcd_dvd_left a b
  have hkb : k ∣ b := Nat.gcd_dvd_right a b
  rcases sq_add_sq_div_eq hka hkb hab with ⟨hpy', _⟩
  have hgcd' : Nat.gcd (a / k) (b / k) = 1 := Nat.coprime_div_gcd_div_gcd hk_pos
  rcases (pythagorean_coprime_four_and_three_dvd hpy' hgcd').1 with ⟨h4a', _⟩ | ⟨h4b', _⟩
  · left
    have h16 : 4 * 4 ∣ k * (a / k) := Nat.mul_dvd_mul h4k h4a'
    rwa [Nat.mul_div_cancel' hka] at h16
  · right
    have h16 : 4 * 4 ∣ k * (b / k) := Nat.mul_dvd_mul h4k h4b'
    rwa [Nat.mul_div_cancel' hkb] at h16

/-- **`2`-adic Theorem for Primitive Euler Bricks:** In any primitive Euler brick, two edges are
divisible by `4` (at least one by `16`) and the third edge is odd; in particular `64 ∣ a * b * c`. -/
theorem primitive_euler_brick_two_adic {a b c d e f : ℕ}
    (h : IsEulerBrick a b c d e f) (hprim : IsPrimitiveBrick a b c) :
    ((4 ∣ a ∧ 4 ∣ b ∧ (16 ∣ a ∨ 16 ∣ b) ∧ c % 2 = 1) ∨
     (4 ∣ b ∧ 4 ∣ c ∧ (16 ∣ b ∨ 16 ∣ c) ∧ a % 2 = 1) ∨
     (4 ∣ c ∧ 4 ∣ a ∧ (16 ∣ c ∨ 16 ∣ a) ∧ b % 2 = 1)) ∧ 64 ∣ a * b * c := by
  rcases h with ⟨ha, hb, hc, hab, hbc, hca⟩
  have hnot_all_even : ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c) := by
    rintro ⟨h2a, h2b, h2c⟩
    have hdvd : 2 ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd h2a (Nat.dvd_gcd h2b h2c)
    rw [hprim] at hdvd
    omega
  have hcases : (2 ∣ a ∧ 2 ∣ b ∧ c % 2 = 1) ∨ (2 ∣ b ∧ 2 ∣ c ∧ a % 2 = 1) ∨
      (2 ∣ c ∧ 2 ∣ a ∧ b % 2 = 1) := by
    rcases pyth_even_leg hab with h2a | h2b
    · rcases pyth_even_leg hbc with h2b | h2c
      · left; exact ⟨h2a, h2b, by omega⟩
      · right; right; exact ⟨h2c, h2a, by omega⟩
    · rcases pyth_even_leg hca with h2c | h2a
      · right; left; exact ⟨h2b, h2c, by omega⟩
      · left; exact ⟨h2a, h2b, by omega⟩
  have hsplit : (4 ∣ a ∧ 4 ∣ b ∧ (16 ∣ a ∨ 16 ∣ b) ∧ c % 2 = 1) ∨
      (4 ∣ b ∧ 4 ∣ c ∧ (16 ∣ b ∨ 16 ∣ c) ∧ a % 2 = 1) ∨
      (4 ∣ c ∧ 4 ∣ a ∧ (16 ∣ c ∨ 16 ∣ a) ∧ b % 2 = 1) := by
    rcases hcases with ⟨h2a, h2b, hco⟩ | ⟨h2b, h2c, hao⟩ | ⟨h2c, h2a, hbo⟩
    · left
      rcases brick_two_adic_ordered ha hab hbc hca h2a h2b hco with ⟨h4a, h4b, h16⟩
      exact ⟨h4a, h4b, h16, hco⟩
    · right; left
      rcases brick_two_adic_ordered hb hbc hca hab h2b h2c hao with ⟨h4b, h4c, h16⟩
      exact ⟨h4b, h4c, h16, hao⟩
    · right; right
      rcases brick_two_adic_ordered hc hca hab hbc h2c h2a hbo with ⟨h4c, h4a, h16⟩
      exact ⟨h4c, h4a, h16, hbo⟩
  refine ⟨hsplit, ?_⟩
  rcases hsplit with ⟨h4a, h4b, h16a | h16b, _⟩ | ⟨h4b, h4c, h16b | h16c, _⟩ |
      ⟨h4c, h4a, h16c | h16a, _⟩
  · exact dvd_mul_of_dvd_left (by simpa using Nat.mul_dvd_mul h16a h4b) c
  · exact dvd_mul_of_dvd_left (by simpa using Nat.mul_dvd_mul h4a h16b) c
  · exact dvd_mul_of_dvd_right (by simpa using Nat.mul_dvd_mul h16b h4c) a |>.trans (by rw [mul_assoc])
  · exact dvd_mul_of_dvd_right (by simpa using Nat.mul_dvd_mul h4b h16c) a |>.trans (by rw [mul_assoc])
  · have h64 : 64 ∣ c * a := Nat.mul_dvd_mul h16c h4a
    calc 64 ∣ c * a := h64
      _ ∣ (c * a) * b := dvd_mul_right _ _
      _ = a * b * c := by ring
  · have h64 : 64 ∣ c * a := Nat.mul_dvd_mul h4c h16a
    calc 64 ∣ c * a := h64
      _ ∣ (c * a) * b := dvd_mul_right _ _
      _ = a * b * c := by ring

/-- **`g` Parity Theorem:** In any primitive perfect cuboid, the space diagonal `g` is odd. -/
theorem primitive_perfect_cuboid_g_odd {a b c d e f g : ℕ}
    (h : IsPerfectCuboid a b c d e f g) (hprim : IsPrimitiveBrick a b c) :
    g % 2 = 1 ∧ ¬ 2 ∣ g := by
  have h2 := (primitive_euler_brick_two_adic h.1 hprim).1
  have hg2_odd : g ^ 2 % 2 = 1 := by
    rw [← h.2]
    rcases h2 with ⟨h4a, h4b, _, hco⟩ | ⟨h4b, h4c, _, hao⟩ | ⟨h4c, h4a, _, hbo⟩
    · have : a % 2 = 0 := by omega
      have : b % 2 = 0 := by omega
      simp [Nat.add_mod, Nat.pow_mod, *]
    · have : b % 2 = 0 := by omega
      have : c % 2 = 0 := by omega
      simp [Nat.add_mod, Nat.pow_mod, *]
    · have : c % 2 = 0 := by omega
      have : a % 2 = 0 := by omega
      simp [Nat.add_mod, Nat.pow_mod, *]
  have hg_odd : g % 2 = 1 := by
    by_contra hne
    have h0 : g % 2 = 0 := by omega
    rw [Nat.pow_mod, h0] at hg2_odd
    omega
  exact ⟨hg_odd, by omega⟩

private lemma brick_three_adic_ordered {a b d : ℕ}
    (ha : 0 < a) (hab : a ^ 2 + b ^ 2 = d ^ 2) (h3a : 3 ∣ a) (h3b : 3 ∣ b) :
    9 ∣ a ∨ 9 ∣ b := by
  let k := Nat.gcd a b
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left b ha
  have h3k : 3 ∣ k := Nat.dvd_gcd h3a h3b
  have hka : k ∣ a := Nat.gcd_dvd_left a b
  have hkb : k ∣ b := Nat.gcd_dvd_right a b
  rcases sq_add_sq_div_eq hka hkb hab with ⟨hpy', _⟩
  have hgcd' : Nat.gcd (a / k) (b / k) = 1 := Nat.coprime_div_gcd_div_gcd hk_pos
  rcases (pythagorean_coprime_four_and_three_dvd hpy' hgcd').2 with h3a' | h3b'
  · left
    have h9 : 3 * 3 ∣ k * (a / k) := Nat.mul_dvd_mul h3k h3a'
    rwa [Nat.mul_div_cancel' hka] at h9
  · right
    have h9 : 3 * 3 ∣ k * (b / k) := Nat.mul_dvd_mul h3k h3b'
    rwa [Nat.mul_div_cancel' hkb] at h9

/-- **`3`-adic Theorem for Primitive Euler Bricks:** In any primitive Euler brick, two edges are
divisible by `3` (at least one by `9`) and the third is not divisible by `3`; in particular
`27 ∣ a * b * c`. -/
theorem primitive_euler_brick_three_adic {a b c d e f : ℕ}
    (h : IsEulerBrick a b c d e f) (hprim : IsPrimitiveBrick a b c) :
    ((3 ∣ a ∧ 3 ∣ b ∧ (9 ∣ a ∨ 9 ∣ b) ∧ ¬ 3 ∣ c) ∨
     (3 ∣ b ∧ 3 ∣ c ∧ (9 ∣ b ∨ 9 ∣ c) ∧ ¬ 3 ∣ a) ∨
     (3 ∣ c ∧ 3 ∣ a ∧ (9 ∣ c ∨ 9 ∣ a) ∧ ¬ 3 ∣ b)) ∧ 27 ∣ a * b * c := by
  rcases h with ⟨ha, hb, hc, hab, hbc, hca⟩
  have hnot_all_3 : ¬ (3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c) := by
    rintro ⟨h3a, h3b, h3c⟩
    have hdvd : 3 ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd h3a (Nat.dvd_gcd h3b h3c)
    rw [hprim] at hdvd
    omega
  have hcases : (3 ∣ a ∧ 3 ∣ b ∧ ¬ 3 ∣ c) ∨ (3 ∣ b ∧ 3 ∣ c ∧ ¬ 3 ∣ a) ∨
      (3 ∣ c ∧ 3 ∣ a ∧ ¬ 3 ∣ b) := by
    rcases pyth_three_dvd_leg hab with h3a | h3b
    · rcases pyth_three_dvd_leg hbc with h3b | h3c
      · left; exact ⟨h3a, h3b, fun h3c => hnot_all_3 ⟨h3a, h3b, h3c⟩⟩
      · right; right; exact ⟨h3c, h3a, fun h3b => hnot_all_3 ⟨h3a, h3b, h3c⟩⟩
    · rcases pyth_three_dvd_leg hca with h3c | h3a
      · right; left; exact ⟨h3b, h3c, fun h3a => hnot_all_3 ⟨h3a, h3b, h3c⟩⟩
      · left; exact ⟨h3a, h3b, fun h3c => hnot_all_3 ⟨h3a, h3b, h3c⟩⟩
  have hsplit : (3 ∣ a ∧ 3 ∣ b ∧ (9 ∣ a ∨ 9 ∣ b) ∧ ¬ 3 ∣ c) ∨
      (3 ∣ b ∧ 3 ∣ c ∧ (9 ∣ b ∨ 9 ∣ c) ∧ ¬ 3 ∣ a) ∨
      (3 ∣ c ∧ 3 ∣ a ∧ (9 ∣ c ∨ 9 ∣ a) ∧ ¬ 3 ∣ b) := by
    rcases hcases with ⟨h3a, h3b, hnc⟩ | ⟨h3b, h3c, hna⟩ | ⟨h3c, h3a, hnb⟩
    · left; exact ⟨h3a, h3b, brick_three_adic_ordered ha hab h3a h3b, hnc⟩
    · right; left; exact ⟨h3b, h3c, brick_three_adic_ordered hb hbc h3b h3c, hna⟩
    · right; right; exact ⟨h3c, h3a, brick_three_adic_ordered hc hca h3c h3a, hnb⟩
  refine ⟨hsplit, ?_⟩
  rcases hsplit with ⟨h3a, h3b, h9a | h9b, _⟩ | ⟨h3b, h3c, h9b | h9c, _⟩ |
      ⟨h3c, h3a, h9c | h9a, _⟩
  · exact dvd_mul_of_dvd_left (by simpa using Nat.mul_dvd_mul h9a h3b) c
  · exact dvd_mul_of_dvd_left (by simpa using Nat.mul_dvd_mul h3a h9b) c
  · exact dvd_mul_of_dvd_right (by simpa using Nat.mul_dvd_mul h9b h3c) a |>.trans (by rw [mul_assoc])
  · exact dvd_mul_of_dvd_right (by simpa using Nat.mul_dvd_mul h3b h9c) a |>.trans (by rw [mul_assoc])
  · calc 27 ∣ c * a := Nat.mul_dvd_mul h9c h3a
      _ ∣ (c * a) * b := dvd_mul_right _ _
      _ = a * b * c := by ring
  · calc 27 ∣ c * a := Nat.mul_dvd_mul h3c h9a
      _ ∣ (c * a) * b := dvd_mul_right _ _
      _ = a * b * c := by ring

/-- **`3 ∤ g` Theorem:** In any primitive perfect cuboid, `3` does not divide `g`. -/
theorem primitive_perfect_cuboid_three_not_dvd_g {a b c d e f g : ℕ}
    (h : IsPerfectCuboid a b c d e f g) (hprim : IsPrimitiveBrick a b c) :
    ¬ 3 ∣ g := by
  have h3 := (primitive_euler_brick_three_adic h.1 hprim).1
  intro h3g
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2) % 3 = 0 := by
    rw [h.2, Nat.pow_mod, Nat.mod_eq_zero_of_dvd h3g]
  rcases h3 with ⟨h3a, h3b, _, hnc⟩ | ⟨h3b, h3c, _, hna⟩ | ⟨h3c, h3a, _, hnb⟩
  · have ha0 : a % 3 = 0 := Nat.mod_eq_zero_of_dvd h3a
    have hb0 : b % 3 = 0 := Nat.mod_eq_zero_of_dvd h3b
    have hc0 : c % 3 ≠ 0 := fun h0 => hnc (Nat.dvd_of_mod_eq_zero h0)
    rw [Nat.add_mod, Nat.add_mod (a^2), Nat.pow_mod, Nat.pow_mod b, Nat.pow_mod c, ha0, hb0] at hmod
    have : c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases this with hc1 | hc1 <;> simp [hc1] at hmod
  · have hb0 : b % 3 = 0 := Nat.mod_eq_zero_of_dvd h3b
    have hc0 : c % 3 = 0 := Nat.mod_eq_zero_of_dvd h3c
    have ha0 : a % 3 ≠ 0 := fun h0 => hna (Nat.dvd_of_mod_eq_zero h0)
    rw [Nat.add_mod, Nat.add_mod (a^2), Nat.pow_mod, Nat.pow_mod b, Nat.pow_mod c, hb0, hc0] at hmod
    have : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases this with ha1 | ha1 <;> simp [ha1] at hmod
  · have hc0 : c % 3 = 0 := Nat.mod_eq_zero_of_dvd h3c
    have ha0 : a % 3 = 0 := Nat.mod_eq_zero_of_dvd h3a
    have hb0 : b % 3 ≠ 0 := fun h0 => hnb (Nat.dvd_of_mod_eq_zero h0)
    rw [Nat.add_mod, Nat.add_mod (a^2), Nat.pow_mod, Nat.pow_mod b, Nat.pow_mod c, hc0, ha0] at hmod
    have : b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases this with hb1 | hb1 <;> simp [hb1] at hmod

/-! ### Part 5: Odd-Prime `ZMod p` Obstructions (`5, 7, 11, 19`) & Combined Divisor Theorem -/

def sqList (p : ℕ) : List ℕ :=
  (List.range p).map (fun k => (k * k) % p)

def checkNoNontrivialEulerBrickMod (p : ℕ) : Bool :=
  let sqs := sqList p
  (List.range p).all fun x =>
    (List.range p).all fun y =>
      if x == 0 || y == 0 then true
      else !(sqs.any (· == (x * x + 1) % p) && sqs.any (· == (y * y + 1) % p) &&
             sqs.any (· == (x * x + y * y) % p))

def checkNoNontrivialCuboidMod (p : ℕ) : Bool :=
  let sqs := sqList p
  (List.range p).all fun x =>
    (List.range p).all fun y =>
      if x == 0 || y == 0 then true
      else !(sqs.any (· == (x * x + 1) % p) && sqs.any (· == (y * y + 1) % p) &&
             sqs.any (· == (x * x + y * y) % p) && sqs.any (· == (x * x + y * y + 1) % p))

def checkNoZeroGMod (p : ℕ) : Bool :=
  let sqs := sqList p
  (List.range p).all fun x =>
    (List.range p).all fun y =>
      !(sqs.any (· == (x * x + 1) % p) && sqs.any (· == (y * y + 1) % p) &&
        sqs.any (· == (x * x + y * y) % p) && ((x * x + y * y + 1) % p == 0))

private lemma sqList_any_of_isSquare {p : ℕ} [NeZero p] {z : ZMod p} (hz : IsSquare z) :
    (sqList p).any (· == z.val) = true := by
  rcases hz with ⟨s, rfl⟩
  rw [List.any_eq_true]
  refine ⟨(s * s).val, List.mem_map.mpr ⟨s.val, List.mem_range.mpr (ZMod.val_lt s), ?_⟩, ?_⟩
  · rw [ZMod.val_mul]
  · simp

private lemma zmod_val_one_of_lt {p : ℕ} (hp : 1 < p) : (1 : ZMod p).val = 1 := by
  haveI : NeZero p := ⟨by omega⟩
  rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hp]

private lemma zmod_sq_add_one_val {p : ℕ} (hp : 1 < p) (x : ZMod p) :
    (x * x + 1).val = (x.val * x.val + 1) % p := by
  haveI : NeZero p := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_mul, zmod_val_one_of_lt hp, Nat.mod_add_mod]

private lemma zmod_sq_add_sq_val {p : ℕ} [NeZero p] (x y : ZMod p) :
    (x * x + y * y).val = (x.val * x.val + y.val * y.val) % p := by
  rw [ZMod.val_add, ZMod.val_mul, ZMod.val_mul, Nat.add_mod_mod, Nat.mod_add_mod]

private lemma zmod_sq_add_sq_add_one_val {p : ℕ} (hp : 1 < p) (x y : ZMod p) :
    (x * x + y * y + 1).val = (x.val * x.val + y.val * y.val + 1) % p := by
  haveI : NeZero p := ⟨by omega⟩
  rw [ZMod.val_add, zmod_sq_add_sq_val, zmod_val_one_of_lt hp, Nat.mod_add_mod]

private lemma zmod_brick_normalized {p : ℕ} (hp : Nat.Prime p)
    {a b c d e f : ℕ} (hab : a ^ 2 + b ^ 2 = d ^ 2) (hbc : b ^ 2 + c ^ 2 = e ^ 2)
    (hca : c ^ 2 + a ^ 2 = f ^ 2) (hnc : ¬ p ∣ c) :
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    let x : ZMod p := (a : ZMod p) * (c : ZMod p)⁻¹
    let y : ZMod p := (b : ZMod p) * (c : ZMod p)⁻¹
    (sqList p).any (· == (x.val * x.val + 1) % p) = true ∧
    (sqList p).any (· == (y.val * y.val + 1) % p) = true ∧
    (sqList p).any (· == (x.val * x.val + y.val * y.val) % p) = true := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hc0 : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hcinv : (c : ZMod p) * (c : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hc0
  let x : ZMod p := (a : ZMod p) * (c : ZMod p)⁻¹
  let y : ZMod p := (b : ZMod p) * (c : ZMod p)⁻¹
  have hsq1 : IsSquare (x * x + 1) := by
    refine ⟨(f : ZMod p) * (c : ZMod p)⁻¹, ?_⟩
    have hf : (c : ZMod p) ^ 2 + (a : ZMod p) ^ 2 = (f : ZMod p) ^ 2 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) hca
    calc x * x + 1
        = ((a : ZMod p) * (c : ZMod p)⁻¹) * ((a : ZMod p) * (c : ZMod p)⁻¹) +
            ((c : ZMod p) * (c : ZMod p)⁻¹) * ((c : ZMod p) * (c : ZMod p)⁻¹) := by
          dsimp [x]; rw [hcinv, mul_one]
      _ = ((c : ZMod p) ^ 2 + (a : ZMod p) ^ 2) * ((c : ZMod p)⁻¹) ^ 2 := by ring
      _ = (f : ZMod p) ^ 2 * ((c : ZMod p)⁻¹) ^ 2 := by rw [hf]
      _ = ((f : ZMod p) * (c : ZMod p)⁻¹) * ((f : ZMod p) * (c : ZMod p)⁻¹) := by ring
  have hsq2 : IsSquare (y * y + 1) := by
    refine ⟨(e : ZMod p) * (c : ZMod p)⁻¹, ?_⟩
    have he : (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = (e : ZMod p) ^ 2 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) hbc
    calc y * y + 1
        = ((b : ZMod p) * (c : ZMod p)⁻¹) * ((b : ZMod p) * (c : ZMod p)⁻¹) +
            ((c : ZMod p) * (c : ZMod p)⁻¹) * ((c : ZMod p) * (c : ZMod p)⁻¹) := by
          dsimp [y]; rw [hcinv, mul_one]
      _ = ((b : ZMod p) ^ 2 + (c : ZMod p) ^ 2) * ((c : ZMod p)⁻¹) ^ 2 := by ring
      _ = (e : ZMod p) ^ 2 * ((c : ZMod p)⁻¹) ^ 2 := by rw [he]
      _ = ((e : ZMod p) * (c : ZMod p)⁻¹) * ((e : ZMod p) * (c : ZMod p)⁻¹) := by ring
  have hsq3 : IsSquare (x * x + y * y) := by
    refine ⟨(d : ZMod p) * (c : ZMod p)⁻¹, ?_⟩
    have hd : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = (d : ZMod p) ^ 2 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) hab
    calc x * x + y * y
        = ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) * ((c : ZMod p)⁻¹) ^ 2 := by
          dsimp [x, y]; ring
      _ = (d : ZMod p) ^ 2 * ((c : ZMod p)⁻¹) ^ 2 := by rw [hd]
      _ = ((d : ZMod p) * (c : ZMod p)⁻¹) * ((d : ZMod p) * (c : ZMod p)⁻¹) := by ring
  have hs1 := sqList_any_of_isSquare hsq1
  have hs2 := sqList_any_of_isSquare hsq2
  have hs3 := sqList_any_of_isSquare hsq3
  rw [zmod_sq_add_one_val hp.one_lt] at hs1
  rw [zmod_sq_add_one_val hp.one_lt] at hs2
  rw [zmod_sq_add_sq_val] at hs3
  exact ⟨hs1, hs2, hs3⟩

private lemma cuboid_mod_prime_dvd_prod {p : ℕ} (hp : Nat.Prime p)
    (hchk : checkNoNontrivialCuboidMod p = true)
    {a b c d e f g : ℕ} (h : IsPerfectCuboid a b c d e f g) :
    p ∣ a * b * c := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  by_contra hndvd
  have hna : ¬ p ∣ a := fun ha => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) c)
  have hnb : ¬ p ∣ b := fun hb => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb a) c)
  have hnc : ¬ p ∣ c := fun hc => hndvd (dvd_mul_of_dvd_right hc (a * b))
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hb0 : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hc0 : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hcinv : (c : ZMod p) * (c : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hc0
  let x : ZMod p := (a : ZMod p) * (c : ZMod p)⁻¹
  let y : ZMod p := (b : ZMod p) * (c : ZMod p)⁻¹
  have hxval0 : x.val ≠ 0 := fun hv =>
    (mul_ne_zero ha0 (inv_ne_zero hc0)) ((ZMod.val_eq_zero x).mp hv)
  have hyval0 : y.val ≠ 0 := fun hv =>
    (mul_ne_zero hb0 (inv_ne_zero hc0)) ((ZMod.val_eq_zero y).mp hv)
  rcases h with ⟨⟨_, _, _, hab, hbc, hca⟩, hdiag⟩
  rcases zmod_brick_normalized hp hab hbc hca hnc with ⟨hs1_raw, hs2_raw, hs3_raw⟩
  have hs1 : (sqList p).any (· == (x.val * x.val + 1) % p) = true := hs1_raw
  have hs2 : (sqList p).any (· == (y.val * y.val + 1) % p) = true := hs2_raw
  have hs3 : (sqList p).any (· == (x.val * x.val + y.val * y.val) % p) = true := hs3_raw
  have hsq4 : IsSquare (x * x + y * y + 1) := by
    refine ⟨(g : ZMod p) * (c : ZMod p)⁻¹, ?_⟩
    have hg : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = (g : ZMod p) ^ 2 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) hdiag
    calc x * x + y * y + 1
        = ((a : ZMod p) * (c : ZMod p)⁻¹) * ((a : ZMod p) * (c : ZMod p)⁻¹) +
            ((b : ZMod p) * (c : ZMod p)⁻¹) * ((b : ZMod p) * (c : ZMod p)⁻¹) +
            ((c : ZMod p) * (c : ZMod p)⁻¹) * ((c : ZMod p) * (c : ZMod p)⁻¹) := by
          dsimp [x, y]; rw [hcinv, mul_one]
      _ = ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2) * ((c : ZMod p)⁻¹) ^ 2 := by ring
      _ = (g : ZMod p) ^ 2 * ((c : ZMod p)⁻¹) ^ 2 := by rw [hg]
      _ = ((g : ZMod p) * (c : ZMod p)⁻¹) * ((g : ZMod p) * (c : ZMod p)⁻¹) := by ring
  have hs4 := sqList_any_of_isSquare hsq4
  rw [zmod_sq_add_sq_add_one_val hp.one_lt] at hs4
  have hall := List.all_eq_true.mp hchk x.val (List.mem_range.mpr (ZMod.val_lt x))
  have hall2 := List.all_eq_true.mp hall y.val (List.mem_range.mpr (ZMod.val_lt y))
  have hif_false : (x.val == 0 || y.val == 0) = false := by simp [hxval0, hyval0]
  rw [hif_false] at hall2
  simp [hs1, hs2, hs3, hs4] at hall2

private lemma euler_brick_mod_prime_dvd_prod {p : ℕ} (hp : Nat.Prime p)
    (hchk : checkNoNontrivialEulerBrickMod p = true)
    {a b c d e f : ℕ} (h : IsEulerBrick a b c d e f) :
    p ∣ a * b * c := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  by_contra hndvd
  have hna : ¬ p ∣ a := fun ha => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) c)
  have hnb : ¬ p ∣ b := fun hb => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb a) c)
  have hnc : ¬ p ∣ c := fun hc => hndvd (dvd_mul_of_dvd_right hc (a * b))
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hb0 : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hc0 : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  let x : ZMod p := (a : ZMod p) * (c : ZMod p)⁻¹
  let y : ZMod p := (b : ZMod p) * (c : ZMod p)⁻¹
  have hxval0 : x.val ≠ 0 := fun hv =>
    (mul_ne_zero ha0 (inv_ne_zero hc0)) ((ZMod.val_eq_zero x).mp hv)
  have hyval0 : y.val ≠ 0 := fun hv =>
    (mul_ne_zero hb0 (inv_ne_zero hc0)) ((ZMod.val_eq_zero y).mp hv)
  rcases h with ⟨_, _, _, hab, hbc, hca⟩
  rcases zmod_brick_normalized hp hab hbc hca hnc with ⟨hs1_raw, hs2_raw, hs3_raw⟩
  have hs1 : (sqList p).any (· == (x.val * x.val + 1) % p) = true := hs1_raw
  have hs2 : (sqList p).any (· == (y.val * y.val + 1) % p) = true := hs2_raw
  have hs3 : (sqList p).any (· == (x.val * x.val + y.val * y.val) % p) = true := hs3_raw
  have hall := List.all_eq_true.mp hchk x.val (List.mem_range.mpr (ZMod.val_lt x))
  have hall2 := List.all_eq_true.mp hall y.val (List.mem_range.mpr (ZMod.val_lt y))
  have hif_false : (x.val == 0 || y.val == 0) = false := by simp [hxval0, hyval0]
  rw [hif_false] at hall2
  simp [hs1, hs2, hs3] at hall2

private lemma cuboid_mod_prime_not_dvd_g_aux {p : ℕ} (hp : Nat.Prime p)
    (hchk : checkNoZeroGMod p = true)
    {a b c d e f g : ℕ}
    (hab : a ^ 2 + b ^ 2 = d ^ 2) (hbc : b ^ 2 + c ^ 2 = e ^ 2) (hca : c ^ 2 + a ^ 2 = f ^ 2)
    (hdiag : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2)
    (hpg : p ∣ g) (hnc : ¬ p ∣ c) : False := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hc0 : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hg0 : (g : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff g p).mpr hpg
  have hcinv : (c : ZMod p) * (c : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hc0
  let x : ZMod p := (a : ZMod p) * (c : ZMod p)⁻¹
  let y : ZMod p := (b : ZMod p) * (c : ZMod p)⁻¹
  rcases zmod_brick_normalized hp hab hbc hca hnc with ⟨hs1_raw, hs2_raw, hs3_raw⟩
  have hs1 : (sqList p).any (· == (x.val * x.val + 1) % p) = true := hs1_raw
  have hs2 : (sqList p).any (· == (y.val * y.val + 1) % p) = true := hs2_raw
  have hs3 : (sqList p).any (· == (x.val * x.val + y.val * y.val) % p) = true := hs3_raw
  have hz0 : x * x + y * y + 1 = 0 := by
    have hg : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = (g : ZMod p) ^ 2 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) hdiag
    calc x * x + y * y + 1
        = ((a : ZMod p) * (c : ZMod p)⁻¹) * ((a : ZMod p) * (c : ZMod p)⁻¹) +
            ((b : ZMod p) * (c : ZMod p)⁻¹) * ((b : ZMod p) * (c : ZMod p)⁻¹) +
            ((c : ZMod p) * (c : ZMod p)⁻¹) * ((c : ZMod p) * (c : ZMod p)⁻¹) := by
          dsimp [x, y]; rw [hcinv, mul_one]
      _ = ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2) * ((c : ZMod p)⁻¹) ^ 2 := by ring
      _ = (g : ZMod p) ^ 2 * ((c : ZMod p)⁻¹) ^ 2 := by rw [hg]
      _ = 0 := by simp [hg0]
  have hz_mod : (x.val * x.val + y.val * y.val + 1) % p = 0 := by
    rw [← zmod_sq_add_sq_add_one_val hp.one_lt, hz0, ZMod.val_zero]
  have hall := List.all_eq_true.mp hchk x.val (List.mem_range.mpr (ZMod.val_lt x))
  have hall2 := List.all_eq_true.mp hall y.val (List.mem_range.mpr (ZMod.val_lt y))
  simp [hs1, hs2, hs3, hz_mod] at hall2

private lemma cuboid_mod_prime_not_dvd_g {p : ℕ} (hp : Nat.Prime p)
    (hchk : checkNoZeroGMod p = true)
    {a b c d e f g : ℕ} (h : IsPerfectCuboid a b c d e f g) (hprim : IsPrimitiveBrick a b c) :
    ¬ p ∣ g := by
  intro hpg
  rcases h with ⟨⟨_, _, _, hab, hbc, hca⟩, hdiag⟩
  have hnot_all : ¬ (p ∣ a ∧ p ∣ b ∧ p ∣ c) := by
    rintro ⟨hpa, hpb, hpc⟩
    have hdvd : p ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd hpa (Nat.dvd_gcd hpb hpc)
    rw [hprim] at hdvd
    exact Nat.Prime.not_dvd_one hp hdvd
  by_cases hpc : p ∣ c
  · by_cases hpa : p ∣ a
    · have hnb : ¬ p ∣ b := fun hpb => hnot_all ⟨hpa, hpb, hpc⟩
      exact cuboid_mod_prime_not_dvd_g_aux hp hchk hca hab hbc
        (by linarith) hpg hnb
    · exact cuboid_mod_prime_not_dvd_g_aux hp hchk hbc hca hab
        (by linarith) hpg hpa
  · exact cuboid_mod_prime_not_dvd_g_aux hp hchk hab hbc hca hdiag hpg hpc

/-- **`5 ∣ a*b*c` Theorem (holds for all Euler bricks).** -/
theorem euler_brick_five_dvd {a b c d e f : ℕ} (h : IsEulerBrick a b c d e f) :
    5 ∣ a * b * c :=
  euler_brick_mod_prime_dvd_prod (by decide) (by decide) h

/-- **`7 ∣ a*b*c` and `7 ∤ g` for primitive perfect cuboids.** -/
theorem primitive_perfect_cuboid_seven_dvd_and_g {a b c d e f g : ℕ}
    (h : IsPerfectCuboid a b c d e f g) (hprim : IsPrimitiveBrick a b c) :
    7 ∣ a * b * c ∧ ¬ 7 ∣ g :=
  ⟨cuboid_mod_prime_dvd_prod (by decide) (by decide) h,
   cuboid_mod_prime_not_dvd_g (by decide) (by decide) h hprim⟩

/-- **`11 ∣ a*b*c` and `11 ∤ g` for primitive perfect cuboids (with `11 ∣ a*b*c` already forced for
all Euler bricks).** -/
theorem primitive_perfect_cuboid_eleven_dvd_and_g {a b c d e f g : ℕ}
    (h : IsPerfectCuboid a b c d e f g) (hprim : IsPrimitiveBrick a b c) :
    11 ∣ a * b * c ∧ ¬ 11 ∣ g :=
  ⟨euler_brick_mod_prime_dvd_prod (by decide) (by decide) h.1,
   cuboid_mod_prime_not_dvd_g (by decide) (by decide) h hprim⟩

/-- **`19 ∣ a*b*c` and `19 ∤ g` for primitive perfect cuboids.** -/
theorem primitive_perfect_cuboid_nineteen_dvd_and_g {a b c d e f g : ℕ}
    (h : IsPerfectCuboid a b c d e f g) (hprim : IsPrimitiveBrick a b c) :
    19 ∣ a * b * c ∧ ¬ 19 ∣ g :=
  ⟨cuboid_mod_prime_dvd_prod (by decide) (by decide) h,
   cuboid_mod_prime_not_dvd_g (by decide) (by decide) h hprim⟩

/-- **Combined Unconditional Necessary Conditions for Primitive Perfect Cuboids:**
Every primitive perfect cuboid `(a, b, c, d, e, f, g)` satisfies
`12640320 ∣ a * b * c` (`64 * 27 * 5 * 7 * 11 * 19 ∣ a * b * c`) and
`Nat.Coprime g (2 * 3 * 7 * 11 * 19)`. -/
theorem primitive_perfect_cuboid_necessary_conditions {a b c d e f g : ℕ}
    (h : IsPerfectCuboid a b c d e f g) (hprim : IsPrimitiveBrick a b c) :
    12640320 ∣ a * b * c ∧ Nat.Coprime g (2 * 3 * 7 * 11 * 19) := by
  have h64 : 64 ∣ a * b * c := (primitive_euler_brick_two_adic h.1 hprim).2
  have h27 : 27 ∣ a * b * c := (primitive_euler_brick_three_adic h.1 hprim).2
  have h5 : 5 ∣ a * b * c := euler_brick_five_dvd h.1
  rcases primitive_perfect_cuboid_seven_dvd_and_g h hprim with ⟨h7, hg7⟩
  rcases primitive_perfect_cuboid_eleven_dvd_and_g h hprim with ⟨h11, hg11⟩
  rcases primitive_perfect_cuboid_nineteen_dvd_and_g h hprim with ⟨h19, hg19⟩
  have hg2 : ¬ 2 ∣ g := (primitive_perfect_cuboid_g_odd h hprim).2
  have hg3 : ¬ 3 ∣ g := primitive_perfect_cuboid_three_not_dvd_g h hprim
  refine ⟨?_, ?_⟩
  · have h_64_27 : 64 * 27 ∣ a * b * c :=
      (by decide : Nat.Coprime 64 27).mul_dvd_of_dvd_of_dvd h64 h27
    have h_5 : 64 * 27 * 5 ∣ a * b * c :=
      (by decide : Nat.Coprime (64 * 27) 5).mul_dvd_of_dvd_of_dvd h_64_27 h5
    have h_7 : 64 * 27 * 5 * 7 ∣ a * b * c :=
      (by decide : Nat.Coprime (64 * 27 * 5) 7).mul_dvd_of_dvd_of_dvd h_5 h7
    have h_11 : 64 * 27 * 5 * 7 * 11 ∣ a * b * c :=
      (by decide : Nat.Coprime (64 * 27 * 5 * 7) 11).mul_dvd_of_dvd_of_dvd h_7 h11
    have h_19 : 64 * 27 * 5 * 7 * 11 * 19 ∣ a * b * c :=
      (by decide : Nat.Coprime (64 * 27 * 5 * 7 * 11) 19).mul_dvd_of_dvd_of_dvd h_11 h19
    simpa [show 64 * 27 * 5 * 7 * 11 * 19 = 12640320 by norm_num] using h_19
  · have cg2 : Nat.Coprime g 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hg2).symm
    have cg3 : Nat.Coprime g 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hg3).symm
    have cg7 : Nat.Coprime g 7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hg7).symm
    have cg11 : Nat.Coprime g 11 := ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr hg11).symm
    have cg19 : Nat.Coprime g 19 := ((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr hg19).symm
    exact (((cg2.mul_right cg3).mul_right cg7).mul_right cg11).mul_right cg19

end MATH10033
