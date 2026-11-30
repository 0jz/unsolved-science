import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A counterexample to the completely additive decomposition in Conjecture 3
of De Koninck, Kátai and Phong (2019).

Using one common phase modulo one is a relaxation of requiring literal
equality to the fixed value on the exceptional primes. The negative result
does not even require that the prospective factors be completely additive.
-/

open Set Filter

namespace ConsecutivePhases

def Integral (x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ)

noncomputable def witness (n : ℕ) : ℝ :=
  Real.sqrt 2 * ((n.factorization 2 : ℝ) + 2 * (n.factorization 3 : ℝ))

def CompletelyAdditive (f : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n

/-- A set has positive lower natural density iff its count eventually exceeds
a positive rational multiple of the interval length. -/
noncomputable def PositiveLowerDensity (s : Set ℕ) : Prop := by
  classical
  exact ∃ d : ℕ, 0 < d ∧ ∃ N₀, ∀ N ≥ N₀, N ≤ d * ((Finset.range N).filter (· ∈ s)).card

def HasStrongLimitModOne (f : ℕ → ℝ) : Prop :=
  ∃ s : Set ℕ, (∀ n ∈ s, 0 < n) ∧ PositiveLowerDensity s ∧
    ∃ limit : ℝ, 0 ≤ limit ∧ limit < 1 ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ∈ s, N ≤ n →
        ∃ z : ℤ, |f (n + 1) - f n - limit - (z : ℝ)| < ε

def SummablySparse (B : Set ℕ) : Prop :=
  Summable (B.indicator (fun n : ℕ => (1 : ℝ) / n))

/-- This version grants an arbitrary real common phase and allows the
exceptional prime values to differ from it by integers. -/
def SinglePhaseDecomposition (f : ℕ → ℝ) : Prop :=
  ∃ (d : ℝ) (u v : ℕ → ℝ) (k : ℕ) (B : Set ℕ) (θ : ℝ),
    0 < k ∧ SummablySparse B ∧
    (∀ n : ℕ, 0 < n → f n = d * Real.log (n : ℝ) + u n + v n) ∧
    (∀ n : ℕ, 0 < n → Integral ((k : ℝ) * u n)) ∧
    (∀ p : ℕ, p.Prime → p ∈ B → Integral (v p - θ)) ∧
    (∀ p : ℕ, p.Prime → p ∉ B → Integral (v p))

theorem witness_completely_additive : CompletelyAdditive witness := by
  intro m n hm hn
  simp only [witness, Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.cast_add]
  ring

private theorem increment_on_progression (k : ℕ) :
    witness (12 * k + 1 + 1) - witness (12 * k + 1) = Real.sqrt 2 := by
  have ha₂ : ¬ 2 ∣ 12 * k + 1 := by omega
  have ha₃ : ¬ 3 ∣ 12 * k + 1 := by omega
  have hb₃ : ¬ 3 ∣ 12 * k + 1 + 1 := by omega
  have hc₂ : ¬ 2 ∣ 6 * k + 1 := by omega
  have hb₂ : (12 * k + 1 + 1).factorization 2 = 1 := by
    have h : 12 * k + 1 + 1 = 2 * (6 * k + 1) := by omega
    rw [h, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hc₂, Nat.prime_two.factorization_self, add_zero]
  simp [witness, hb₂, Nat.factorization_eq_zero_of_not_dvd ha₂,
    Nat.factorization_eq_zero_of_not_dvd ha₃, Nat.factorization_eq_zero_of_not_dvd hb₃]

private def progression : Set ℕ := Set.range (fun j : ℕ => 12 * j + 1)

private theorem progression_density : PositiveLowerDensity progression := by
  classical
  refine ⟨24, by decide, 24, ?_⟩
  intro N hN
  let e : ℕ ↪ ℕ := ⟨fun j => 12 * j + 1, fun a b h => by
    change 12 * a + 1 = 12 * b + 1 at h
    omega⟩
  have sub : (Finset.range (N / 12)).map e ⊆ (Finset.range N).filter (· ∈ progression) := by
    intro n hn
    obtain ⟨j, hj, hjn⟩ := Finset.mem_map.mp hn
    have hj' := Finset.mem_range.mp hj
    change 12 * j + 1 = n at hjn
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), ⟨j, hjn⟩⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_map, Finset.card_range] at h
  omega

theorem witness_has_strong_limit : HasStrongLimitModOne witness := by
  have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hlow : 1 ≤ Real.sqrt 2 := by nlinarith
  have hhigh : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨progression, ?_, progression_density, Real.sqrt 2 - 1,
    by linarith, by linarith, ?_⟩
  · rintro n ⟨j, rfl⟩
    exact Nat.succ_pos (12 * j)
  · intro ε hε
    refine ⟨0, ?_⟩
    rintro n ⟨j, rfl⟩ _
    refine ⟨1, ?_⟩
    rw [increment_on_progression]
    have h : Real.sqrt 2 - (Real.sqrt 2 - 1) - (↑(1 : ℤ) : ℝ) = 0 := by push_cast; ring
    rwa [h, abs_zero]

private theorem infinitely_many_primes_outside (B : Set ℕ) (hB : SummablySparse B) :
    {p : ℕ | p.Prime ∧ p ∉ B}.Infinite := by
  classical
  by_contra h
  have hf : {p : ℕ | p.Prime ∧ p ∉ B}.Finite := by
    by_contra hf
    exact h hf
  apply not_summable_one_div_on_primes
  apply (Summable.indicator hB {p : ℕ | p.Prime}).congr_cofinite
  filter_upwards [hf.eventually_cofinite_notMem] with p hp
  by_cases hp' : p.Prime
  · have hpB : p ∈ B := by
      by_contra hpB
      exact hp ⟨hp', hpB⟩
    simp [Set.indicator_of_mem, hp', hpB]
  · simp [Set.indicator_of_notMem, hp']

private theorem two_primes_outside (B : Set ℕ) (hB : SummablySparse B) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∉ B ∧ q ∉ B ∧
      p ≠ 2 ∧ p ≠ 3 ∧ q ≠ 2 ∧ q ≠ 3 ∧ p ≠ q := by
  have h := infinitely_many_primes_outside B hB
  obtain ⟨p, hp, h23⟩ := h.exists_notMem_finset {2, 3}
  obtain ⟨q, hq, h23p⟩ := h.exists_notMem_finset {2, 3, p}
  have hp₂ : p ≠ 2 := by
    intro e; apply h23; simp [e]
  have hp₃ : p ≠ 3 := by
    intro e; apply h23; simp [e]
  have hq₂ : q ≠ 2 := by
    intro e; apply h23p; simp [e]
  have hq₃ : q ≠ 3 := by
    intro e; apply h23p; simp [e]
  have hqp : q ≠ p := by
    intro e; apply h23p; simp [e]
  exact ⟨p, q, hp.1, hq.1, hp.2, hq.2, hp₂, hp₃, hq₂, hq₃, Ne.symm hqp⟩

private theorem witness_zero_on_prime {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
    witness p = 0 := by
  have hp₂ : ¬ 2 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with e | e
    · omega
    · exact h₂ e.symm
  have hp₃ : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with e | e
    · omega
    · exact h₃ e.symm
  simp [witness, Nat.factorization_eq_zero_of_not_dvd hp₂,
    Nat.factorization_eq_zero_of_not_dvd hp₃]

private theorem log_multiple_rigidity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a : ℝ) (ha : Integral (a * Real.log (p : ℝ)))
    (hb : Integral (a * Real.log (q : ℝ))) : a = 0 := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨w, hw⟩ := hb
  by_contra ha0
  have lp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have lq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hz
    exact (mul_ne_zero ha0 lp.ne') hz
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hw
    exact (mul_ne_zero ha0 lq.ne') hw
  have heq : (w : ℝ) * Real.log (p : ℝ) = (z : ℝ) * Real.log (q : ℝ) := by
    rw [← hz, ← hw]
    ring
  have heqabs := congrArg (fun x : ℝ => |x|) heq
  rw [abs_mul, abs_mul, abs_of_pos lp, abs_of_pos lq] at heqabs
  have hpows : (p : ℝ)^w.natAbs = (q : ℝ)^z.natAbs := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hp0 _)) (Set.mem_Ioi.mpr (pow_pos hq0 _))
    rw [Real.log_pow, Real.log_pow]
    simpa only [Nat.cast_natAbs, Int.cast_abs] using heqabs
  have hnat : p^w.natAbs = q^z.natAbs := by exact_mod_cast hpows
  have hdiv : p ∣ q^z.natAbs := by
    rw [← hnat]
    exact dvd_pow_self p (by simpa using hw0)
  exact hpq (((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hdiv)).resolve_left hp.ne_one)

private theorem irrational_multiple_not_integral (k : ℕ) (hk : 0 < k) :
    ¬ Integral ((k : ℝ) * Real.sqrt 2) := by
  rintro ⟨z, hz⟩
  have hirr := irrational_sqrt_two.natCast_mul hk.ne'
  exact hirr ⟨(z : ℚ), by simpa using hz.symm⟩

private theorem integral_add {a b : ℝ} : Integral a → Integral b → Integral (a + b) := by
  rintro ⟨z, rfl⟩ ⟨w, rfl⟩
  exact ⟨z + w, by push_cast; rfl⟩

private theorem integral_sub {a b : ℝ} : Integral a → Integral b → Integral (a - b) := by
  rintro ⟨z, rfl⟩ ⟨w, rfl⟩
  exact ⟨z - w, by push_cast; rfl⟩

private theorem integral_scale (k : ℕ) {a : ℝ} : Integral a → Integral ((k : ℝ) * a) := by
  rintro ⟨z, rfl⟩
  exact ⟨(k : ℤ) * z, by push_cast; rfl⟩

private theorem witness_two : witness 2 = Real.sqrt 2 := by
  simp [witness, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]

private theorem witness_three : witness 3 = 2 * Real.sqrt 2 := by
  simp [witness, Nat.prime_three.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), mul_comm]

theorem witness_has_no_published_decomposition : ¬ SinglePhaseDecomposition witness := by
  rintro ⟨d, u, v, k, B, θ, hk, hB, hf, hu, hvi, hvo⟩
  obtain ⟨p, q, hp, hq, hpB, hqB, hp₂, hp₃, hq₂, hq₃, hpq⟩ := two_primes_outside B hB
  have outside (r : ℕ) (hr : r.Prime) (hrB : r ∉ B) (hr₂ : r ≠ 2) (hr₃ : r ≠ 3) :
      Integral (((k : ℝ) * d) * Real.log (r : ℝ)) := by
    have hx := hf r hr.pos
    rw [witness_zero_on_prime hr hr₂ hr₃] at hx
    have hh := integral_sub
      (show Integral (0 : ℝ) from ⟨0, by norm_num⟩)
      (integral_add (hu r hr.pos) (integral_scale k (hvo r hr hrB)))
    convert hh using 1
    linear_combination (k : ℝ) * hx.symm
  have kd := log_multiple_rigidity hp hq hpq ((k : ℝ) * d)
    (outside p hp hpB hp₂ hp₃) (outside q hq hqB hq₂ hq₃)
  have hkreal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd : d = 0 := (mul_eq_zero.mp kd).resolve_left hkreal
  have agree (n : ℕ) (hn : 0 < n) : witness n = u n + v n := by
    simpa [hd] using hf n hn
  have h2B : 2 ∈ B := by
    by_contra h
    have hh := integral_add (hu 2 (by decide)) (integral_scale k (hvo 2 Nat.prime_two h))
    apply irrational_multiple_not_integral k hk
    convert hh using 1
    rw [← mul_add, ← agree 2 (by decide), witness_two]
  have h3B : 3 ∈ B := by
    by_contra h
    have hh := integral_add (hu 3 (by decide)) (integral_scale k (hvo 3 Nat.prime_three h))
    apply irrational_multiple_not_integral (k * 2) (by omega)
    convert hh using 1
    rw [← mul_add, ← agree 3 (by decide), witness_three, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hdif := integral_sub (hvi 3 Nat.prime_three h3B) (hvi 2 Nat.prime_two h2B)
  have huDif := integral_sub (hu 3 (by decide)) (hu 2 (by decide))
  have hh := integral_add huDif (integral_scale k hdif)
  apply irrational_multiple_not_integral k hk
  convert hh using 1
  have h3 := agree 3 (by decide)
  have h2 := agree 2 (by decide)
  rw [witness_three] at h3
  rw [witness_two] at h2
  linear_combination (k : ℝ) * (h3 - h2)

theorem conjecture_three_counterexample :
    ∃ f : ℕ → ℝ, CompletelyAdditive f ∧ HasStrongLimitModOne f ∧
      ¬ SinglePhaseDecomposition f :=
  ⟨witness, witness_completely_additive, witness_has_strong_limit,
    witness_has_no_published_decomposition⟩

end ConsecutivePhases
