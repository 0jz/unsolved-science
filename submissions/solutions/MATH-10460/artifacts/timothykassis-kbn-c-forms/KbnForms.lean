import Mathlib

namespace Catalog10460

def denominator (k b c : ℤ) : ℤ := Int.gcd (k+c) (b-1)

def term (k b c : ℤ) (n : ℕ) : ℤ := (k*b^n+c) / denominator k b c

def positivePrime (z : ℤ) : Prop := z.toNat.Prime

theorem denominator_dvd (k b c : ℤ) (n : ℕ) :
    denominator k b c ∣ k*b^n+c := by
  have h : denominator k b c ∣ b-1 := Int.gcd_dvd_right _ _
  have h' : denominator k b c ∣ k+c := Int.gcd_dvd_left _ _
  induction n with
  | zero => simpa using h'
  | succ n ih =>
    convert dvd_add (dvd_mul_of_dvd_right h (k*b^n)) ih using 1
    ring

private theorem properFactor {z d : ℤ} (hd : 1 < d) (hz : d < z) (h : d ∣ z) :
    ¬ positivePrime z := by
  obtain ⟨a, ha⟩ := h
  have h₁ : 0 ≤ d := by omega
  have h₂ : 0 ≤ z := by omega
  have h₃ : 0 ≤ a := by by_contra! hh; nlinarith [mul_neg_of_pos_of_neg (by omega : 0 < d) hh]
  have he : z.toNat = d.toNat * a.toNat := by
    zify
    simpa [Int.toNat_of_nonneg, h₁, h₂, h₃] using ha
  intro hp
  exact (Nat.prime_def_lt'.mp hp).2 d.toNat (by omega) (by omega) ⟨_, he⟩

theorem missing_coprimality (n : ℕ) : ¬ positivePrime (term 2 2 2 n) := by
  have ht : term 2 2 2 n = 2*(2:ℤ)^n+2 := by simp [term, denominator]
  rw [ht]
  apply properFactor (d := 2) (by decide) (by linarith [show 0 < (2:ℤ)^n by positivity])
  exact ⟨2^n+1, by ring⟩

theorem cube_factors (n : ℕ) : term 1 8 1 n =
    ((2:ℤ)^n+1)*(4^n-2^n+1) := by
  have ht : denominator 1 8 1 = 1 := by decide
  simp only [term, ht, Int.ediv_one, one_mul]
  rw [show (8:ℤ) = 2^3 by decide, show (4:ℤ) = 2^2 by decide,
    pow_right_comm (2:ℤ) 3 n, pow_right_comm (2:ℤ) 2 n]
  ring

theorem cube_composite (n : ℕ) (hn : 1 ≤ n) : ¬ positivePrime (term 1 8 1 n) := by
  rw [cube_factors]
  have hx : (2:ℤ) ≤ 2^n := by simpa using (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hn)
  rw [show (4:ℤ) = 2^2 by decide, pow_right_comm (2:ℤ) 2 n]
  apply properFactor (d := (2:ℤ)^n+1) (by omega) _ (dvd_mul_right ..)
  have h : 1 < ((2:ℤ)^n)^2-2^n+1 := by nlinarith
  nlinarith [mul_pos (by omega : 0 < (2:ℤ)^n+1) (sub_pos.mpr h)]

/-- A finite table checks one period and supplies a divisor with that period. -/
private theorem periodic_cover (k c : ℤ) (t : ℕ) (ht : 0 < t) (p : Fin m → ℤ)
    (table : ∀ r : Fin t, ∃ i, (2:ℤ)^t ≡ 1 [ZMOD p i] ∧
      k*2^(r:ℕ)+c ≡ 0 [ZMOD p i]) (n : ℕ) :
    ∃ i, p i ∣ k*2^n+c := by
  obtain ⟨i, h, hr⟩ := table ⟨n%t, Nat.mod_lt _ ht⟩
  refine ⟨i, Int.modEq_zero_iff_dvd.mp ?_⟩
  have e : (2:ℤ)^n ≡ 2^(n%t) [ZMOD p i] := by
    conv_lhs => rw [← Nat.mod_add_div n t, pow_add, pow_mul]
    simpa using (Int.ModEq.refl ((2:ℤ)^(n%t))).mul (h.pow (n/t))
  exact (((Int.ModEq.refl k).mul e).add (Int.ModEq.refl c)).trans hr

private def plusDivisor : Fin 7 → ℤ := ![3,5,7,13,19,37,73]
private def minusDivisor : Fin 6 → ℤ := ![3,5,7,13,17,241]

theorem plus_cover (n : ℕ) : ∃ i, plusDivisor i ∣ term 78557 2 1 n := by
  have ht : denominator 78557 2 1 = 1 := by decide
  simpa [term, ht] using periodic_cover 78557 1 36 (by decide) plusDivisor (by decide) n

theorem minus_cover (n : ℕ) : ∃ i, minusDivisor i ∣ term 509203 2 (-1) n := by
  have ht : denominator 509203 2 (-1) = 1 := by decide
  simpa [term, ht] using periodic_cover 509203 (-1) 24 (by decide) minusDivisor (by decide) n

theorem plus_composite (n : ℕ) : ¬ positivePrime (term 78557 2 1 n) := by
  obtain ⟨i, hi⟩ := plus_cover n
  have bounds : ∀ j, 1 < plusDivisor j ∧ plusDivisor j ≤ 73 := by decide
  have ht : denominator 78557 2 1 = 1 := by decide
  have h : 0 < (2:ℤ)^n := by positivity
  apply properFactor (bounds i).1 _ hi
  simp [term, ht]
  linarith [(bounds i).2, show 1 ≤ (2:ℤ)^n by omega]

theorem minus_composite (n : ℕ) : ¬ positivePrime (term 509203 2 (-1) n) := by
  obtain ⟨i, hi⟩ := minus_cover n
  have bounds : ∀ j, 1 < minusDivisor j ∧ minusDivisor j ≤ 241 := by decide
  have ht : denominator 509203 2 (-1) = 1 := by decide
  have h : 0 < (2:ℤ)^n := by positivity
  apply properFactor (bounds i).1 _ hi
  simp [term, ht]
  linarith [(bounds i).2, show 1 ≤ (2:ℤ)^n by omega]

theorem base_four_prime_iff (n : ℕ) : positivePrime (term 1 4 (-1) n) ↔ n = 2 := by
  by_cases h : n < 3
  · unfold positivePrime
    interval_cases n <;> decide
  have hn : 3 ≤ n := by omega
  have hx : 8 ≤ (2:ℕ)^n := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hn
  let x := (2:ℕ)^n
  change 8 ≤ x at hx
  let z := term 1 4 (-1) n
  have hd : denominator 1 4 (-1) = 3 := by decide
  have hnum : (1:ℤ)*4^n+(-1) = ((x:ℤ)-1)*(x+1) := by
    simp only [x, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (4:ℤ) = 2^2 by decide, pow_right_comm (2:ℤ) 2 n]
    ring
  have he : z*3 = ((x:ℤ)-1)*(x+1) := by
    have hdvd := denominator_dvd 1 4 (-1) n
    rw [hd] at hdvd
    exact (Int.ediv_mul_cancel hdvd).trans hnum
  have large : (x:ℤ)+1 < z := by
    nlinarith [mul_pos (by omega : (0:ℤ) < x-4) (by omega : (0:ℤ) < x+1)]
  have hprod : z.toNat*3 = (x-1)*(x+1) := by
    zify
    rw [Int.toNat_of_nonneg (by omega), Nat.cast_sub (by omega)]
    push_cast
    exact he
  constructor
  · intro hp
    change Nat.Prime z.toNat at hp
    have dv : z.toNat ∣ (x-1)*(x+1) := ⟨3, hprod.symm⟩
    rcases hp.dvd_mul.mp dv with h₁ | h₂
    · have := Nat.le_of_dvd (by omega : 0 < x-1) h₁
      omega
    · have := Nat.le_of_dvd (by omega : 0 < x+1) h₂
      omega
  · omega

def admissible (k b c : ℤ) : Prop :=
  1 ≤ k ∧ 2 ≤ b ∧ c ≠ 0 ∧ Int.gcd k c = 1 ∧ Int.gcd b c = 1

def primeValues (k b c : ℤ) : Set ℤ :=
  {z | positivePrime z ∧ ∃ n : ℕ, 1 ≤ n ∧ term k b c n = z}

theorem literal_claim_false : ¬ ∀ k b c, admissible k b c →
    (primeValues k b c).Infinite := by
  intro all
  have empty : primeValues 1 8 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨hp, n, hn, rfl⟩
    exact cube_composite n hn hp
  have inf := all 1 8 1 (by unfold admissible; decide)
  simp [empty] at inf

theorem small_prime_values :
    positivePrime (term 1 2 1 1) ∧ positivePrime (term 1 2 1 2) ∧
    positivePrime (term 1 2 1 4) := by
  unfold positivePrime
  decide

/-- Proposed explicit exception language. Each progression has a fixed
polynomial formula for a proper divisor of every sufficiently late term. -/
def factorCertificate (k b c : ℤ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ ∀ r : Fin t,
    ∃ (a : ℕ) (f : Polynomial ℚ) (start : ℕ), 2 ≤ a ∧
      ∀ j ≥ start, ∃ d : ℤ, (d : ℚ) = f.eval ((a : ℚ)^j) ∧
        1 < d ∧ d < term k b c (t*j+r) ∧ d ∣ term k b c (t*j+r)

theorem certificate_finite {k b c : ℤ} (h : factorCertificate k b c) :
    (primeValues k b c).Finite := by
  classical
  obtain ⟨t, ht, branches⟩ := h
  choose a f start _ha proof using branches
  let bound := Finset.univ.sup start
  apply ((Set.finite_Iio (t*bound)).image (term k b c)).subset
  rintro _ ⟨hp, n, _, rfl⟩
  refine ⟨n, ?_, rfl⟩
  change n < t*bound
  by_contra! hlarge
  let r : Fin t := ⟨n%t, Nat.mod_lt _ ht⟩
  have hb : start r ≤ bound := Finset.le_sup (Finset.mem_univ r)
  have hj : start r ≤ n/t := hb.trans ((Nat.le_div_iff_mul_le ht).mpr (by
    simpa [Nat.mul_comm] using hlarge))
  obtain ⟨d, _, hd, hlt, hdvd⟩ := proof r (n/t) hj
  have split : t*(n/t)+(r:ℕ) = n := by
    simpa [r, Nat.add_comm] using Nat.mod_add_div n t
  rw [split] at hlt hdvd
  exact properFactor hd hlt hdvd hp

/-- A question proposed for the catalog, with a specified class of exceptions. -/
def proposedQuestion : Prop :=
  ∀ k b c, admissible k b c → ¬ factorCertificate k b c →
    (primeValues k b c).Infinite

end Catalog10460
