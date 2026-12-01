import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

namespace OddPrimeSums

def EvenSemiprime (s : ℕ) : Prop :=
  Even s ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ s = a * b

def Catalog (n : ℕ) : Prop :=
  ∃ p s : ℕ, p.Prime ∧ Odd p ∧ EvenSemiprime s ∧ n = p + s

def Represented (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 2 * q

theorem evenSemiprime_iff (s : ℕ) :
    EvenSemiprime s ↔ ∃ q : ℕ, q.Prime ∧ s = 2 * q := by
  constructor
  · rintro ⟨he, a, b, ha, hb, rfl⟩
    rcases ha.eq_two_or_odd' with rfl | hoa
    · exact ⟨b, hb, rfl⟩
    rcases hb.eq_two_or_odd' with rfl | hob
    · exact ⟨a, ha, Nat.mul_comm ..⟩
    obtain ⟨u, hu⟩ := hoa.mul hob
    obtain ⟨v, hv⟩ := he
    omega
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, two_mul q⟩, 2, q, Nat.prime_two, hq, rfl⟩

theorem odd_summand {n p q : ℕ} (ho : Odd n) (h : n = p + 2*q) : Odd p := by
  obtain ⟨k, hk⟩ := ho
  exact ⟨p / 2, by omega⟩

theorem catalog_iff (n : ℕ) (ho : Odd n) : Catalog n ↔ Represented n := by
  constructor
  · rintro ⟨p, s, hp, _, hs, h⟩
    obtain ⟨q, hq, rfl⟩ := (evenSemiprime_iff s).mp hs
    exact ⟨p, q, hp, hq, h⟩
  · rintro ⟨p, q, hp, hq, h⟩
    exact ⟨p, 2*q, hp, odd_summand ho h, (evenSemiprime_iff _).mpr ⟨q,hq,rfl⟩, h⟩

theorem catalog_iff_odd_prime_form (n : ℕ) :
    Catalog n ↔ ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ n = p + 2*q := by
  constructor
  · rintro ⟨p, s, hp, ho, hs, h⟩
    obtain ⟨q, hq, rfl⟩ := (evenSemiprime_iff s).mp hs
    exact ⟨p, q, hp, ho, hq, h⟩
  · rintro ⟨p, q, hp, ho, hq, h⟩
    exact ⟨p, 2*q, hp, ho, (evenSemiprime_iff _).mpr ⟨q, hq, rfl⟩, h⟩

theorem five_fails : ¬ Represented 5 := by
  rintro ⟨p, q, hp, hq, h⟩
  have := hp.two_le
  have := hq.two_le
  omega

theorem seven_works : Represented 7 :=
  ⟨3, 2, by decide, Nat.prime_two, rfl⟩

theorem seven_unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : 7 = p + 2*q) :
    p = 3 ∧ q = 2 := by
  have := hp.two_le
  have := hq.two_le
  omega

-- A leaf searches a fixed list of candidate doubled primes.
private def candidates := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139]

private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

private theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true hp, ?_⟩
  intro d hlo hhi hdiv
  have hmem : d ∈ List.range (p.sqrt + 1) := List.mem_range.mpr (by omega)
  have ht := of_decide_eq_true (List.all_eq_true.mp hd d hmem)
  exact (ht.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdiv)

private def checkOne (n : ℕ) : Bool :=
  candidates.any fun q => primeTest q && primeTest (n - 2*q) && decide (n = (n - 2*q) + 2*q)

private theorem checkOne_sound {n : ℕ} (h : checkOne n = true) : Represented n := by
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp h
  obtain ⟨hpr, he⟩ := Bool.and_eq_true_iff.mp hq
  obtain ⟨hq, hp⟩ := Bool.and_eq_true_iff.mp hpr
  exact ⟨_, q, primeTest_sound hp, primeTest_sound hq, of_decide_eq_true he⟩

-- The node at (d,k) covers 2^d consecutive indices beginning at k.
private def checkBlock : ℕ → ℕ → Bool
  | 0, k => checkOne (7 + 2*k)
  | d+1, k => checkBlock d k && checkBlock d (k + 2^d)

private theorem checkBlock_sound (d k i : ℕ) (h : checkBlock d k = true)
    (lo : k ≤ i) (hi : i < k + 2^d) : Represented (7 + 2*i) := by
  induction d generalizing k with
  | zero =>
    have : i = k := by simp at hi; omega
    subst i
    exact checkOne_sound h
  | succ d ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at hi
    by_cases hm : i < k + 2^d
    · exact ih k hl lo hm
    · exact ih _ hr (by omega) (by omega)

private theorem block0 : checkBlock 7 0 = true := by decide +kernel
private theorem block1 : checkBlock 7 128 = true := by decide +kernel
private theorem block2 : checkBlock 7 256 = true := by decide +kernel
private theorem block3 : checkBlock 7 384 = true := by decide +kernel
private theorem block4 : checkBlock 7 512 = true := by decide +kernel
private theorem block5 : checkBlock 7 640 = true := by decide +kernel
private theorem block6 : checkBlock 7 768 = true := by decide +kernel
private theorem block7 : checkBlock 7 896 = true := by decide +kernel
private theorem block8 : checkBlock 7 1024 = true := by decide +kernel
private theorem block9 : checkBlock 7 1152 = true := by decide +kernel
private theorem block10 : checkBlock 7 1280 = true := by decide +kernel
private theorem block11 : checkBlock 7 1408 = true := by decide +kernel
private theorem block12 : checkBlock 7 1536 = true := by decide +kernel
private theorem block13 : checkBlock 7 1664 = true := by decide +kernel
private theorem block14 : checkBlock 7 1792 = true := by decide +kernel
private theorem block15 : checkBlock 7 1920 = true := by decide +kernel
private theorem block16 : checkBlock 7 2048 = true := by decide +kernel
private theorem block17 : checkBlock 7 2176 = true := by decide +kernel
private theorem block18 : checkBlock 7 2304 = true := by decide +kernel
private theorem block19 : checkBlock 7 2432 = true := by decide +kernel
private theorem block20 : checkBlock 7 2560 = true := by decide +kernel
private theorem block21 : checkBlock 7 2688 = true := by decide +kernel
private theorem block22 : checkBlock 7 2816 = true := by decide +kernel
private theorem block23 : checkBlock 7 2944 = true := by decide +kernel
private theorem block24 : checkBlock 7 3072 = true := by decide +kernel
private theorem block25 : checkBlock 7 3200 = true := by decide +kernel
private theorem block26 : checkBlock 7 3328 = true := by decide +kernel
private theorem block27 : checkBlock 7 3456 = true := by decide +kernel
private theorem block28 : checkBlock 7 3584 = true := by decide +kernel
private theorem block29 : checkBlock 7 3712 = true := by decide +kernel
private theorem block30 : checkBlock 7 3840 = true := by decide +kernel
private theorem block31 : checkBlock 7 3968 = true := by decide +kernel

private theorem joinBlocks {d k : ℕ} (left : checkBlock d k = true)
    (right : checkBlock d (k + 2^d) = true) : checkBlock (d+1) k = true :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

private theorem certificate : checkBlock 12 0 = true :=
  joinBlocks
    (joinBlocks
      (joinBlocks
        (joinBlocks
          (joinBlocks block0 block1)
          (joinBlocks block2 block3))
        (joinBlocks
          (joinBlocks block4 block5)
          (joinBlocks block6 block7)))
      (joinBlocks
        (joinBlocks
          (joinBlocks block8 block9)
          (joinBlocks block10 block11))
        (joinBlocks
          (joinBlocks block12 block13)
          (joinBlocks block14 block15))))
    (joinBlocks
      (joinBlocks
        (joinBlocks
          (joinBlocks block16 block17)
          (joinBlocks block18 block19))
        (joinBlocks
          (joinBlocks block20 block21)
          (joinBlocks block22 block23)))
      (joinBlocks
        (joinBlocks
          (joinBlocks block24 block25)
          (joinBlocks block26 block27))
        (joinBlocks
          (joinBlocks block28 block29)
          (joinBlocks block30 block31))))

theorem bounded {n : ℕ} (ho : Odd n) (lo : 7 ≤ n) (hi : n ≤ 8197) : Catalog n := by
  apply (catalog_iff n ho).mpr
  obtain ⟨k, hk⟩ := ho
  have he : n = 7 + 2*(k-3) := by omega
  rw [he]
  exact checkBlock_sound 12 0 _ certificate (by omega) (by norm_num; omega)

end OddPrimeSums
