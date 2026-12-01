import Mathlib

namespace SquareSequences

def diff (u : ℤ → ℤ) (n : ℤ) : ℤ :=
  u (n + 2) - 2 * u (n + 1) + u n

theorem affine_diff (a b n : ℤ) :
    diff (fun i => (a * i + b)^2) n = 2 * a^2 := by
  unfold diff
  ring

theorem consecutive_diff (x n : ℤ) :
    diff (fun i => (x + i)^2) n = 2 := by
  simpa [add_comm] using affine_diff 1 x n

theorem signed_squares (s : ℤ → Bool) (x n : ℤ) :
    (if s n then -(x + n) else x + n)^2 = (x + n)^2 := by
  split <;> ring

theorem trivial_iff_signs {r : ℤ → ℤ} (m : ℕ) :
    (∃ x : ℤ, ∀ i : ℤ, 1 ≤ i → i ≤ m → r i ^ 2 = (x + i)^2) ↔
    ∃ x : ℤ, ∀ i : ℤ, 1 ≤ i → i ≤ m → r i = x + i ∨ r i = -(x + i) := by
  simp only [sq_eq_sq_iff_eq_or_eq_neg]

def family (t : ℤ) : Fin 4 → ℤ :=
  ![2*t^3 + 12*t^2 + 19*t + 6, 2*t^3 + 14*t^2 + 31*t + 23,
    2*t^3 + 16*t^2 + 41*t + 32, 2*t^3 + 18*t^2 + 49*t + 39]

def valid (r : Fin 4 → ℤ) : Prop :=
  r 2 ^ 2 - 2 * r 1 ^ 2 + r 0 ^ 2 = 2 ∧
  r 3 ^ 2 - 2 * r 2 ^ 2 + r 1 ^ 2 = 2

def trivial (r : Fin 4 → ℤ) : Prop :=
  ∃ x : ℤ, ∀ i, r i ^ 2 = (x + (i.val : ℤ) + 1)^2

theorem family_valid (t : ℤ) : valid (family t) := by
  constructor <;> dsimp [family] <;> ring

private theorem gap (a b : ℤ) (hd : 1 < b-a) (hs : 1 < b+a ∨ b+a < -1) :
    ¬ ∃ x : ℤ, a^2 = (x+1)^2 ∧ b^2 = (x+2)^2 := by
  rintro ⟨x, h, k⟩
  rw [sq_eq_sq_iff_eq_or_eq_neg] at h k
  omega

theorem family_trivial_iff (t : ℤ) : trivial (family t) ↔ -4 ≤ t ∧ t ≤ -1 := by
  constructor
  · rintro ⟨x, hx⟩
    have h := hx 0
    have k := hx 1
    dsimp [family] at h k
    have cert : ∃ y : ℤ, family t 0 ^ 2 = (y+1)^2 ∧ family t 1 ^ 2 = (y+2)^2 := by
      exact ⟨x, by simpa [family] using h, by simpa [family, ← add_assoc, show x+1+1 = x+2 by ring] using k⟩
    by_contra! bad
    apply (gap _ _ ?_ ?_) cert
    · dsimp [family]
      by_cases hn : 0 ≤ t
      · nlinarith [sq_nonneg t]
      · have : t ≤ -5 := by omega
        nlinarith [mul_nonneg (show 0 ≤ -5-t by omega) (show 0 ≤ -5-t by omega)]
    · dsimp [family]
      by_cases hn : 0 ≤ t
      · left
        nlinarith [sq_nonneg t, pow_nonneg hn 3]
      · right
        have ht : t ≤ -5 := by omega
        obtain ⟨d, hd⟩ := Int.le.dest ht
        have eq : t = -5 - (d : ℤ) := by omega
        rw [eq]
        nlinarith [sq_nonneg (d : ℤ), pow_nonneg (Int.natCast_nonneg d) 3]
  · rintro ⟨lo, hi⟩
    interval_cases t
    all_goals first
      | exact ⟨-7, by decide⟩
      | exact ⟨-4, by decide⟩
      | exact ⟨-1, by decide⟩
      | exact ⟨2, by decide⟩

theorem example_four : valid (![6,23,32,39] : Fin 4 → ℤ) ∧
    ¬ trivial (![6,23,32,39] : Fin 4 → ℤ) := by
  change valid (family 0) ∧ ¬ trivial (family 0)
  exact ⟨family_valid 0, by rw [family_trivial_iff]; decide⟩

theorem infinitely_many :
    Set.Infinite {u : Fin 4 → ℤ | ∃ r, valid r ∧ ¬ trivial r ∧ u = fun i => r i ^ 2} := by
  let f (n : ℕ) := fun i => family (n : ℤ) i ^ 2
  have mono : StrictMono (fun n : ℕ => f n 0) := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp [f, family]
    ring_nf
    linarith [pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3,
      pow_nonneg (Int.natCast_nonneg n) 4, pow_nonneg (Int.natCast_nonneg n) 5, Int.natCast_nonneg n]
  have inj : Function.Injective f := fun _ _ h => mono.injective (congrFun h 0)
  apply (Set.infinite_range_of_injective inj).mono
  rintro u ⟨n, rfl⟩
  exact ⟨_, family_valid n, by rw [family_trivial_iff]; omega, rfl⟩

end SquareSequences
