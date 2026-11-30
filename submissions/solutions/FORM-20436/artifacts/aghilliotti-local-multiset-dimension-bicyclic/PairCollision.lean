import Mathlib.Data.Int.Basic

namespace LocalMultiset

/-- Equality of unordered pairs, retaining multiplicity. -/
def pairEq (a b c d : ℤ) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Along an edge, normalized distance increments belong to {-1,0,1}.
The distance offsets add the heights of the two landmark paths. -/
theorem pair_collision (a b c d s t : ℤ)
    (ha : -1 ≤ c - a ∧ c - a ≤ 1)
    (hb : -1 ≤ d - b ∧ d - b ≤ 1) :
    pairEq (a + s) (b + t) (c + s) (d + t) ↔
      (a = c ∧ b = d) ∨
      (((c - a = 1 ∧ d - b = -1) ∨ (c - a = -1 ∧ d - b = 1)) ∧
        2 * (s - t) = -((a - b) + (c - d))) := by
  unfold pairEq
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨by omega, by omega⟩
    · by_cases he : a = c
      · exact Or.inl ⟨he, by omega⟩
      · refine Or.inr ⟨?_, by omega⟩
        omega
  · rintro (h | h)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- All differences of two independently selectable depths form an interval. -/
theorem depth_difference (h₁ h₂ k : ℤ) (h₁n : 0 ≤ h₁) (h₂n : 0 ≤ h₂) :
    (∃ s t : ℤ, 0 ≤ s ∧ s ≤ h₁ ∧ 0 ≤ t ∧ t ≤ h₂ ∧ k = s - t)
      ↔ -h₂ ≤ k ∧ k ≤ h₁ := by
  constructor
  · rintro ⟨s, t, hs₀, hs₁, ht₀, ht₁, hk⟩
    omega
  · intro h
    by_cases hkn : 0 ≤ k
    · exact ⟨k, 0, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, -k, by omega, by omega, by omega, by omega, by omega⟩

end LocalMultiset
