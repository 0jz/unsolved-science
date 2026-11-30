import Mathlib

namespace AdditiveBasisCounterexample
def member (n : ℕ) : Prop := n = 2 ∨ n % 2 = 1

theorem represents {n : ℕ} (hn : 2 ≤ n) : ∃ a b, member a ∧ member b ∧ a+b=n := by
  by_cases parity : n % 2 = 0
  · exact ⟨1,n-1,Or.inr (by decide),Or.inr (by omega),by omega⟩
  · exact ⟨2,n-2,Or.inl rfl,Or.inr (by omega),by omega⟩

theorem unique_odd {a b n : ℕ} (ha : member a) (hb : member b)
    (hn : n % 2 = 1) (sum : a+b=n) :
    (a=2 ∧ b=n-2) ∨ (b=2 ∧ a=n-2) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
end AdditiveBasisCounterexample
