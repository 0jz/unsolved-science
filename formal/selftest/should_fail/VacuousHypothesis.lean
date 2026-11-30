-- must be REJECTED: a `False` hypothesis makes any statement provable (here, a fake "Goldbach")
theorem bad_vacuous (h : False) : ∀ n : Nat, n > 2 → n % 2 = 0 → ∃ p q : Nat, p + q = n := by
  exact h.elim
