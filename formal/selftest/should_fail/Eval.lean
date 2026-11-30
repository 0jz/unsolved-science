-- must be REJECTED: elaboration-time execution via #eval
#eval (1 + 1 : Nat)
theorem ok : 1 + 1 = 2 := rfl
