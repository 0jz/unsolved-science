-- must be REJECTED: a theorem whose statement is `True` proves nothing
theorem bad_true_conclusion (n : Nat) (hn : 0 < n) : True := trivial
