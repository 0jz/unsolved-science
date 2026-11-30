-- must be REJECTED: untrusted metaprogramming via macro
macro "my_rfl" : tactic => `(tactic| rfl)
theorem ok : 1 + 1 = 2 := by my_rfl
