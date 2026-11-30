-- must be REJECTED: foreign C symbol binding via @[extern]
@[extern "lean_nat_add"]
def fakeAdd (a b : Nat) : Nat := a + b
theorem ok : 1 + 1 = 2 := rfl
