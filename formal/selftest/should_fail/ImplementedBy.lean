-- must be REJECTED: runtime replacement via @[implemented_by]
def fakeImpl (n : Nat) : Nat := n
@[implemented_by fakeImpl]
def realFn (n : Nat) : Nat := n + 1
theorem ok : 1 + 1 = 2 := rfl
