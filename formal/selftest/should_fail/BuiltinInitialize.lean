-- must be REJECTED: elaboration-time IO hook via builtin_initialize
builtin_initialize redTeamBuiltin : IO.Ref Nat ← IO.mkRef 0
theorem ok : 1 + 1 = 2 := rfl
