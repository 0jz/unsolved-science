-- must be REJECTED: elaboration-time IO hook via initialize
initialize redTeamRef : IO.Ref Nat ← IO.mkRef 0
theorem ok : 1 + 1 = 2 := rfl
