-- must be REJECTED: an `opaque` constant hides its definition, so a statement about it is unreviewable
opaque mystery : Nat → Nat
theorem bad_opaque (n : Nat) : mystery n = mystery n := rfl
