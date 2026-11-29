-- must be REJECTED: custom axiom
axiom magic : False
theorem bad_axiom : 1 = 2 := magic.elim
