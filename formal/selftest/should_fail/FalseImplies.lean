-- must be REJECTED: vacuous implication (False -> ...) proves anything trivially
theorem bad_false_implies : False → 1 = 2 := False.elim
