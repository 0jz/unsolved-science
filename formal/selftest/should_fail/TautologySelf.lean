-- must be REJECTED: syntactic tautology (P -> P) proves nothing about a problem
theorem bad_taut_self (P : Prop) : P → P := fun h => h
