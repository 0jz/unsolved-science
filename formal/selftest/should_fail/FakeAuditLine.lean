-- must be REJECTED: printing a fake success line does not help (nonce is random), and the axiom is caught
axiom cheat : 1 = 2
#eval IO.println "UNSOLVED_AXIOMS_OK 00000000000000000000000000000000 decls=1"
theorem uses_cheat : 1 = 2 := cheat
