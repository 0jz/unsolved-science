-- must be REJECTED: native_decide trusts the compiler (Lean.ofReduceBool axiom)
theorem bad_native : 10 * 10 = 100 := by native_decide
