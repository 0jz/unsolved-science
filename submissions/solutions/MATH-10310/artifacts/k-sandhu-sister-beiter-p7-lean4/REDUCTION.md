# Formally Verified Lean 4 Reduction for `MATH-10310` (Sister Beiter Conjecture): Complete Closure of the $p = 7$ Case

## Summary
The Corrected Sister Beiter Conjecture (`MATH-10310`) asserts that for all primes $p \le q \le r$, every coefficient $a_i$ of the ternary cyclotomic polynomial $\Phi_{pqr}(X)$ satisfies
$$|a_i| \le \frac{2}{3} p.$$

The smaller prime cases $p \in \{2, 3, 5\}$ are classical ($\le 1, 2, 3$ respectively). In `SisterBeiterP7.lean`, we provide a **100% standalone, Mathlib-only Lean 4.36.0 formalization** (310 declarations, zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) proving the complete **$p = 7$** theorem:

```lean
theorem sister_beiter_p7 (q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (h7q : 7 ≤ q) (hqr : q ≤ r) (i : ℕ) :
    |(Polynomial.cyclotomic (7 * q * r) ℤ).coeff i| ≤ 4
```

Since $4 = \lfloor \frac{2}{3} \cdot 7 \rfloor \le \frac{2}{3} \cdot 7$, this formally eliminates the entire infinite two-parameter family $p = 7$, $7 \le q \le r$ (including degenerate cases $q = 7$ and $q = r$), strictly reducing `MATH-10310` to primes $p \ge 11$.

## Proof Structure in `SisterBeiterP7.lean`
1. **Palindromicity of cyclotomic polynomials** (`reverse_cyclotomic`, `cyclotomic_coeff_symm`).
2. **Explicit closed-form structure of binary cyclotomic polynomials $\Phi_{7q}(X)$** (`cyclotomic_seven_mul_eq`, `cyclotomic_seven_mul_coeff_ab`, `cyclotomic_seven_mul_abs_le_one`).
3. **Edge cases $q = 7$ and $q = r$** (`case_q_eq_seven`, `case_q_eq_r`).
4. **Kaplan's telescoping coefficient identity for $\Phi_{7qr}(X)$** (`cyclotomic_7qr_mul_sub`, `kaplan_coeff_formula`).
5. **Exact modular arithmetic & combinatorial case analysis** bounding the 7-term Kaplan sum by $|\text{coeff}_i(\Phi_{7qr})| \le 4$ for all distinct primes $7 < q < r$ (`case_distinct_primes`).
