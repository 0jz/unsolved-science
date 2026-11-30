import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AlhaidariMeasure

/-- The Jacobi differential eigenvalue plus the constant energy shift. -/
theorem diagonal_shift (n c alpha : ℝ) :
    n * (n + 2*c) + (c^2 + alpha) = (n+c)^2 + alpha := by ring

/-- The difference between consecutive diagonal pencil coefficients is positive
throughout the admissible Jacobi-index range. -/
theorem diagonal_increases (n c alpha : ℝ) (hn : 0 ≤ n) (hc : -1 < 2*c) :
    (n+c)^2 + alpha < (n+1+c)^2 + alpha := by nlinarith

/-- The adjacent norm relation, obtained from symmetry of multiplication by z,
fixes every squared norm of the Jacobi-normalized polynomials. -/
theorem norm_invariant (D h : ℕ → ℝ) (hzero : h 0 = 1)
    (step : ∀ n, D (n+1) * h (n+1) = D n * h n) :
    ∀ n, D n * h n = D 0 := by
  intro n
  induction n with
  | zero => simp [hzero]
  | succ n ih => exact (step n).trans ih

/-- In particular an eventually positive diagonal cannot start at or below
zero if a nondegenerate positive orthogonality measure exists. -/
theorem positive_parameter_necessary (D h : ℕ → ℝ)
    (hzero : h 0 = 1) (hpos : ∀ n, 0 < h n)
    (step : ∀ n, D (n+1) * h (n+1) = D n * h n)
    (eventual : ∃ n, 0 < D n) : 0 < D 0 := by
  obtain ⟨n, hn⟩ := eventual
  rw [← norm_invariant D h hzero step n]
  exact mul_pos hn (hpos n)

/-- The coefficient of degree k in the endpoint series ODE, with a constant
potential A and linear potential B*t, is exactly its three-term recurrence. -/
theorem endpoint_coefficient (k exponent s d A B next here prev : ℝ) :
    (k+1)*k*next-k*(k-1)*here
      +(exponent+1)*(k+1)*next-(s+2)*k*here
      +(A-d)*here+B*prev =
    (k+1)*(k+exponent+1)*next-(k*(k+s+1)+d-A)*here+B*prev := by ring

/-- The two nonzero midpoint Cauchy-data vectors glue to a single solution
exactly when their Wronskian vanishes. -/
theorem wronskian_gluing (a b c d : ℝ) (right : c ≠ 0 ∨ d ≠ 0) :
    a*d-b*c = 0 ↔ ∃ k : ℝ, a = k*c ∧ b = k*d := by
  constructor
  · intro h
    rcases right with hc | hd
    · refine ⟨a/c, ?_, ?_⟩
      · exact (div_mul_cancel₀ a hc).symm
      · apply (mul_right_cancel₀ hc)
        calc
          b*c = a*d := by linarith
          _ = (a/c*c)*d := by rw [div_mul_cancel₀ a hc]
          _ = (a/c*d)*c := by ring
    · refine ⟨b/d, ?_, (div_mul_cancel₀ b hd).symm⟩
      apply (mul_right_cancel₀ hd)
      calc
        a*d = b*c := by linarith
        _ = (b/d*d)*c := by rw [div_mul_cancel₀ b hd]
        _ = (b/d*c)*d := by ring
  · rintro ⟨k, rfl, rfl⟩
    ring

end AlhaidariMeasure
