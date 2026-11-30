import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp weighted radial wall bound for PHYS-0005

This file kernel-checks the exact algebraic core of the weighted Dirichlet
argument.  For a radial Alcubierre wall on `R <= r <= S`, put

  `I = integral r^2 * f'(r)^2 dr` and `C = R*S/(S-R)`.

After expanding the manifestly nonnegative square

  `integral r^2 * (f'(r) + C/r^2)^2 dr`,

using `f(S)-f(R)=-1` and `integral_R^S r^-2 dr=(S-R)/(R*S)`, one obtains
exactly `I-C`.  Thus `I >= C`.  The second theorem transports the result to
the signed Eulerian energy `E=-(v^2/12)I`; the third records strictness once
the equality case is excluded (as it is for a globally C1 compact wall).
-/

namespace PHYS0005SharpWall

/-- The reciprocal-weight cancellation that fixes the sharp constant. -/
theorem reciprocal_weight_cancellation
    (R S : ℝ) (hR : 0 < R) (hRS : R < S) :
    (R * S / (S - R)) ^ 2 * ((S - R) / (R * S)) = R * S / (S - R) := by
  have hS : 0 < S := lt_trans hR hRS
  have hDelta : S - R ≠ 0 := ne_of_gt (sub_pos.mpr hRS)
  have hProd : R * S ≠ 0 := mul_ne_zero (ne_of_gt hR) (ne_of_gt hS)
  field_simp [hDelta, hProd]

/-- Nonnegativity of the completed square implies the sharp radial bound. -/
theorem radial_dirichlet_lower_bound
    (R S I : ℝ) (hR : 0 < R) (hRS : R < S)
    (hSquare :
      0 ≤ I - 2 * (R * S / (S - R)) +
        (R * S / (S - R)) ^ 2 * ((S - R) / (R * S))) :
    R * S / (S - R) ≤ I := by
  rw [reciprocal_weight_cancellation R S hR hRS] at hSquare
  linarith

/-- Multiplying the Dirichlet bound by the negative energy coefficient. -/
theorem radial_total_energy_upper_bound
    (R S I v E : ℝ) (hR : 0 < R) (hRS : R < S)
    (hI : R * S / (S - R) ≤ I)
    (hE : E = -(v ^ 2 / 12) * I) :
    E ≤ -(v ^ 2 / 12) * (R * S / (S - R)) := by
  have hv : 0 ≤ v ^ 2 := sq_nonneg v
  nlinarith

/-- A nonzero speed and exclusion of the nonsmooth equality profile make the
energy inequality strict for a globally smooth compact wall. -/
theorem radial_total_energy_strict_bound
    (R S I v E : ℝ) (hR : 0 < R) (hRS : R < S) (hv : v ≠ 0)
    (hI : R * S / (S - R) < I)
    (hE : E = -(v ^ 2 / 12) * I) :
    E < -(v ^ 2 / 12) * (R * S / (S - R)) := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  nlinarith

end PHYS0005SharpWall
