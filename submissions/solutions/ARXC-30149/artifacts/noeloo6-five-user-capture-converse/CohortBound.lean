import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CohortBound

def uniformTriple (q : ℝ) : ℝ := q^3+(1-q)^3
def singleTriple (q : ℝ) : ℝ := 3*q*(1-q)^2

def repeatProb (p q : ℝ) : ℝ := (p^2+(1-p)^2)*uniformTriple q
def successProb (p q : ℝ) : ℝ := 2*p*(1-p)*(1-q)^3 + (1-p)^2*singleTriple q
def drift (p q z : ℝ) : ℝ := 2-z+(z-1)*repeatProb p q-successProb p q
def edge (q z : ℝ) : ℝ := -2*(z-1)*uniformTriple q-2*(1-q)^3+2*singleTriple q

theorem central_identity (p q z : ℝ) :
    drift p q z - drift 0 q z = p*((1-p)*edge q z + p*singleTriple q) := by
  unfold drift repeatProb successProb edge
  ring

theorem central_bound {p q z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (hbase : 0 ≤ drift 0 q z) (hedge : 0 ≤ edge q z) : 0 ≤ drift p q z := by
  have htriple : 0 ≤ singleTriple q := by unfold singleTriple; positivity
  have hdiff := mul_nonneg hp (add_nonneg (mul_nonneg (sub_nonneg.mpr hp') hedge)
    (mul_nonneg hp htriple))
  linarith [central_identity p q z]

theorem rational_upper_suffices {p q z Z : ℝ} (hz : z ≤ Z)
    (hQ : repeatProb p q ≤ 1) (h : 0 ≤ drift p q Z) : 0 ≤ drift p q z := by
  have hdiff : drift p q z - drift p q Z = (Z-z)*(1-repeatProb p q) := by
    unfold drift
    ring
  linarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hQ)]

/-- For this partition the drift is exactly one slot plus expected next
potential, less the current potential. -/
theorem bellman_bound {p q z : ℝ} (h : 0 ≤ drift p q z) :
    z ≤ 1 + repeatProb p q*z + (1-repeatProb p q-successProb p q) := by
  unfold drift at h
  linarith

end CohortBound
