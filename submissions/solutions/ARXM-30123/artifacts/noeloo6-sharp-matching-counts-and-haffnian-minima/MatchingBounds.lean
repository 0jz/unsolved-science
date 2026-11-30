import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MatchingBounds

/-- Coefficient at size k in a union of isolated edges and pairs of triangles. -/
def modelCoeff (n h k : Nat) : Nat :=
  ((List.range (k+1)).map fun j =>
    Nat.choose (2*h) j * 3^j * Nat.choose (n-3*h) (k-j)).sum

/-- All short endpoint checks used before the capacity bound applies. -/
theorem small_endpoints :
  (List.range 9).all (fun n => (List.range (n/3+1)).all fun h =>
    let k := n-n/3
    let b := Nat.choose n k
    if h == 0 then modelCoeff n h k == b else b < modelCoeff n h k) = true := by decide

/-- After clearing denominators the worst remainder r=2 works for every d≥3. -/
theorem triangle_endpoint_bound (t : Nat) : 9*27^(t+3) < 4*36^(t+3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t.succ+3 = (t+3)+1 by omega, pow_succ (27:Nat) (t+3),
      pow_succ (36:Nat) (t+3)]
    calc
      9 * (27^(t+3)*27) = (9*27^(t+3))*27 := by ring
      _ < (4*36^(t+3))*27 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ (4*36^(t+3))*36 := Nat.mul_le_mul_left _ (by decide)
      _ = 4 * (36^(t+3)*36) := by ring

/-- Exponent arithmetic in the direct, independent binary-choice proof. -/
theorem exponential_from_factor (n k m q count : Nat)
    (covered : 2*m+q = 2*n) (density : 3*k ≤ 2*n)
    (cycles : ∀ t, t ≤ min q k → 2^t ≤ count)
    (pairs : ∀ t, t ≤ k → k+t ≤ m → 2^t ≤ count) :
    2^(k/4) ≤ count := by
  by_cases h : k/4 ≤ q
  · apply cycles
    exact le_min h (by omega)
  · apply pairs <;> omega

/-- The two-edge identity before summing over all outside vertices. -/
theorem residual_square (a ri rj p t : ℝ) :
    a^2 - (ri+rj-2*a^2+2*p) + (t-ri-rj+a^2) =
      4*a^2-2*(ri+rj)-2*p+t := by ring

/-- Upper spectral skewness from the positive/negative second and third moments. -/
theorem spectral_moment (d K P N U V : ℝ) (hd : 1 ≤ d) (hk : 0 ≤ K)
    (hp : P ≤ (d-1)*N) (hu : U ≤ K*P) (hv : K*N ≤ (d-1)*V) :
    (d-1)*(U-V) ≤ (d-2)*K*(P+N) := by
  nlinarith [mul_nonneg hk (sub_nonneg.mpr hp),
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)]

/-- Coercivity at the smallest uniform-minimizing even order. -/
theorem cubic_eight (E edgeC traceC gap : ℝ)
    (he : -(1/7:ℝ)*E ≤ edgeC) (ht : traceC ≤ 2*(1+1/7)*(5/6)*E)
    (hg : 6*gap = 18/7*E + 4*edgeC - traceC) : E/63 ≤ gap := by linarith

/-- This lower bound on the pair-extension coefficient suffices for orders at least ten. -/
theorem extension_coefficient (n : ℝ) (hn : 10 ≤ n) :
    10*(n-1) ≤ 3*(n-4)*(n-5) := by nlinarith [sq_nonneg (n-10)]

/-- Turn the first-moment estimate on the matching-covered vertices into positivity. -/
theorem hessian_positive (n s mass cover hess : ℝ)
    (hs : 0 ≤ s) (hm : 0 < mass) (hc : 0 ≤ cover)
    (hn : 8*s^2+8*s-4 < n)
    (hcover : (n/2-2*s+2)*cover ≤ 2*s*mass)
    (hh : mass-(2*s+1)*cover ≤ hess) : 0 < hess := by
  by_contra! h
  have hd : 0 < n/2-2*s+2 := by nlinarith [sq_nonneg s]
  have bad : mass ≤ (2*s+1)*cover := by linarith
  have h1 := mul_le_mul_of_nonneg_left bad (le_of_lt hd)
  have h2 := mul_le_mul_of_nonneg_left hcover (show 0 ≤ 2*s+1 by linarith)
  have h3 := mul_pos hm (sub_pos.mpr hn)
  nlinarith

/-- The previously submitted six-vertex split has a smaller cubic haffnian. -/
theorem six_vertex_split :
    9*(1/9:ℝ)*(1/3)^2 + 6*(1/9:ℝ)^3 = 29/243 ∧
    15*(1/5:ℝ)^3 - 29/243 = 4/6075 := by norm_num

end MatchingBounds
