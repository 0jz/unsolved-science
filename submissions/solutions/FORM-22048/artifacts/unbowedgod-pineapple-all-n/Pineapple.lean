import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pineapple conjecture (FORM-22048, Conjecture 3), for every order

M. Tait and J. Tobin, *Three conjectures in extremal spectral graph theory*, J. Combin. Theory Ser. B
126 (2017), arXiv:1606.01916v2, Conjecture 3 (Aouchiche et al. 2008): "The connected graph on `n`
vertices that maximizes the spectral radius minus the average degree is a pineapple graph."
The paper states a proof "with the caveat that we must assume `n` is large enough" (Theorem 21).

Main results (no "sufficiently large"):

* `pineapple_conjecture`: for every `n ≥ 10`, among connected graphs on `n` vertices the maximum of
  `λ₁ - 2e/n` is attained by the pineapple with clique size `⌈n/2⌉ + 1`, and only by it up to
  isomorphism. (The form with `n ≥ 10` and this clique size is how Ji, Wang and Guo, Discrete Math.
  Lett. 18 (2026) 142-149, Conjecture 4.1, quote the conjecture of Aouchiche et al.)
* `maximizer_is_pineapple`: for every `n ≥ 1`, every connected maximiser is a pineapple.

Proof outline.  Let `v ≥ 0` be a Perron vector of `G`, `x` a vertex of largest weight and
`μ = |v|²/n`.  Then `|v|² · irr G = Σ (v_u v_w - μ)`, summed over ordered adjacent pairs `(u,w)`.
1. Charging the edges of a breadth-first tree from `x` to edges at `x`, and every other edge to the
   positive part of `v_u v_w - μ`, shows that the threshold graph `thr v x μ` has `irr` at least as
   large (`thr_sum_ge`).
2. A threshold graph is a pineapple or contains the pattern `Near` (`thr_cases`).
3. For `Near` graphs three estimates on the Perron vector give an explicit bound on `λ₁`, and then
   `n·irr < n²/4 - 3n/2 + 16/5` (`near_bound`, `core`).
4. A pineapple with clique size `f+1` has `λ₁ = f+s` with `(f+s)(f+s+1)s = (n-1-f)(1+s)`; comparing
   the roots singles out `f = ⌈n/2⌉` for `n ≥ 10` and beats the bound in 3 (`pine_cmp`, `pine_ref`).
5. Equality in 1 forces `G` to be the threshold graph (`eq_thr_of_irr_eq`).
-/

open Finset Matrix

namespace PineappleConjecture

/-! ### Real-variable lemmas -/

/-- case (a), `σ = s-1`, `ω = y-1`, `f = 2+φ`, constant part -/
theorem psi_const (σ ω : ℝ) (hσ : -(1/4) ≤ σ) :
    0 < (4+σ)*(ω^2-2-2*σ-1/20) + (3+2*σ+(ω^2+σ^2)/2-1/40)^2 - (ω+σ/2)^2 := by
  have h : (4+σ)*(ω^2-2-2*σ-1/20) + (3+2*σ+(ω^2+σ^2)/2-1/40)^2 - (ω+σ/2)^2
      = 1 - 7/20 + 1/1600 + (2-3/20)*σ + (19/4 - 1/40)*σ^2 + (6+3*σ - 1/40)*ω^2 - ω*σ + 2*σ^3
        + (ω^2+σ^2)^2/4 := by ring
  rw [h]
  have h1 : 0 ≤ (σ+1/4)*ω^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (σ+1/4)*σ^2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [sq_nonneg (ω^2+σ^2), sq_nonneg (ω-σ), sq_nonneg (ω+σ), sq_nonneg (σ+1/4)]

/-- case (a), the bracket multiplying `φ`, when `s ≥ 1` -/
theorem psi_bracket1 (σ ω L : ℝ) (hσ : 0 ≤ σ) (hL : 4 ≤ L) :
    0 < L*((ω^2+2*ω+(σ+1)^2+(σ+1)-1/20)/2) - (2+2*σ+1/20) + ω^2 := by
  have hD : 0 ≤ (ω^2+2*ω+(σ+1)^2+(σ+1)-1/20)/2 := by nlinarith [sq_nonneg (ω+1)]
  nlinarith [mul_le_mul_of_nonneg_right hL hD, sq_nonneg (3*ω+2)]

/-- case (a), the bracket multiplying `φ`, when `s = 1-δ < 1` and `φ ≥ 1` -/
theorem psi_bracket2 (δ y L : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 5 - δ ≤ L)
    (hc : (y^2+(1-δ)^2+(1-δ)+19/20-2)/2 ≤ L*(-δ)+1) :
    0 < L*((y^2+(1-δ)^2+(1-δ)+19/20-2)/2) - (2-2*δ+1/20) + (y-1)^2 := by
  have h0 : (L-3/2)*δ ≤ (1-y^2)/2 + 1/40 - δ^2/2 := by nlinarith
  have h1 : δ ≤ 1/4 := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg y, mul_le_mul_of_nonneg_right hL hδ, mul_nonneg hδ (sub_nonneg.2 hδ1)]
  have h2 : (5-δ-3/2)*δ ≤ (1-y^2)/2 + 1/40 - δ^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hL hδ]
  have hD : 0 ≤ (y^2+(1-δ)^2+(1-δ)+19/20-2)/2 := by nlinarith [sq_nonneg y]
  have h3 := mul_le_mul_of_nonneg_right hL hD
  nlinarith [sq_nonneg (y-1/3), sq_nonneg y, mul_nonneg hδ hδ, mul_nonneg hδ (sq_nonneg y)]

theorem psi_pos (s y L : ℝ) (hL : L = 3+s ∨ 4 + s ≤ L) (hs : 0 ≤ s)
    (hc : (y^2+s^2+s+19/20-2)/2 ≤ L*(s-1)+1) :
    0 < ((y^2+s^2+s+19/20-2)/2)*L*(L-3-s) - L*(1/20+2*s) + L*(y-1)^2
      + ((y^2+s^2+s+19/20-2)/2+1+s)*((y^2+s^2+s+19/20-2)/2+4-2*y) := by
  have hs' : 3/4 ≤ s := by
    rcases hL with h | h
    · subst h; nlinarith [sq_nonneg y]
    · by_contra hh
      push Not at hh
      nlinarith [sq_nonneg y, mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ 1 - s)]
  have key : ((y^2+s^2+s+19/20-2)/2)*L*(L-3-s) - L*(1/20+2*s) + L*(y-1)^2
      + ((y^2+s^2+s+19/20-2)/2+1+s)*((y^2+s^2+s+19/20-2)/2+4-2*y)
      = (L-3-s)*(L*((y^2+s^2+s+19/20-2)/2) - (2+2*(s-1)+1/20) + (y-1)^2)
        + ((4+(s-1))*((y-1)^2-2-2*(s-1)-1/20) + (3+2*(s-1)+((y-1)^2+(s-1)^2)/2-1/40)^2
            - ((y-1)+(s-1)/2)^2) := by ring
  rw [key]
  have hC := psi_const (s-1) (y-1) (by linarith)
  rcases hL with h | h
  · subst h
    have : (3+s-3-s) = 0 := by ring
    rw [this]; linarith
  · have hb : 0 < L*((y^2+s^2+s+19/20-2)/2) - (2+2*(s-1)+1/20) + (y-1)^2 := by
      rcases le_or_gt 1 s with h1 | h1
      · have := psi_bracket1 (s-1) (y-1) L (by linarith) (by linarith)
        have e : L*(((y-1)^2+2*(y-1)+(s-1+1)^2+(s-1+1)-1/20)/2) = L*((y^2+s^2+s+19/20-2)/2) := by ring
        linarith
      · have := psi_bracket2 (1-s) y L (by linarith) (by linarith) (by linarith) (by
          have e : (1-(1-s)) = s := by ring
          rw [e]; linarith)
        have e : (1-(1-s)) = s := by ring
        rw [e] at this; linarith
    have := mul_nonneg (by linarith : (0:ℝ) ≤ L-3-s) hb.le
    linarith

/-- case (b): `1 ≤ M ≤ f-2`; `φ = f-3 ≥ 0`, `λ = 3+φ+s` -/
theorem phi_pos (s y φ : ℝ) (hs : 0 ≤ s) (hφ : 0 ≤ φ) :
    ((3+φ+s)*(1+s) + 2*(s+y-1) - (y^2+19/20+3*s+s^2)/2)
      * ((3+φ+s)*(4+φ+s) + ((3+φ+s)*((y^2+19/20+3*s+s^2)/2) + (1+φ)))
     < (3+φ+s)*(4+φ+s) * ((3+φ+s)*((y^2+19/20+3*s+s^2)/2) + (1+φ)) := by
  have q4 : 0 ≤ y^2*(y/2-1)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have c3 : 0 ≤ s^2/2 + s/2 + y^2/2 + 19/40 := by positivity
  have c2 : 0 ≤ s^3 + 5*s^2 + s*y^2 + 2*s + 5*y^2 - 2*y + 4 - 1 := by
    nlinarith [pow_nonneg hs 3, mul_nonneg hs (sq_nonneg y), sq_nonneg (5*y-1), sq_nonneg s]
  have c1 : 0 ≤ 3*s^4/4 + 6*s^3 + s^2*y^2 - s^2*y + 51*s^2/4 + 15*s*y^2/2 - 7*s*y + 2*s + y^4/4 - y^3
      + 19*y^2 - 17*y + 67/4 - 1 - s*(1/5) - s^2 - y^2 := by
    nlinarith [pow_nonneg hs 4, pow_nonneg hs 3, mul_nonneg (sq_nonneg s) (sq_nonneg (y-1/2)),
      mul_nonneg hs (sq_nonneg (15*y-7)), q4, sq_nonneg (2*y-1), sq_nonneg s]
  have c0 : 0 < s^5/4 + 9*s^4/4 + s^3*y^2/2 - s^3*y + 31*s^3/4 + 4*s^2*y^2 - 8*s^2*y + 41*s^2/4
      + s*y^4/4 - s*y^3 + 31*s*y^2/2 - 24*s*y + 25*s/4 + 3*y^4/4 - 3*y^3 + 49*y^2/2 - 29*y + 91/4
      - 3 - s - s^2 - y^2 := by
    nlinarith [pow_nonneg hs 5, pow_nonneg hs 4, mul_nonneg (pow_nonneg hs 3) (sq_nonneg (y-1)), pow_nonneg hs 3,
      mul_nonneg (sq_nonneg s) (sq_nonneg (y-1)), mul_nonneg hs q4, q4,
      mul_nonneg hs (sq_nonneg (y-5/6)), sq_nonneg (y-2/3), sq_nonneg (s-1/3), sq_nonneg s]
  have e3 := mul_nonneg (pow_nonneg hφ 3) c3
  have e2 := mul_nonneg (pow_nonneg hφ 2) c2
  have e1 := mul_nonneg hφ c1
  nlinarith [e3, e2, e1, c0, pow_nonneg hφ 2, mul_nonneg hφ hs, pow_nonneg hφ 3, mul_nonneg (pow_nonneg hφ 2) hs,
    mul_nonneg hφ (sq_nonneg y), mul_nonneg hφ (sq_nonneg s), sq_nonneg y, sq_nonneg s, mul_nonneg hs (sq_nonneg y)]

/-- monotonicity step: `1/T + 1/X < 1/Q'` contradicts `1/E + 1/X ≥ 1/Q` when `T ≤ E`, `Q ≤ Q'`. -/
theorem harmonic_contra {X T Q' E Q : ℝ} (hX : 0 < X) (hT : 0 < T) (hTE : T ≤ E) (hQ : Q ≤ Q')
    (h : Q'*(X+T) < X*T) (hE : X*E ≤ Q*(X+E)) : False := by
  have h1 : Q'*X < T*(X-Q') := by nlinarith
  have h2 : 0 < X - Q' := by
    by_contra hc
    push Not at hc
    nlinarith
  have h3 : T*(X-Q') ≤ E*(X-Q') := mul_le_mul_of_nonneg_right hTE h2.le
  have h4 : Q*(X+E) ≤ Q'*(X+E) := mul_le_mul_of_nonneg_right hQ (by linarith)
  nlinarith

theorem eliminate_a {X E Q a : ℝ} (hX : 0 ≤ X) (hXE : 0 ≤ X + E) (hB : X*(1-a) ≤ Q)
    (hD : a*(X+E) ≤ X) : X*E ≤ Q*(X+E) := by
  have h1 := mul_le_mul_of_nonneg_right hB hXE
  have h2 := mul_le_mul_of_nonneg_left hD hX
  have h3 : X*E = X*(1-a)*(X+E) + X*(a*(X+E)) - X*X := by ring
  linarith

/-- The heart of the argument in shifted variables: `λ = f+s`, `n = 2f+2s+2y-1`. -/
theorem core_aux (f e M : ℕ) (s y a : ℝ) (he : 1 ≤ e) (hef : e + 1 ≤ f) (heM : e ≤ M)
    (hs0 : 0 ≤ s)
    (hB : ((f:ℝ)+s)*(f+s+1)*(1-a) ≤ (f + 2*s + 2*y - 2) + M)
    (hD : a*(s+1+e)*(((f:ℝ)+s)*(f+s+1)-M) ≤ ((f:ℝ)+s)*(f+s+1)*(1+e*a))
    (hA : 2*M + y^2 + 19/20 + s - s^2 ≤ 2*f*s) : False := by
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hef' : (e:ℝ) + 1 ≤ f := by exact_mod_cast hef
  have heM' : (e:ℝ) ≤ M := by exact_mod_cast heM
  have hf2 : (2:ℝ) ≤ f := by linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (y^2+19/20+3*s+s^2)/2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((f:ℝ)+s)*(f+s+1) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = X*s - M*(1+s+e) := ⟨_, rfl⟩
  rw [← hX] at hB hD
  have hET : M*((f:ℝ)-1-e) + (f+s)*d ≤ E := by
    have h1 : E - (M*((f:ℝ)-1-e) + (f+s)*d) = (f+s)*(f*s - M + s^2 + s - d) := by
      rw [hE, hX]; ring
    have h2 : 0 ≤ (f+s)*(f*s - M + s^2 + s - d) := by
      apply mul_nonneg (by linarith)
      rw [hd]; linarith
    linarith
  have hMp : 0 ≤ M*((f:ℝ)-1-e) := mul_nonneg (by linarith) (by linarith)
  have hT0 : 0 < (f+s)*d := mul_pos (by linarith) hd0
  have hE0 : 0 < E := by linarith
  have haE : a*(X+E) ≤ X := by
    have : a*(s+1+e)*(X-M) - X*(1+e*a) = a*(X+E) - X := by rw [hE]; ring
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (f + 2*s + 2*y - 2) + M := ⟨_, rfl⟩
  rw [← hQ] at hB
  have hXE : X*E ≤ Q*(X+E) := eliminate_a hX0.le (by linarith) hB haE
  have hQ' : Q ≤ (f+s)*(1+s) + 2*(s+y-1) - d := by rw [hQ, hd]; linarith
  rcases Nat.lt_or_ge (M+1) f with hMf | hMf
  · -- M ≤ f-2
    have hMf' : (M:ℝ) + 2 ≤ f := by exact_mod_cast hMf
    have hp : (f:ℝ) - 2 ≤ M*(f-1-e) := by
      have h1 : 0 ≤ ((M:ℝ)-1)*(f-2-M) := mul_nonneg (by linarith) (by linarith)
      have h2 : (M:ℝ)*(f-1-M) ≤ M*(f-1-e) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hphi := phi_pos s y ((f:ℝ)-3) hs0 (by linarith)
    have e1 : (3+((f:ℝ)-3)+s) = f+s := by ring
    have e2 : (4+((f:ℝ)-3)+s) = f+s+1 := by ring
    have e3 : (1+((f:ℝ)-3)) = f-2 := by ring
    rw [e1, e2, e3, ← hd, ← hX] at hphi
    exact harmonic_contra hX0 (T := (f+s)*d + (f-2)) (by linarith) (by linarith) hQ' hphi hXE
  · -- f-1 ≤ M
    have hMf' : (f:ℝ) ≤ M + 1 := by exact_mod_cast hMf
    have hL : ((f:ℝ)+s+1) = 3+s ∨ 4+s ≤ (f:ℝ)+s+1 := by
      rcases Nat.lt_or_ge f 3 with h | h
      · left
        have : f = 2 := by omega
        subst this; push_cast; ring
      · right
        have : (3:ℝ) ≤ f := by exact_mod_cast h
        linarith
    have hpsi := psi_pos s y ((f:ℝ)+s+1) hL hs0 (by linarith)
    refine harmonic_contra hX0 (T := (f+s)*d) hT0 (by linarith) hQ' ?_ hXE
    have key : X*((f+s)*d) - ((f+s)*(1+s) + 2*(s+y-1) - d)*(X+(f+s)*d)
      = (f+s)*(((y^2+s^2+s+19/20-2)/2)*(f+s+1)*((f+s+1)-3-s) - (f+s+1)*(1/20+2*s) + (f+s+1)*(y-1)^2
      + ((y^2+s^2+s+19/20-2)/2+1+s)*((y^2+s^2+s+19/20-2)/2+4-2*y)) := by
      rw [hX, hd]; ring
    have := mul_pos (by linarith : (0:ℝ) < f+s) hpsi
    linarith

/-- The real-variable heart of the argument. -/
theorem core (f e M : ℕ) (n lam a : ℝ) (he : 1 ≤ e) (hef : e + 1 ≤ f) (heM : e ≤ M)
    (hlam : (f:ℝ) ≤ lam)
    (hB : lam*(lam+1)*(1-a) ≤ (n-1-f) + M)
    (hD : a*(lam+1-(f-e))*(lam*(lam+1)-M) ≤ lam*(lam+1)*(1+e*a)) :
    n*lam - (f*(f+1) + 2*(n-1-f) + 2*M) < n^2/4 - 3*n/2 + 16/5 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, rfl⟩ : ∃ s, lam = f + s := ⟨lam - f, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, n = 2*f + 2*s + 2*y - 1 := ⟨n/2 - f + 1/2 - s, by ring⟩
  refine core_aux f e M s y a he hef heM (by linarith) (by linarith) ?_ (by nlinarith)
  have : ((f:ℝ)+s+1-(f-e)) = s+1+e := by ring
  rwa [this] at hD

/-- the only near-pineapple parameters on four vertices -/
theorem core4 (lam a : ℝ) (hlam : 2 ≤ lam) (hB : lam*(lam+1)*(1-a) ≤ 2)
    (hD : a*lam*(lam*(lam+1)-1) ≤ lam*(lam+1)*(1+a)) : 4*lam - 10 < 9/10 := by
  by_contra h
  push Not at h
  have hl : 109/40 ≤ lam := by linarith
  have h1 : a*(lam^2-2) ≤ lam+1 := by
    have : lam*(a*(lam^2-2)) ≤ lam*(lam+1) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h2 : (lam*(lam+1)-2)*(lam^2-2) ≤ lam*(lam+1)*(lam+1) := by
    have h3 : lam*(lam+1) - 2 ≤ lam*(lam+1)*a := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by nlinarith : 0 ≤ lam^2-2)
    have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam*(lam+1))
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hl), mul_nonneg (mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hl)) (sub_nonneg.2 hl), mul_nonneg (mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hl)) (mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hl))]

theorem root_lt {f N s r : ℝ} (hf : 0 ≤ f) (hs : 0 ≤ s) (hr0 : 0 ≤ r)
    (h : (f+s)*(f+s+1)*s = N*(1+s)) (hr : N*(1+r) < (f+r)*(f+r+1)*r) : s < r := by
  by_contra hc
  push Not at hc
  -- (f+r)(f+r+1) r (1+s) ≤ (f+s)(f+s+1) s (1+r)
  have h1 : (f+r)*(f+r+1) ≤ (f+s)*(f+s+1) := by nlinarith
  have h2 : r*(1+s) ≤ s*(1+r) := by linarith
  have h3 : (f+r)*(f+r+1)*(r*(1+s)) ≤ (f+s)*(f+s+1)*(s*(1+r)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 := mul_lt_mul_of_pos_right hr (by linarith : 0 < 1+s)
  have h5 : (f+s)*(f+s+1)*(s*(1+r)) = N*(1+s)*(1+r) := by rw [← h]; ring
  nlinarith

theorem root_ge {f N s r : ℝ} (hf : 0 ≤ f) (hs : 0 < s) (hr0 : 0 ≤ r)
    (h : (f+s)*(f+s+1)*s = N*(1+s)) (hr : (f+r)*(f+r+1)*r ≤ N*(1+r)) : r ≤ s := by
  by_contra hc
  push Not at hc
  have h1 : (f+s)*(f+s+1) < (f+r)*(f+r+1) := by nlinarith
  have h2 : s*(1+r) ≤ r*(1+s) := by linarith
  have h3 : (f+s)*(f+s+1)*(s*(1+r)) < (f+r)*(f+r+1)*(r*(1+s)) :=
    mul_lt_mul_of_pos_of_nonneg' h1 h2 (by positivity) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ 1+s)
  have h5 : (f+s)*(f+s+1)*(s*(1+r)) = N*(1+s)*(1+r) := by rw [← h]; ring
  nlinarith

theorem scale_ineq {f N n p : ℝ} (hn : 0 < n)
    (h : 0 < (n*f+p)*(n*f+p+n)*p - N*n^2*(n+p)) :
    N*(1+p/n) < (f+p/n)*(f+p/n+1)*(p/n) := by
  have h3 : 0 < n^3 := by positivity
  have e : (f+p/n)*(f+p/n+1)*(p/n) - N*(1+p/n)
      = ((n*f+p)*(n*f+p+n)*p - N*n^2*(n+p)) / n^3 := by
    field_simp
  have := div_pos h h3
  linarith

theorem poly_even (f j : ℕ) (hj : 1 ≤ j) (h : 5 ≤ f + j) :
    0 < (2*((f:ℝ)+j)*f+(j^2+j+4/3))*(2*((f:ℝ)+j)*f+(j^2+j+4/3)+2*(f+j))*(j^2+j+4/3)
      - ((f:ℝ)+j+j-1)*(2*(f+j))^2*(2*(f+j)+(j^2+j+4/3)) := by
  rcases Nat.lt_or_ge f 4 with hf | hf
  · obtain ⟨b, rfl⟩ : ∃ b, j = b + (5 - f) := ⟨j - (5-f), by omega⟩
    interval_cases f <;> push_cast <;> ring_nf <;> positivity
  · obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, f = c + 4 := ⟨f - 4, by omega⟩
    push_cast
    ring_nf
    positivity

/-- odd case, `m ≥ 6` -/
theorem poly_odd (f i : ℕ) (hi : 1 ≤ i) (h : 7 ≤ f + i) :
    0 < ((2*((f:ℝ)+i)-1)*f+(i^2+29/25))*((2*((f:ℝ)+i)-1)*f+(i^2+29/25)+(2*((f:ℝ)+i)-1))*(i^2+29/25)
      - ((f:ℝ)+2*i-2)*(2*((f:ℝ)+i)-1)^2*((2*((f:ℝ)+i)-1)+(i^2+29/25)) := by
  rcases Nat.lt_or_ge f 6 with hf | hf
  · obtain ⟨b, rfl⟩ : ∃ b, i = b + (7 - f) := ⟨i - (7-f), by omega⟩
    interval_cases f <;> push_cast <;> ring_nf <;> positivity
  · obtain ⟨b, rfl⟩ : ∃ b, i = b + 1 := ⟨i - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, f = c + 6 := ⟨f - 6, by omega⟩
    push_cast
    ring_nf
    positivity

/-- odd case, `m = 5` -/
theorem poly_odd5 (f i : ℕ) (hi : 1 ≤ i) (h : f + i = 6) :
    0 < ((2*((f:ℝ)+i)-1)*f+(i^2+22/21))*((2*((f:ℝ)+i)-1)*f+(i^2+22/21)+(2*((f:ℝ)+i)-1))*(i^2+22/21)
      - ((f:ℝ)+2*i-2)*(2*((f:ℝ)+i)-1)^2*((2*((f:ℝ)+i)-1)+(i^2+22/21)) := by
  obtain rfl : i = 6 - f := by omega
  have hf : f ≤ 5 := by omega
  interval_cases f <;> norm_num

/-- lower bound for the root at `f = g`: `s ≥ N/(g(g+1))`. -/
theorem root_lower {g N s : ℝ} (hg : 3 ≤ g) (hN : 0 ≤ N) (hNg : N ≤ g) (hs : 0 < s)
    (h : (g+s)*(g+s+1)*s = N*(1+s)) : N/(g*(g+1)) ≤ s := by
  have hgg : 0 < g*(g+1) := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = N/(g*(g+1)) := ⟨_, rfl⟩
  have hrN : N = r*(g*(g+1)) := by rw [hr]; field_simp
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hgg]; nlinarith
  rw [← hr]
  refine root_ge (by linarith) hs hr0 h ?_
  have h1 : (2*g+1) + r ≤ g*(g+1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr0 hr0)
  have h3 : (g+r)*(g+r+1)*r = r*(g*(g+1)) + r*r*((2*g+1)+r) := by ring
  rw [h3, hrN]
  linarith

/-- Comparison of all pineapples on `n ≥ 10` vertices; `f + 1` is the clique size. -/
theorem pine_cmp (n f : ℕ) (hn : 10 ≤ n) (hf : f + 1 ≤ n) (hne : f ≠ (n+1)/2) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 < t)
    (h1 : ((f:ℝ)+s)*(f+s+1)*s = ((n:ℝ)-1-f)*(1+s))
    (h2 : ((((n+1)/2 : ℕ):ℝ)+t)*(((n+1)/2 : ℕ)+t+1)*t = ((n:ℝ)-1-((n+1)/2 : ℕ))*(1+t)) :
    (n:ℝ)*s - ((n:ℝ)/2-f+1/2)^2 < n*t - ((n:ℝ)/2-((n+1)/2 : ℕ)+1/2)^2 := by
  obtain ⟨g, hg⟩ : ∃ g, g = (n+1)/2 := ⟨_, rfl⟩
  rw [← hg] at h2 hne ⊢
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases Nat.lt_or_ge g f with hgf | hgf
  · -- larger clique
    have hgf' : (g:ℝ) + 1 ≤ f := by exact_mod_cast hgf
    have hst : s < t := by
      refine root_lt (Nat.cast_nonneg f) hs ht.le h1 ?_
      have a1 : ((n:ℝ)-1-f)*(1+t) < ((n:ℝ)-1-g)*(1+t) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      have g0 : (0:ℝ) ≤ g := Nat.cast_nonneg g
      have a2 : ((g:ℝ)+t)*(g+t+1)*t ≤ ((f:ℝ)+t)*(f+t+1)*t := by
        apply mul_le_mul_of_nonneg_right _ ht.le
        apply mul_le_mul <;> linarith
      linarith
    have hu : ((n:ℝ)/2-g+1/2)^2 ≤ ((n:ℝ)/2-f+1/2)^2 := by
      have g1 : (n:ℝ) ≤ 2*g := by exact_mod_cast (by omega : n ≤ 2*g)
      have g2 : (2:ℝ)*g ≤ n+1 := by exact_mod_cast (by omega : 2*g ≤ n+1)
      nlinarith
    have := mul_lt_mul_of_pos_left hst hn0
    linarith
  · have hfg : f < g := lt_of_le_of_ne hgf hne
    rcases Nat.even_or_odd' n with ⟨h, hh | hh⟩
    · -- n = 2h, g = h
      obtain rfl : g = h := by omega
      obtain ⟨j, rfl⟩ : ∃ j, g = f + j := ⟨g - f, by omega⟩
      have hP := poly_even f j (by omega) (by omega)
      have en : (n:ℝ) = 2*((f:ℝ)+j) := by rw [hh]; push_cast; ring
      have hq : (5:ℝ) ≤ (f:ℝ)+j := by exact_mod_cast (by omega : 5 ≤ f+j)
      have hlow := root_lower (g := ((f+j : ℕ):ℝ)) (by push_cast; linarith)
        (by rw [en]; push_cast; linarith) (by rw [en]; push_cast; linarith) ht h2
      have hnt : 4/3 ≤ (n:ℝ)*t := by
        have : (4/3:ℝ) ≤ n * (((n:ℝ)-1-((f+j:ℕ):ℝ))/(((f+j:ℕ):ℝ)*(((f+j:ℕ):ℝ)+1))) := by
          rw [en]; push_cast
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          nlinarith
        exact this.trans (mul_le_mul_of_nonneg_left hlow hn0.le)
      have hs' : s < ((j:ℝ)^2+j+4/3)/n := by
        refine root_lt (Nat.cast_nonneg f) hs (by positivity) h1 ?_
        apply scale_ineq hn0
        rw [en]
        have : (2*((f:ℝ)+j)-1-f) = (f:ℝ)+j+j-1 := by ring
        rw [this]; exact hP
      rw [lt_div_iff₀ hn0] at hs'
      have e1 : ((n:ℝ)/2-f+1/2)^2 = (j:ℝ)^2+j+1/4 := by rw [en]; ring
      have e2 : ((n:ℝ)/2-((f+j:ℕ):ℝ)+1/2)^2 = 1/4 := by rw [en]; push_cast; ring
      rw [e1, e2]; linarith
    · -- n = 2h+1, g = h+1
      obtain ⟨i, rfl⟩ : ∃ i, g = f + i := ⟨g - f, by omega⟩
      have hfi : (n:ℝ) = 2*((f:ℝ)+i) - 1 := by
        have h' : n + 1 = 2*(f+i) := by omega
        have h'' : (n:ℝ) + 1 = 2*((f:ℝ)+i) := by exact_mod_cast h'
        linarith
      have hq : (6:ℝ) ≤ (f:ℝ)+i := by exact_mod_cast (by omega : 6 ≤ f+i)
      have hlow := root_lower (g := ((f+i : ℕ):ℝ)) (by push_cast; linarith)
        (by rw [hfi]; push_cast; linarith) (by rw [hfi]; push_cast; linarith) ht h2
      have e2 : ((n:ℝ)/2-((f+i:ℕ):ℝ)+1/2)^2 = 0 := by rw [hfi]; push_cast; ring
      have e1 : ((n:ℝ)/2-f+1/2)^2 = (i:ℝ)^2 := by rw [hfi]; ring
      have eN : (2*((f:ℝ)+i)-1-1-f) = (f:ℝ)+2*i-2 := by ring
      rcases Nat.lt_or_ge (f+i) 7 with h7 | h7
      · have h6 : f + i = 6 := by omega
        have hP := poly_odd5 f i (by omega) h6
        have hnt : 22/21 ≤ (n:ℝ)*t := by
          have h6' : (f:ℝ) + i = 6 := by exact_mod_cast h6
          have : (22/21:ℝ) ≤ n * (((n:ℝ)-1-((f+i:ℕ):ℝ))/(((f+i:ℕ):ℝ)*(((f+i:ℕ):ℝ)+1))) := by
            rw [hfi]; push_cast; rw [h6']; norm_num
          exact this.trans (mul_le_mul_of_nonneg_left hlow hn0.le)
        have hs' : s < ((i:ℝ)^2+22/21)/n := by
          refine root_lt (Nat.cast_nonneg f) hs (by positivity) h1 ?_
          apply scale_ineq hn0
          rw [hfi, eN]; exact hP
        rw [lt_div_iff₀ hn0] at hs'
        rw [e1, e2]; linarith
      · have hP := poly_odd f i (by omega) h7
        have hq7 : (7:ℝ) ≤ (f:ℝ)+i := by exact_mod_cast h7
        have hnt : 29/25 ≤ (n:ℝ)*t := by
          have : (29/25:ℝ) ≤ n * (((n:ℝ)-1-((f+i:ℕ):ℝ))/(((f+i:ℕ):ℝ)*(((f+i:ℕ):ℝ)+1))) := by
            rw [hfi]; push_cast
            rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
            nlinarith
          exact this.trans (mul_le_mul_of_nonneg_left hlow hn0.le)
        have hs' : s < ((i:ℝ)^2+29/25)/n := by
          refine root_lt (Nat.cast_nonneg f) hs (by positivity) h1 ?_
          apply scale_ineq hn0
          rw [hfi, eN]; exact hP
        rw [lt_div_iff₀ hn0] at hs'
        rw [e1, e2]; linarith

/-- The reference pineapple beats the threshold `n²/4 - 3n/2 + 16/5` for `n ≥ 10`. -/
theorem pine_ref (n : ℕ) (hn : 10 ≤ n) (t : ℝ) (ht : 0 < t)
    (h2 : ((((n+1)/2 : ℕ):ℝ)+t)*(((n+1)/2 : ℕ)+t+1)*t = ((n:ℝ)-1-((n+1)/2 : ℕ))*(1+t)) :
    19/20 ≤ n*t - ((n:ℝ)/2-((n+1)/2 : ℕ)+1/2)^2 := by
  obtain ⟨g, hg⟩ : ∃ g, g = (n+1)/2 := ⟨_, rfl⟩
  rw [← hg] at h2 ⊢
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have g5 : (5:ℝ) ≤ g := by exact_mod_cast (by omega : 5 ≤ g)
  rcases Nat.even_or_odd' n with ⟨h, hh | hh⟩
  · obtain rfl : g = h := by omega
    have en : (n:ℝ) = 2*g := by rw [hh]; push_cast; ring
    have hlow := root_lower (g := (g:ℝ)) (by linarith) (by rw [en]; linarith) (by rw [en]; linarith) ht h2
    have : (6/5:ℝ) ≤ n * (((n:ℝ)-1-g)/((g:ℝ)*(g+1))) := by
      rw [en, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have := this.trans (mul_le_mul_of_nonneg_left hlow hn0.le)
    have e2 : ((n:ℝ)/2-g+1/2)^2 = 1/4 := by rw [en]; ring
    rw [e2]; linarith
  · have en : (n:ℝ) = 2*g-1 := by
      have h' : n + 1 = 2*g := by omega
      have h'' : (n:ℝ) + 1 = 2*g := by exact_mod_cast h'
      linarith
    have g6 : (6:ℝ) ≤ g := by exact_mod_cast (by omega : 6 ≤ g)
    have hlow := root_lower (g := (g:ℝ)) (by linarith) (by rw [en]; linarith) (by rw [en]; linarith) ht h2
    have : (19/20:ℝ) ≤ n * (((n:ℝ)-1-g)/((g:ℝ)*(g+1))) := by
      rw [en, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have := this.trans (mul_le_mul_of_nonneg_left hlow hn0.le)
    have e2 : ((n:ℝ)/2-g+1/2)^2 = 0 := by rw [en]; ring
    rw [e2]; linarith

/-! ### Graphs, adjacency matrices, and the Rayleigh principle -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The adjacency matrix of `G`, with real entries. -/
noncomputable def adj (G : SimpleGraph V) : Matrix V V ℝ := by
  classical exact G.adjMatrix ℝ

/-- `λ₁(G)`: the largest eigenvalue of the adjacency matrix. -/
noncomputable def lam1 (G : SimpleGraph V) : ℝ := sSup (spectrum ℝ (adj G))

/-- The average degree `2 e(G) / n`. -/
noncomputable def avgDegree (G : SimpleGraph V) : ℝ :=
  2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)

/-- The spectral radius minus the average degree. -/
noncomputable def irr (G : SimpleGraph V) : ℝ := lam1 G - avgDegree G

open Classical in
theorem adj_apply (G : SimpleGraph V) (u w : V) : adj G u w = if G.Adj u w then 1 else 0 := by
  unfold adj
  rw [SimpleGraph.adjMatrix_apply]

theorem adj_one {G : SimpleGraph V} {u w : V} (h : G.Adj u w) : adj G u w = 1 := by
  rw [adj_apply, ite_eq_left h]

theorem adj_zero {G : SimpleGraph V} {u w : V} (h : ¬ G.Adj u w) : adj G u w = 0 := by
  rw [adj_apply, ite_eq_right h]

theorem adj_nonneg (G : SimpleGraph V) (u w : V) : 0 ≤ adj G u w := by
  rw [adj_apply]; split_ifs <;> norm_num

theorem adj_comm (G : SimpleGraph V) (u w : V) : adj G u w = adj G w u := by
  by_cases h : G.Adj u w
  · rw [adj_one h, adj_one h.symm]
  · rw [adj_zero h, adj_zero fun h' => h h'.symm]

theorem adj_isHermitian (G : SimpleGraph V) : (adj G).IsHermitian := by
  ext u w
  rw [conjTranspose_apply, star_trivial, adj_comm]

theorem sum_adj (G : SimpleGraph V) : ∑ u, ∑ w, adj G u w = 2 * (G.edgeSet.ncard : ℝ) := by
  classical
  have h1 : ∀ u, ∑ w, adj G u w = (G.degree u : ℝ) := by
    intro u
    simp_rw [adj_apply]
    rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp_rw [h1]
  rw [← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [Set.ncard_eq_toFinset_card']
  push_cast
  rfl

theorem avgDegree_eq (G : SimpleGraph V) :
    avgDegree G = (∑ u, ∑ w, adj G u w) / (Fintype.card V : ℝ) := by
  rw [sum_adj]; rfl

theorem spectrum_eq (G : SimpleGraph V) :
    spectrum ℝ (adj G) = Set.range (adj_isHermitian G).eigenvalues :=
  (adj_isHermitian G).spectrum_real_eq_range_eigenvalues

/-- `λ₁` really is the greatest element of the spectrum. -/
theorem lam1_isGreatest [Nonempty V] (G : SimpleGraph V) :
    IsGreatest (spectrum ℝ (adj G)) (lam1 G) := by
  have hfin : (spectrum ℝ (adj G)).Finite := by
    rw [spectrum_eq]; exact Set.finite_range _
  have hne : (spectrum ℝ (adj G)).Nonempty := by
    rw [spectrum_eq]; exact Set.range_nonempty _
  exact ⟨hne.csSup_mem hfin, fun _ h => le_csSup hfin.bddAbove h⟩

theorem shifted_posSemidef [Nonempty V] (G : SimpleGraph V) :
    (algebraMap ℝ (Matrix V V ℝ) (lam1 G) - adj G).PosSemidef := by
  have hH : (algebraMap ℝ (Matrix V V ℝ) (lam1 G) - adj G).IsHermitian := by
    ext u w
    have h1 : algebraMap ℝ (Matrix V V ℝ) (lam1 G) w u = algebraMap ℝ (Matrix V V ℝ) (lam1 G) u w := by
      simp only [Matrix.algebraMap_matrix_apply, eq_comm]
    rw [conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.sub_apply, adj_comm, h1]
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have h := hH.eigenvalues_mem_spectrum_real i
  rw [← spectrum.singleton_sub_eq, Set.singleton_sub] at h
  obtain ⟨ν, hν, h⟩ := h
  have := (lam1_isGreatest G).2 hν
  simp only [Pi.zero_apply]
  rw [← h]
  simpa using this

theorem quad_eq (G : SimpleGraph V) (c : ℝ) (x : V → ℝ) :
    star x ⬝ᵥ ((algebraMap ℝ (Matrix V V ℝ) c - adj G) *ᵥ x)
      = c * ∑ u, x u ^ 2 - ∑ u, ∑ w, adj G u w * (x u * x w) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, star_trivial]
  congr 1
  · rw [smul_eq_mul]
    congr 1
    simp only [dotProduct, sq]
  · simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring

/-- Rayleigh: `xᵀAx ≤ λ₁ xᵀx`. -/
theorem rayleigh_le [Nonempty V] (G : SimpleGraph V) (x : V → ℝ) :
    ∑ u, ∑ w, adj G u w * (x u * x w) ≤ lam1 G * ∑ u, x u ^ 2 := by
  have := (shifted_posSemidef G).dotProduct_mulVec_nonneg x
  rw [quad_eq] at this
  linarith

/-- Equality in Rayleigh forces an eigenvector. -/
theorem rayleigh_eq [Nonempty V] (G : SimpleGraph V) (x : V → ℝ)
    (h : ∑ u, ∑ w, adj G u w * (x u * x w) = lam1 G * ∑ u, x u ^ 2) (u : V) :
    ∑ w, adj G u w * x w = lam1 G * x u := by
  have h1 : star x ⬝ᵥ ((algebraMap ℝ (Matrix V V ℝ) (lam1 G) - adj G) *ᵥ x) = 0 := by
    rw [quad_eq, h, sub_self]
  rw [(shifted_posSemidef G).dotProduct_mulVec_zero_iff] at h1
  have h2 := congrFun h1 u
  rw [Matrix.sub_mulVec, Pi.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h2
  have h3 : (adj G *ᵥ x) u = ∑ w, adj G u w * x w := rfl
  rw [h3] at h2
  linarith

/-- A nonnegative eigenvector for `λ₁`. -/
theorem exists_perron [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V → ℝ, (∀ u, 0 ≤ v u) ∧ 0 < ∑ u, v u ^ 2 ∧
      ∀ u, ∑ w, adj G u w * v w = lam1 G * v u := by
  have hmem := (lam1_isGreatest G).1
  rw [spectrum_eq] at hmem
  obtain ⟨i, hi⟩ := hmem
  obtain ⟨z, hz⟩ : ∃ z : V → ℝ, z = ⇑((adj_isHermitian G).eigenvectorBasis i) := ⟨_, rfl⟩
  have hzA : adj G *ᵥ z = lam1 G • z := by
    rw [hz, (adj_isHermitian G).mulVec_eigenvectorBasis i, hi]
  have hz0 : 0 < ∑ u, z u ^ 2 := by
    have h1 : ‖(adj_isHermitian G).eigenvectorBasis i‖ = 1 :=
      (adj_isHermitian G).eigenvectorBasis.orthonormal.1 i
    have h2 : ‖(adj_isHermitian G).eigenvectorBasis i‖ ^ 2 = ∑ u, z u ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hz]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [← h2, h1]; norm_num
  have hzq : ∑ u, ∑ w, adj G u w * (z u * z w) = lam1 G * ∑ u, z u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := congrFun hzA u
    have h3 : (adj G *ᵥ z) u = ∑ w, adj G u w * z w := rfl
    rw [h3, Pi.smul_apply, smul_eq_mul] at this
    have h4 : ∑ w, adj G u w * (z u * z w) = z u * ∑ w, adj G u w * z w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [h4, this]; ring
  have hsq : ∑ u, |z u| ^ 2 = ∑ u, z u ^ 2 := by simp only [sq_abs]
  refine ⟨fun u => |z u|, fun u => abs_nonneg _, by rw [hsq]; exact hz0, ?_⟩
  apply rayleigh_eq
  apply le_antisymm (rayleigh_le G _)
  rw [hsq, ← hzq]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
  apply mul_le_mul_of_nonneg_left _ (adj_nonneg G u w)
  rw [← abs_mul]; exact le_abs_self _

/-- The weighted edge sum computes `irr` at a Perron vector. -/
theorem sum_phi (G : SimpleGraph V) (v : V → ℝ) (μ : ℝ) :
    ∑ u, ∑ w, adj G u w * (v u * v w - μ)
      = ∑ u, ∑ w, adj G u w * (v u * v w) - μ * ∑ u, ∑ w, adj G u w := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem phi_le_irr [Nonempty V] (G : SimpleGraph V) (v : V → ℝ) :
    ∑ u, ∑ w, adj G u w * (v u * v w - (∑ z, v z ^ 2) / Fintype.card V)
      ≤ irr G * ∑ z, v z ^ 2 := by
  rw [sum_phi, irr, avgDegree_eq]
  have := rayleigh_le G v
  have h : (∑ z, v z ^ 2) / (Fintype.card V : ℝ) * ∑ u, ∑ w, adj G u w
    = (∑ u, ∑ w, adj G u w) / (Fintype.card V : ℝ) * ∑ z, v z ^ 2 := by ring
  rw [h, sub_mul]; linarith

theorem quad_perron (G : SimpleGraph V) (v : V → ℝ)
    (hv : ∀ u, ∑ w, adj G u w * v w = lam1 G * v u) :
    ∑ u, ∑ w, adj G u w * (v u * v w) = lam1 G * ∑ u, v u ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h4 : ∑ w, adj G u w * (v u * v w) = v u * ∑ w, adj G u w * v w := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [h4, hv u]; ring

theorem phi_eq_irr (G : SimpleGraph V) (v : V → ℝ)
    (hv : ∀ u, ∑ w, adj G u w * v w = lam1 G * v u) :
    ∑ u, ∑ w, adj G u w * (v u * v w - (∑ z, v z ^ 2) / Fintype.card V)
      = irr G * ∑ z, v z ^ 2 := by
  rw [sum_phi, irr, avgDegree_eq, quad_perron G v hv]
  ring

/-- A vector attaining `phi_le_irr` is an eigenvector. -/
theorem eigen_of_phi_eq [Nonempty V] (G : SimpleGraph V) (v : V → ℝ)
    (h : ∑ u, ∑ w, adj G u w * (v u * v w - (∑ z, v z ^ 2) / Fintype.card V)
      = irr G * ∑ z, v z ^ 2) (u : V) : ∑ w, adj G u w * v w = lam1 G * v u := by
  apply rayleigh_eq
  rw [sum_phi, irr, avgDegree_eq] at h
  have h2 : (∑ z, v z ^ 2) / (Fintype.card V : ℝ) * ∑ u, ∑ w, adj G u w
    = (∑ u, ∑ w, adj G u w) / (Fintype.card V : ℝ) * ∑ z, v z ^ 2 := by ring
  rw [h2, sub_mul] at h
  linarith

/-! ### Step 1: comparison with a threshold graph -/

/-- `x` dominates, and two other vertices are adjacent iff the product of their weights is `≥ μ`. -/
def thr (v : V → ℝ) (x : V) (μ : ℝ) : SimpleGraph V where
  Adj u w := u ≠ w ∧ (u = x ∨ w = x ∨ μ ≤ v u * v w)
  symm := ⟨fun u w h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (by rwa [mul_comm]))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem thr_adj (v : V → ℝ) (x : V) (μ : ℝ) (u w : V) :
    (thr v x μ).Adj u w ↔ u ≠ w ∧ (u = x ∨ w = x ∨ μ ≤ v u * v w) := Iff.rfl

omit [Fintype V] [DecidableEq V] in
theorem exists_parent {G : SimpleGraph V} (hG : G.Connected) (x : V) :
    ∃ p : V → V, ∀ u, u ≠ x → G.Adj u (p u) ∧ G.dist (p u) x < G.dist u x := by
  have h : ∀ u, ∃ w, u ≠ x → G.Adj u w ∧ G.dist w x < G.dist u x := by
    intro u
    by_cases hu : u = x
    · exact ⟨x, fun h => absurd hu h⟩
    · obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u x
      cases q with
      | nil => exact absurd rfl hu
      | @cons _ w _ hadj q' =>
        refine ⟨w, fun _ => ⟨hadj, ?_⟩⟩
        have h1 := SimpleGraph.dist_le q'
        rw [SimpleGraph.Walk.length_cons] at hq
        omega
  choose p hp using h
  exact ⟨p, hp⟩

/-- Upper bound for the contribution of the ordered pair `(u,w)`: tree edges are charged to
edges at `x`, all other edges to the positive part. -/
noncomputable def bd (v : V → ℝ) (x : V) (μ : ℝ) (p : V → V) (u w : V) : ℝ :=
  (if u ≠ x ∧ p u = w then v u * v x - μ else 0) + (if w ≠ x ∧ p w = u then v w * v x - μ else 0)
    + (if u ≠ x ∧ w ≠ x ∧ u ≠ w then max 0 (v u * v w - μ) else 0)

theorem bd_ge {G : SimpleGraph V} {v : V → ℝ} (hv : ∀ u, 0 ≤ v u) {x : V} (hx : ∀ u, v u ≤ v x)
    (μ : ℝ) {p : V → V} (hp : ∀ u, u ≠ x → G.Adj u (p u) ∧ G.dist (p u) x < G.dist u x) (u w : V) :
    adj G u w * (v u * v w - μ) ≤ bd v x μ p u w := by
  have hpos : 0 ≤ (if u ≠ x ∧ w ≠ x ∧ u ≠ w then max 0 (v u * v w - μ) else 0) := by
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  unfold bd
  by_cases ha : G.Adj u w
  · rw [adj_one ha, one_mul]
    by_cases h1 : u ≠ x ∧ p u = w
    · have h2 : ¬ (w ≠ x ∧ p w = u) := by
        rintro ⟨hw, hpw⟩
        have d1 := (hp u h1.1).2
        have d2 := (hp w hw).2
        rw [h1.2] at d1; rw [hpw] at d2
        omega
      rw [ite_eq_left h1, ite_eq_right h2]
      have := mul_le_mul_of_nonneg_left (hx w) (hv u)
      linarith
    · rw [ite_eq_right h1]
      by_cases h2 : w ≠ x ∧ p w = u
      · rw [ite_eq_left h2]
        have := mul_le_mul_of_nonneg_left (hx u) (hv w)
        linarith
      · rw [ite_eq_right h2]
        have hux : u ≠ x := by
          rintro rfl
          have hw : w ≠ u := ha.ne'
          have d1 := (hp w hw).2
          have : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.2 ha.symm
          rw [this] at d1
          have h0 : G.dist (p w) u = 0 := by omega
          have hr : G.Reachable (p w) u := (hp w hw).1.symm.reachable.trans ha.symm.reachable
          exact h2 ⟨hw, hr.dist_eq_zero_iff.1 h0⟩
        have hwx : w ≠ x := by
          rintro rfl
          have d1 := (hp u hux).2
          have : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.2 ha
          rw [this] at d1
          have h0 : G.dist (p u) w = 0 := by omega
          have hr : G.Reachable (p u) w := (hp u hux).1.symm.reachable.trans ha.reachable
          exact h1 ⟨hux, hr.dist_eq_zero_iff.1 h0⟩
        rw [ite_eq_left ⟨hux, hwx, ha.ne⟩]
        have := le_max_right 0 (v u * v w - μ)
        linarith
  · rw [adj_zero ha, zero_mul]
    have h1 : ¬ (u ≠ x ∧ p u = w) := fun h => ha (h.2 ▸ (hp u h.1).1)
    have h2 : ¬ (w ≠ x ∧ p w = u) := fun h => ha (h.2 ▸ (hp w h.1).1).symm
    rw [ite_eq_right h1, ite_eq_right h2]
    linarith

theorem bd_sum (v : V → ℝ) (x : V) (μ : ℝ) (p : V → V) :
    ∑ u, ∑ w, bd v x μ p u w = ∑ u, ∑ w, adj (thr v x μ) u w * (v u * v w - μ) := by
  have e1 : ∀ u w, adj (thr v x μ) u w * (v u * v w - μ)
      = (if u ≠ x ∧ w = x then v u * v x - μ else 0) + (if w ≠ x ∧ u = x then v w * v x - μ else 0)
        + (if u ≠ x ∧ w ≠ x ∧ u ≠ w then max 0 (v u * v w - μ) else 0) := by
    intro u w
    by_cases hu : u = x
    · subst hu
      by_cases hw : w = u
      · subst hw
        rw [adj_zero (SimpleGraph.irrefl _)]; simp
      · rw [adj_one ((thr_adj v u μ u w).2 ⟨Ne.symm hw, Or.inl rfl⟩)]
        simp [hw, mul_comm]
    · by_cases hw : w = x
      · subst hw
        rw [adj_one ((thr_adj v w μ u w).2 ⟨hu, Or.inr (Or.inl rfl)⟩)]
        simp [hu]
      · by_cases huw : u = w
        · subst huw
          rw [adj_zero (SimpleGraph.irrefl _)]; simp [hu]
        · by_cases hμ : μ ≤ v u * v w
          · rw [adj_one ((thr_adj v x μ u w).2 ⟨huw, Or.inr (Or.inr hμ)⟩)]
            rw [ite_eq_right (by simp [hw]), ite_eq_right (by simp [hu]), ite_eq_left ⟨hu, hw, huw⟩,
              max_eq_right (by linarith)]
            ring
          · rw [adj_zero (fun h => by
              rcases ((thr_adj v x μ u w).1 h).2 with h | h | h
              · exact hu h
              · exact hw h
              · exact hμ h)]
            rw [ite_eq_right (by simp [hw]), ite_eq_right (by simp [hu]), ite_eq_left ⟨hu, hw, huw⟩,
              max_eq_left (by linarith [not_le.1 hμ])]
            ring
  have s1 : ∀ q : V → V, ∑ u, ∑ w, (if u ≠ x ∧ q u = w then v u * v x - μ else 0)
      = ∑ u, if u ≠ x then v u * v x - μ else 0 := by
    intro q
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u = x
    · simp [hu]
    · simp [hu]
  have s2 : ∀ q : V → V, ∑ u, ∑ w, (if w ≠ x ∧ q w = u then v w * v x - μ else 0)
      = ∑ u, if u ≠ x then v u * v x - μ else 0 := by
    intro q
    rw [Finset.sum_comm]; exact s1 q
  simp_rw [e1]
  unfold bd
  simp_rw [Finset.sum_add_distrib]
  rw [s1 p, s2 p]
  have t1 := s1 (fun _ => x)
  have t2 := s2 (fun _ => x)
  have t1' : ∑ u, ∑ w, (if u ≠ x ∧ w = x then v u * v x - μ else 0)
      = ∑ u, if u ≠ x then v u * v x - μ else 0 := by
    rw [← t1]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [eq_comm]
  have t2' : ∑ u, ∑ w, (if w ≠ x ∧ u = x then v w * v x - μ else 0)
      = ∑ u, if u ≠ x then v u * v x - μ else 0 := by
    rw [← t2]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [eq_comm]
  rw [t1', t2']

/-- The comparison step. -/
theorem thr_sum_ge {G : SimpleGraph V} (hG : G.Connected) {v : V → ℝ} (hv : ∀ u, 0 ≤ v u) {x : V}
    (hx : ∀ u, v u ≤ v x) (μ : ℝ) :
    ∑ u, ∑ w, adj G u w * (v u * v w - μ) ≤ ∑ u, ∑ w, adj (thr v x μ) u w * (v u * v w - μ) := by
  obtain ⟨p, hp⟩ := exists_parent hG x
  rw [← bd_sum v x μ p]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => bd_ge hv hx μ hp u w

/-! ### Step 2: the structure of the threshold graph -/

/-- `G` is a pineapple with clique `K` and attachment vertex `x ∈ K`. -/
def IsPine (G : SimpleGraph V) (x : V) (K : Finset V) : Prop :=
  x ∈ K ∧ ∀ u w, G.Adj u w ↔ u ≠ w ∧ (u = x ∨ w = x ∨ (u ∈ K ∧ w ∈ K))

/-- `G` is a split graph with clique `C ∋ x` dominated by `x`, in which some outside vertex `w`
has the largest neighbourhood, of size at least two, missing some vertex of `C`. -/
structure Near (G : SimpleGraph V) (x : V) (C : Finset V) (w : V) : Prop where
  hx : x ∈ C
  dom : ∀ u, u ≠ x → G.Adj x u
  clique : ∀ u ∈ C, ∀ u' ∈ C, u ≠ u' → G.Adj u u'
  indep : ∀ u, u ∉ C → ∀ u', u' ∉ C → ¬ G.Adj u u'
  hw : w ∉ C
  nested : ∀ u, u ∉ C → ∀ j, G.Adj u j → G.Adj w j
  missing : ∃ y ∈ C, ¬ G.Adj w y
  second : ∃ r, r ≠ x ∧ G.Adj w r

theorem thr_cases {v : V → ℝ} (hv : ∀ u, 0 ≤ v u) (x : V) (μ : ℝ) :
    (∃ K, IsPine (thr v x μ) x K) ∨ ∃ C w, Near (thr v x μ) x C w := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : V → Prop, P = fun u => u ≠ x ∧ ∃ r, r ≠ x ∧ r ≠ u ∧ μ ≤ v u * v r := ⟨_, rfl⟩
  by_cases hall : ∀ u u', P u → P u' → u ≠ u' → μ ≤ v u * v u'
  · left
    refine ⟨insert x (univ.filter P), mem_insert_self _ _, fun u w => ?_⟩
    rw [thr_adj]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      by_cases hu : u = x
      · exact Or.inl hu
      by_cases hw : w = x
      · exact Or.inr (Or.inl hw)
      have hμ : μ ≤ v u * v w := by
        rcases h with h | h | h
        · exact absurd h hu
        · exact absurd h hw
        · exact h
      refine Or.inr (Or.inr ⟨mem_insert_of_mem ?_, mem_insert_of_mem ?_⟩)
      · rw [mem_filter, hP]; exact ⟨mem_univ _, hu, w, hw, hne.symm, hμ⟩
      · rw [mem_filter, hP]; exact ⟨mem_univ _, hw, u, hu, hne, by rwa [mul_comm]⟩
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      rcases h with h | h | ⟨hu, hw⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [mem_insert, mem_filter] at hu hw
        rcases hu with hu | hu
        · exact Or.inl hu
        rcases hw with hw | hw
        · exact Or.inr (Or.inl hw)
        exact Or.inr (Or.inr (hall u w hu.2 hw.2 hne))
  · right
    push Not at hall
    obtain ⟨W, hW⟩ : ∃ W : Finset V, W = univ.filter fun w => P w ∧ ∃ z, P z ∧ z ≠ w ∧ v w ≤ v z ∧
      v z * v w < μ := ⟨_, rfl⟩
    have memW : ∀ w, w ∈ W ↔ P w ∧ ∃ z, P z ∧ z ≠ w ∧ v w ≤ v z ∧ v z * v w < μ := by
      intro w; rw [hW, mem_filter]; simp only [mem_univ, true_and]
    have hWne : W.Nonempty := by
      obtain ⟨u, u', hu, hu', hne, hlt⟩ := hall
      rcases le_total (v u) (v u') with h | h
      · exact ⟨u, (memW u).2 ⟨hu, u', hu', hne.symm, h, by rwa [mul_comm]⟩⟩
      · exact ⟨u', (memW u').2 ⟨hu', u, hu, hne, h, hlt⟩⟩
    obtain ⟨w, hwW, hmax⟩ := Finset.exists_max_image W v hWne
    obtain ⟨hPw, z, hPz, hzw, hvwz, hlt⟩ := (memW w).1 hwW
    have hPw' : w ≠ x ∧ ∃ r, r ≠ x ∧ r ≠ w ∧ μ ≤ v w * v r := by rw [hP] at hPw; exact hPw
    have hPz' : z ≠ x ∧ ∃ r, r ≠ x ∧ r ≠ z ∧ μ ≤ v z * v r := by rw [hP] at hPz; exact hPz
    obtain ⟨hwx, r, hrx, hrw, hμr⟩ := hPw'
    have hww : v w * v w < μ := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hvwz (hv w)) hlt
    -- vertices strictly above `w` satisfy `P`
    have hup : ∀ u, u ≠ x → v w < v u → P u := by
      intro u hux hu
      rw [hP]
      by_cases hru : r = u
      · subst hru
        exact ⟨hux, w, hwx, hrw.symm, by rwa [mul_comm]⟩
      · exact ⟨hux, r, hrx, hru, hμr.trans (mul_le_mul_of_nonneg_right hu.le (hv r))⟩
    -- and are pairwise adjacent
    have hcl : ∀ u u', u ≠ x → u' ≠ x → v w < v u → v w < v u' → u ≠ u' → μ ≤ v u * v u' := by
      intro u u' hu hu' h h' hne
      by_contra hc
      push Not at hc
      rcases le_total (v u) (v u') with hle | hle
      · have := hmax u ((memW u).2 ⟨hup u hu h, u', hup u' hu' h', hne.symm, hle, by rwa [mul_comm]⟩)
        linarith
      · have := hmax u' ((memW u').2 ⟨hup u' hu' h', u, hup u hu h, hne, hle, hc⟩)
        linarith
    obtain ⟨A, hA⟩ : ∃ A : Finset V, A = insert x (univ.filter fun u => v w < v u) := ⟨_, rfl⟩
    have memA : ∀ u, u ∈ A ↔ u = x ∨ v w < v u := by
      intro u; rw [hA, mem_insert, mem_filter]; simp only [mem_univ, true_and]
    have notA : ∀ u, u ∉ A → u ≠ x ∧ v u ≤ v w := by
      intro u hu
      rw [memA] at hu
      push Not at hu
      exact hu
    have hwA : w ∉ A := by
      rw [memA]; push Not; exact ⟨hwx, le_rfl⟩
    have hAcl : ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' → (thr v x μ).Adj u u' := by
      intro u hu u' hu' hne
      rw [thr_adj]
      refine ⟨hne, ?_⟩
      by_cases h1 : u = x
      · exact Or.inl h1
      by_cases h2 : u' = x
      · exact Or.inr (Or.inl h2)
      rcases (memA u).1 hu with h | h
      · exact absurd h h1
      rcases (memA u').1 hu' with h' | h'
      · exact absurd h' h2
      exact Or.inr (Or.inr (hcl u u' h1 h2 h h' hne))
    have hind : ∀ u, u ∉ A → ∀ u', u' ∉ A → ¬ (thr v x μ).Adj u u' := by
      intro u hu u' hu' hadj
      obtain ⟨h1, h2⟩ := notA u hu
      obtain ⟨h1', h2'⟩ := notA u' hu'
      rcases ((thr_adj v x μ u u').1 hadj).2 with h | h | h
      · exact h1 h
      · exact h1' h
      · have := mul_le_mul h2 h2' (hv u') (hv w)
        linarith
    have hnest : ∀ u, u ∉ A → ∀ j, (thr v x μ).Adj u j → (thr v x μ).Adj w j := by
      intro u hu j hadj
      obtain ⟨h1, h2⟩ := notA u hu
      rw [thr_adj]
      rcases ((thr_adj v x μ u j).1 hadj).2 with h | h | h
      · exact absurd h h1
      · exact ⟨fun h' => hwx (h' ▸ h), Or.inr (Or.inl h)⟩
      · have h3 : μ ≤ v w * v j := h.trans (mul_le_mul_of_nonneg_right h2 (hv j))
        refine ⟨?_, Or.inr (Or.inr h3)⟩
        rintro rfl
        linarith
    have hdom : ∀ u, u ≠ x → (thr v x μ).Adj x u := fun u hu =>
      (thr_adj v x μ x u).2 ⟨hu.symm, Or.inl rfl⟩
    have hsec : ∃ r, r ≠ x ∧ (thr v x μ).Adj w r :=
      ⟨r, hrx, (thr_adj v x μ w r).2 ⟨hrw.symm, Or.inr (Or.inr hμr)⟩⟩
    have hwnot : ∀ y, y ≠ x → v y * v w < μ → ¬ (thr v x μ).Adj w y := by
      intro y hy h hadj
      rcases ((thr_adj v x μ w y).1 hadj).2 with h' | h' | h'
      · exact hwx h'
      · exact hy h'
      · rw [mul_comm] at h'; linarith
    by_cases hex : ∃ y ∈ A, y ≠ x ∧ v y * v w < μ
    · obtain ⟨y, hyA, hyx, hy⟩ := hex
      exact ⟨A, w, ⟨(memA x).2 (Or.inl rfl), hdom, hAcl, hind, hwA, hnest,
        ⟨y, hyA, hwnot y hyx hy⟩, hsec⟩⟩
    · push Not at hex
      have hzA : z ∉ A := fun h => by
        have := hex z h hPz'.1
        linarith
      have hzw' : v z = v w := le_antisymm (notA z hzA).2 hvwz
      have hzadj : ∀ u ∈ A, (thr v x μ).Adj z u := by
        intro u hu
        rw [thr_adj]
        refine ⟨fun h => hzA (h ▸ hu), ?_⟩
        by_cases hux : u = x
        · exact Or.inr (Or.inl hux)
        · refine Or.inr (Or.inr ?_)
          rw [hzw', mul_comm]
          exact hex u hu hux
      have hzA' : ∀ u, u ∉ insert z A → u ∉ A := fun u hu h => hu (mem_insert_of_mem h)
      refine ⟨insert z A, w, ⟨mem_insert_of_mem ((memA x).2 (Or.inl rfl)), hdom, ?_,
        fun u hu u' hu' => hind u (hzA' u hu) u' (hzA' u' hu'), ?_,
        fun u hu => hnest u (hzA' u hu), ⟨z, mem_insert_self _ _, hwnot z hPz'.1 hlt⟩, hsec⟩⟩
      · intro u hu u' hu' hne
        rw [mem_insert] at hu hu'
        rcases hu with rfl | hu
        · rcases hu' with rfl | hu'
          · exact absurd rfl hne
          · exact hzadj u' hu'
        · rcases hu' with rfl | hu'
          · exact (hzadj u hu).symm
          · exact hAcl u hu u' hu' hne
      · rw [mem_insert]
        push Not
        exact ⟨hzw.symm, hwA⟩

/-! ### Step 3: the spectral bound for near-pineapples -/

/-- A Perron vector normalised to `1` at a dominating vertex. -/
theorem perron_norm [Nonempty V] (G : SimpleGraph V) (x : V) (hdom : ∀ u, u ≠ x → G.Adj x u) :
    ∃ v : V → ℝ, (∀ u, 0 ≤ v u) ∧ v x = 1 ∧ ∀ u, ∑ w, adj G u w * v w = lam1 G * v u := by
  obtain ⟨v, hv0, hpos, hv⟩ := exists_perron G
  have hx : 0 < v x := by
    by_contra h
    have hx0 : v x = 0 := le_antisymm (not_lt.1 h) (hv0 x)
    have h1 := hv x
    rw [hx0, mul_zero, Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => mul_nonneg (adj_nonneg G x w) (hv0 w))] at h1
    have : ∑ u, v u ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u = x
      · rw [hu, hx0]; norm_num
      · have := h1 u (mem_univ _)
        rw [adj_one (hdom u hu), one_mul] at this
        rw [this]; norm_num
    linarith
  refine ⟨fun u => v u / v x, fun u => div_nonneg (hv0 u) hx.le, div_self hx.ne', fun u => ?_⟩
  have : ∑ w, adj G u w * (v w / v x) = (∑ w, adj G u w * v w) / v x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [this, hv u]; ring

theorem sum_adj_clique {G : SimpleGraph V} {C : Finset V} (hC : ∀ u ∈ C, ∀ u' ∈ C, u ≠ u' → G.Adj u u')
    (v : V → ℝ) {j : V} (hj : j ∈ C) : ∑ i ∈ C, adj G j i * v i = ∑ i ∈ C, v i - v j := by
  rw [← Finset.add_sum_erase C _ hj, ← Finset.add_sum_erase C v hj, adj_zero (SimpleGraph.irrefl _)]
  have : ∑ i ∈ C.erase j, adj G j i * v i = ∑ i ∈ C.erase j, v i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [adj_one (hC j hj i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm), one_mul]
  rw [this]; ring

omit [Fintype V] [DecidableEq V] in
theorem cast_sum_sub (s : Finset V) (d : V → ℕ) (h : ∀ u ∈ s, 1 ≤ d u) :
    ∑ u ∈ s, (d u : ℝ) = s.card + ((∑ u ∈ s, (d u - 1) : ℕ) : ℝ) := by
  rw [Nat.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Nat.cast_sub (h u hu)]
  push_cast; ring

open Classical in
/-- Near-pineapples lose: `n · irr G < n²/4 - 3n/2 + 16/5`, and `irr G < 9/40` if `n = 4`. -/
theorem near_bound [Nonempty V] {G : SimpleGraph V} {x : V} {C : Finset V} {w : V}
    (h : Near G x C w) :
    (Fintype.card V : ℝ) * irr G
        < (Fintype.card V : ℝ)^2/4 - 3*(Fintype.card V : ℝ)/2 + 16/5 ∧
      4 ≤ Fintype.card V ∧
      (Fintype.card V = 4 → (Fintype.card V : ℝ) * irr G < 9/10) := by
  obtain ⟨v, hv0, hvx, hv⟩ := perron_norm G x h.dom
  obtain ⟨y, hyC, hy⟩ := h.missing
  obtain ⟨r, hrx, hr⟩ := h.second
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = lam1 G := ⟨_, rfl⟩
  rw [← hlam] at hv
  have hn0 : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  -- split sums over `C` and its complement
  have split : ∀ g : V → ℝ, ∑ i, g i = ∑ i ∈ C, g i + ∑ i ∈ Cᶜ, g i := fun g =>
    (Finset.sum_add_sum_compl C g).symm
  obtain ⟨SC, hSC⟩ : ∃ S, S = ∑ i ∈ C, v i := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ i ∈ Cᶜ, v i := ⟨_, rfl⟩
  have hYge : 0 ≤ Y := by rw [hY]; exact Finset.sum_nonneg fun i _ => hv0 i
  have inC : ∀ j ∈ C, (lam+1) * v j = SC + ∑ u ∈ Cᶜ, adj G j u * v u := by
    intro j hj
    have h1 := hv j
    rw [split, sum_adj_clique h.clique v hj, ← hSC] at h1
    linarith
  have outC : ∀ u, u ∉ C → lam * v u = ∑ j ∈ C, adj G u j * v j := by
    intro u hu
    have h1 := hv u
    rw [split] at h1
    have h2 : ∑ i ∈ Cᶜ, adj G u i * v i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [adj_zero (h.indep u hu i (by simpa using hi)), zero_mul]
    rw [h2, add_zero] at h1
    exact h1.symm
  have hxx : lam + 1 = SC + Y := by
    have h1 := inC x h.hx
    rw [hvx, mul_one] at h1
    rw [h1, hY]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have : u ≠ x := by rintro rfl; exact (by simpa using hu : u ∉ C) h.hx
    rw [adj_one (h.dom u this), one_mul]
  have hSC1 : 1 ≤ SC := by
    rw [hSC, ← hvx]
    exact Finset.single_le_sum (f := v) (fun i _ => hv0 i) h.hx
  have hlam0 : 0 ≤ lam := by linarith
  have hl1 : 0 < lam + 1 := by linarith
  -- entries are at most one on `C`
  have hle1 : ∀ j ∈ C, v j ≤ 1 := by
    intro j hj
    have h1 := inC j hj
    have h2 : ∑ u ∈ Cᶜ, adj G j u * v u ≤ Y := by
      rw [hY]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [adj_apply]
      split_ifs
      · rw [one_mul]
      · rw [zero_mul]; exact hv0 u
    have h3 : (lam+1) * v j ≤ (lam+1) * 1 := by rw [h1, mul_one, hxx]; linarith
    exact le_of_mul_le_mul_left h3 hl1
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = C.filter (G.Adj w) := ⟨_, rfl⟩
  have memT : ∀ j, j ∈ T ↔ j ∈ C ∧ G.Adj w j := fun j => by rw [hT, mem_filter]
  have hTC : T ⊆ C := fun j hj => ((memT j).1 hj).1
  have hwx : w ≠ x := by rintro rfl; exact h.hw h.hx
  have hxT : x ∈ T := (memT x).2 ⟨h.hx, (h.dom w hwx).symm⟩
  have hrC : r ∈ C := by
    by_contra hc
    exact h.indep w h.hw r hc hr
  have hrT : r ∈ T := (memT r).2 ⟨hrC, hr⟩
  -- vertices of `C` outside `T` have no outside neighbours
  have noout : ∀ j ∈ C, j ∉ T → ∀ u, u ∉ C → adj G j u = 0 := by
    intro j hj hjT u hu
    apply adj_zero
    intro ha
    exact hjT ((memT j).2 ⟨hj, h.nested u hu j ha.symm⟩)
  have hyT : y ∉ T := fun hc => hy ((memT y).1 hc).2
  have low : ∀ j ∈ C, j ∉ T → (lam+1) * v j = SC := by
    intro j hj hjT
    rw [inC j hj, Finset.sum_eq_zero, add_zero]
    intro u hu
    rw [noout j hj hjT u (by simpa using hu), zero_mul]
  obtain ⟨a, ha⟩ : ∃ a, a = v y := ⟨_, rfl⟩
  have haS : (lam+1) * a = SC := by rw [ha]; exact low y hyC hyT
  have ha0 : 0 < a := by
    by_contra hc
    have : a ≤ 0 := not_lt.1 hc
    nlinarith
  -- cardinalities
  obtain ⟨f, hf⟩ : ∃ f, C.card = f + 1 := ⟨C.card - 1, by
    have := Finset.card_pos.2 ⟨x, h.hx⟩; omega⟩
  obtain ⟨e, he⟩ : ∃ e, T.card = e + 1 := ⟨T.card - 1, by
    have := Finset.card_pos.2 ⟨x, hxT⟩; omega⟩
  have he1 : 1 ≤ e := by
    have h1 : ({x, r} : Finset V) ⊆ T := by
      intro j hj
      rw [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hxT
      · exact hrT
    have h2 := Finset.card_le_card h1
    rw [Finset.card_pair hrx.symm, he] at h2
    omega
  have hef : e + 1 ≤ f := by
    have h1 : T ⊂ C := ⟨hTC, fun hc => hyT (hc hyC)⟩
    have h2 := Finset.card_lt_card h1
    omega
  obtain ⟨dg, hdg⟩ : ∃ dg : V → ℕ, dg = fun u => (C.filter (G.Adj u)).card := ⟨_, rfl⟩
  have dgsum : ∀ u, ∑ j ∈ C, adj G u j = (dg u : ℝ) := by
    intro u
    simp_rw [adj_apply]
    rw [Finset.sum_boole, hdg]
  have dg1 : ∀ u, u ∉ C → 1 ≤ dg u := by
    intro u hu
    rw [hdg]
    refine Finset.card_pos.2 ⟨x, mem_filter.2 ⟨h.hx, ?_⟩⟩
    exact (h.dom u (by rintro rfl; exact hu h.hx)).symm
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ∑ u ∈ Cᶜ, (dg u - 1) := ⟨_, rfl⟩
  have hcc : (Cᶜ.card : ℝ) = (Fintype.card V : ℝ) - 1 - f := by
    have h1 := Finset.card_add_card_compl C
    have h2 : ((C.card : ℝ) + Cᶜ.card) = Fintype.card V := by exact_mod_cast h1
    rw [hf] at h2; push_cast at h2; linarith
  have hMsum : ∑ u ∈ Cᶜ, (dg u : ℝ) = ((Fintype.card V : ℝ) - 1 - f) + M := by
    rw [← hcc, hM, cast_sum_sub Cᶜ dg (fun u hu => dg1 u (by simpa using hu))]
  have heM : e ≤ M := by
    have h1 : dg w - 1 = e := by
      rw [hdg]; simp only
      rw [← hT, he]; omega
    rw [hM, ← h1]
    exact Finset.single_le_sum (f := fun u => dg u - 1) (fun i _ => Nat.zero_le _)
      (by simpa using h.hw)
  -- (B)
  have hB : lam*(lam+1)*(1-a) ≤ ((Fintype.card V : ℝ) - 1 - f) + M := by
    have h1 : lam * Y ≤ ((Fintype.card V : ℝ) - 1 - f) + M := by
      rw [hY, Finset.mul_sum, ← hMsum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [outC u (by simpa using hu), ← dgsum u]
      refine Finset.sum_le_sum fun j hj => ?_
      have := mul_le_mul_of_nonneg_left (hle1 j hj) (adj_nonneg G u j)
      linarith
    have h2 : Y = (lam+1)*(1-a) := by linarith
    rw [h2] at h1
    linarith
  -- `λ ≥ f`
  have hlamf : (f:ℝ) ≤ lam := by
    have h1 : ∀ j ∈ C, a ≤ v j := by
      intro j hj
      have h2 := inC j hj
      have h3 : 0 ≤ ∑ u ∈ Cᶜ, adj G j u * v u :=
        Finset.sum_nonneg fun u _ => mul_nonneg (adj_nonneg G j u) (hv0 u)
      have h4 : (lam+1) * a ≤ (lam+1) * v j := by linarith
      exact le_of_mul_le_mul_left h4 hl1
    have h2 : (C.card : ℝ) * a ≤ SC := by
      rw [hSC, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum C v a h1
    rw [hf, ← haS] at h2
    push_cast at h2
    have := le_of_mul_le_mul_right h2 ha0
    linarith
  have hlampos : 0 < lam := by
    have : (2:ℝ) ≤ f := by exact_mod_cast (by omega : 2 ≤ f)
    linarith
  -- (D')
  obtain ⟨ST, hST⟩ : ∃ S, S = ∑ j ∈ T, v j := ⟨_, rfl⟩
  have hSTw : lam * v w = ST := by
    rw [outC w h.hw, hST, hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [adj_apply]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  have hSTa : ST = a*(lam+1-(f-e)) := by
    have h1 : ∑ j ∈ C \ T, v j = ((f:ℝ) - e) * a := by
      have h2 : ∀ j ∈ C \ T, v j = a := by
        intro j hj
        rw [mem_sdiff] at hj
        have h3 := low j hj.1 hj.2
        rw [← haS] at h3
        exact mul_left_cancel₀ hl1.ne' h3
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have h3 := Finset.card_sdiff_add_card_eq_card hTC
      have h4 : (((C \ T).card : ℝ) + T.card) = C.card := by exact_mod_cast h3
      rw [he, hf] at h4; push_cast at h4; linarith
    have h2 := Finset.sum_sdiff (f := v) hTC
    rw [h1, ← hST, ← hSC, ← haS] at h2
    linarith
  have hmaxw : ∀ u, u ∉ C → v u ≤ v w := by
    intro u hu
    have h1 : lam * v u ≤ lam * v w := by
      rw [outC u hu, outC w h.hw]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hv0 j)
      by_cases hadj : G.Adj u j
      · rw [adj_one hadj, adj_one (h.nested u hu j hadj)]
      · rw [adj_zero hadj]; exact adj_nonneg G w j
    exact le_of_mul_le_mul_left h1 hlampos
  have hbound : (lam+1) * ST ≤ (lam+1) + e * SC + v w * M := by
    rw [hST, ← Finset.add_sum_erase T v hxT, hvx, mul_add, mul_one, Finset.mul_sum]
    have h1 : ∑ j ∈ T.erase x, (lam+1) * v j
        = e * SC + ∑ j ∈ T.erase x, ∑ u ∈ Cᶜ, adj G j u * v u := by
      rw [Finset.sum_congr rfl fun j hj => inC j (hTC (mem_of_mem_erase hj)),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hxT, he, nsmul_eq_mul]
      simp
    rw [h1, Finset.sum_comm]
    have h2 : ∑ u ∈ Cᶜ, ∑ j ∈ T.erase x, adj G j u * v u ≤ ∑ u ∈ Cᶜ, v w * ((dg u - 1 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have huC : u ∉ C := by simpa using hu
      have hux : u ≠ x := by rintro rfl; exact huC h.hx
      have h3 : ∑ j ∈ T.erase x, adj G j u = ((dg u - 1 : ℕ) : ℝ) := by
        have h4 : ∑ j ∈ T, adj G j u = (dg u : ℝ) := by
          rw [← dgsum u, ← Finset.sum_subset hTC]
          · exact Finset.sum_congr rfl fun j _ => adj_comm G j u
          · intro j hj hjT
            rw [adj_comm]; exact noout j hj hjT u huC
        rw [← Finset.add_sum_erase T _ hxT, adj_one (h.dom u hux)] at h4
        rw [Nat.cast_sub (dg1 u huC)]
        push_cast; linarith
      rw [← Finset.sum_mul, h3, mul_comm]
      exact mul_le_mul_of_nonneg_right (hmaxw u huC) (Nat.cast_nonneg _)
    rw [← Finset.mul_sum, ← Nat.cast_sum, ← hM] at h2
    linarith
  have hD : a*(lam+1-(f-e))*(lam*(lam+1)-M) ≤ lam*(lam+1)*(1+e*a) := by
    rw [← hSTa]
    have h1 := mul_le_mul_of_nonneg_left hbound hlam0
    rw [← haS] at h1
    have h2 : lam * (v w * M) = ST * M := by rw [← hSTw]; ring
    nlinarith
  -- the number of edges
  have hedges : ∑ u, ∑ i, adj G u i = f*(f+1) + 2*((Fintype.card V : ℝ) - 1 - f) + 2*M := by
    rw [split]
    have h1 : ∑ u ∈ C, ∑ i, adj G u i = f*(f+1) + (((Fintype.card V : ℝ) - 1 - f) + M) := by
      have h2 : ∀ u ∈ C, ∑ i, adj G u i = f + ∑ i ∈ Cᶜ, adj G u i := by
        intro u hu
        rw [split]
        congr 1
        have h3 := sum_adj_clique h.clique (fun _ => 1) hu
        simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h3
        rw [h3, hf]; push_cast; ring
      have hsw : ∑ j ∈ C, ∑ i ∈ Cᶜ, adj G j i = ∑ i ∈ Cᶜ, ∑ j ∈ C, adj G j i := Finset.sum_comm
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, hf, nsmul_eq_mul,
        hsw, ← hMsum]
      congr 1
      · push_cast; ring
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← dgsum u]
        exact Finset.sum_congr rfl fun j _ => adj_comm G j u
    have h2 : ∑ u ∈ Cᶜ, ∑ i, adj G u i = ((Fintype.card V : ℝ) - 1 - f) + M := by
      rw [← hMsum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [split, dgsum u, Finset.sum_eq_zero, add_zero]
      intro i hi
      exact adj_zero (h.indep u (by simpa using hu) i (by simpa using hi))
    rw [h1, h2]; ring
  have hirr : (Fintype.card V : ℝ) * irr G
      = (Fintype.card V : ℝ) * lam - (f*(f+1) + 2*((Fintype.card V : ℝ) - 1 - f) + 2*M) := by
    rw [irr, avgDegree_eq, hedges, ← hlam, mul_sub, mul_div_cancel₀ _ hn0.ne']
  have hcard : f + 2 ≤ Fintype.card V := by
    have h1 : C.card < Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun hc => h.hw (hc (mem_univ w))⟩
    omega
  refine ⟨?_, by omega, ?_⟩
  · rw [hirr]
    exact core f e M _ lam a he1 hef heM hlamf hB hD
  · intro h4
    have hf2 : f = 2 := by omega
    have he2 : e = 1 := by omega
    have hc1 : Cᶜ.card = 1 := by
      have := Finset.card_add_card_compl C
      omega
    have hM1 : M = 1 := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hc1
      have hwz : w = z := by
        have : w ∈ Cᶜ := by simpa using h.hw
        rw [hz, mem_singleton] at this; exact this
      rw [hM, hz, Finset.sum_singleton, ← hwz, hdg]
      simp only
      rw [← hT, he]; omega
    rw [hirr, h4, hf2, hM1]
    rw [h4, hf2, hM1] at hB
    rw [hf2, he2, hM1] at hD
    have hl2 : (2:ℝ) ≤ lam := by rw [hf2] at hlamf; exact_mod_cast hlamf
    have := core4 lam a hl2 (by push_cast at hB; linarith) (by push_cast at hD; nlinarith)
    push_cast
    linarith

/-! ### Step 4: pineapples -/

theorem IsPine.dom {G : SimpleGraph V} {x : V} {K : Finset V} (h : IsPine G x K) (u : V)
    (hu : u ≠ x) : G.Adj x u := (h.2 x u).2 ⟨hu.symm, Or.inl rfl⟩

theorem IsPine.clique {G : SimpleGraph V} {x : V} {K : Finset V} (h : IsPine G x K) :
    ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → G.Adj u u' := fun u hu u' hu' hne =>
  (h.2 u u').2 ⟨hne, Or.inr (Or.inr ⟨hu, hu'⟩)⟩

theorem IsPine.adj_out {G : SimpleGraph V} {x : V} {K : Finset V} (h : IsPine G x K) {u : V}
    (hu : u ∉ K) (j : V) (hj : j ≠ x) : adj G u j = 0 := by
  apply adj_zero
  intro ha
  rcases ((h.2 u j).1 ha).2 with h' | h' | h'
  · exact hu (h' ▸ h.1)
  · exact hj h'
  · exact hu h'.1

/-- The equations of a normalised nonnegative eigenvector of a pineapple. -/
theorem IsPine.eqs {G : SimpleGraph V} {x : V} {K : Finset V} (h : IsPine G x K) {v : V → ℝ}
    {lam : ℝ} (hvx : v x = 1) (hv : ∀ u, ∑ w, adj G u w * v w = lam * v u) :
    lam + 1 = ∑ i ∈ K, v i + ∑ i ∈ Kᶜ, v i ∧
    (∀ u ∈ K, u ≠ x → (lam + 1) * v u = ∑ i ∈ K, v i) ∧
    (∀ u, u ∉ K → lam * v u = 1) := by
  have split : ∀ g : V → ℝ, ∑ i, g i = ∑ i ∈ K, g i + ∑ i ∈ Kᶜ, g i := fun g =>
    (Finset.sum_add_sum_compl K g).symm
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hv x
    rw [split, sum_adj_clique h.clique v h.1, hvx, mul_one] at h1
    have h2 : ∑ i ∈ Kᶜ, adj G x i * v i = ∑ i ∈ Kᶜ, v i := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have : u ≠ x := by rintro rfl; exact (by simpa using hu : u ∉ K) h.1
      rw [adj_one (h.dom u this), one_mul]
    rw [h2] at h1
    linarith
  · intro u hu hux
    have h1 := hv u
    rw [split, sum_adj_clique h.clique v hu] at h1
    have h2 : ∑ i ∈ Kᶜ, adj G u i * v i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [adj_comm, h.adj_out (by simpa using hi) u hux, zero_mul]
    rw [h2] at h1
    linarith
  · intro u hu
    have hux : u ≠ x := by rintro rfl; exact hu h.1
    rw [← hv u, Finset.sum_eq_single x]
    · rw [adj_comm, adj_one (h.dom u hux), hvx, one_mul]
    · intro j _ hj
      rw [h.adj_out hu j hj, zero_mul]
    · intro hc; exact absurd (mem_univ x) hc

theorem compl_card {K : Finset V} {f : ℕ} (hf : K.card = f + 1) :
    (Kᶜ.card : ℝ) = (Fintype.card V : ℝ) - 1 - f := by
  have h1 := Finset.card_add_card_compl K
  have h2 : ((K.card : ℝ) + Kᶜ.card) = Fintype.card V := by exact_mod_cast h1
  rw [hf] at h2; push_cast at h2; linarith

/-- The spectral radius of a pineapple with clique size `f+1` is `f+s` with `s` a root of a cubic,
and the resulting value of `irr`. -/
theorem IsPine.root [Nonempty V] {G : SimpleGraph V} {x : V} {K : Finset V} (h : IsPine G x K)
    {f : ℕ} (hf : K.card = f + 1) :
    ∃ s : ℝ, 0 ≤ s ∧ lam1 G = f + s ∧
      ((f:ℝ)+s)*(f+s+1)*s = ((Fintype.card V : ℝ)-1-f)*(1+s) ∧
      (Fintype.card V : ℝ) * irr G
        = (Fintype.card V : ℝ)^2/4 - 3*(Fintype.card V : ℝ)/2 + 9/4
          + ((Fintype.card V : ℝ)*s - ((Fintype.card V : ℝ)/2-f+1/2)^2) := by
  obtain ⟨v, hv0, hvx, hv⟩ := perron_norm G x h.dom
  obtain ⟨h1, h2, h3⟩ := h.eqs hvx hv
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = lam1 G := ⟨_, rfl⟩
  rw [← hlam] at h1 h2 h3
  have hn0 : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨SK, hSK⟩ : ∃ S, S = ∑ i ∈ K, v i := ⟨_, rfl⟩
  obtain ⟨Sp, hSp⟩ : ∃ S, S = ∑ i ∈ Kᶜ, v i := ⟨_, rfl⟩
  rw [← hSK, ← hSp] at h1
  rw [← hSK] at h2
  have hSp0 : 0 ≤ Sp := by rw [hSp]; exact Finset.sum_nonneg fun i _ => hv0 i
  have hSK1 : 1 ≤ SK := by
    rw [hSK, ← hvx]
    exact Finset.single_le_sum (f := v) (fun i _ => hv0 i) h.1
  have hlam0 : 0 ≤ lam := by linarith
  have e1 : (lam+1) * SK = (lam+1) + f * SK := by
    have : (lam+1) * SK = ∑ i ∈ K, (lam+1) * v i := by rw [hSK, Finset.mul_sum]
    rw [this, ← Finset.add_sum_erase K _ h.1, hvx, mul_one,
      Finset.sum_congr rfl fun u hu => h2 u (mem_of_mem_erase hu) (ne_of_mem_erase hu),
      Finset.sum_const, Finset.card_erase_of_mem h.1, hf, nsmul_eq_mul]
    simp
  have e2 : lam * Sp = (Fintype.card V : ℝ)-1-f := by
    rw [hSp, Finset.mul_sum, Finset.sum_congr rfl fun u hu => h3 u (by simpa using hu),
      Finset.sum_const, nsmul_eq_mul, mul_one, compl_card hf]
  have hN : 0 ≤ (Fintype.card V : ℝ)-1-f := by rw [← e2]; exact mul_nonneg hlam0 hSp0
  obtain ⟨s, hs⟩ : ∃ s, s = lam - f := ⟨_, rfl⟩
  have hls : lam = f + s := by rw [hs]; ring
  have e3 : (1+s) * SK = lam + 1 := by rw [hs]; linarith
  have h1s : 0 < 1 + s := by
    by_contra hc
    have : (1+s) * SK ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by linarith)
    linarith
  have e4 : lam*(lam+1)*s = ((Fintype.card V : ℝ)-1-f)*(1+s) := by
    have : lam*(1+s)*(lam+1) = lam*((1+s)*SK) + (1+s)*(lam*Sp) := by rw [h1]; ring
    rw [e3, e2] at this
    linarith
  have hs0 : 0 ≤ s := by
    rcases hlam0.eq_or_lt with h0 | h0
    · have f0 : (f:ℝ) = -s := by rw [hs, ← h0]; ring
      have : (f:ℝ) < 1 := by linarith
      have : f < 1 := by exact_mod_cast this
      have : f = 0 := by omega
      rw [this] at f0; push_cast at f0; linarith
    · by_contra hc
      have h4 : lam*(lam+1)*s < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hc)
      have h5 : 0 ≤ ((Fintype.card V : ℝ)-1-f)*(1+s) := mul_nonneg hN h1s.le
      linarith
  have hedges : ∑ u, ∑ i, adj G u i = f*(f+1) + 2*((Fintype.card V : ℝ) - 1 - f) := by
    rw [← Finset.sum_add_sum_compl K]
    have out : ∀ u, u ∉ K → ∑ i, adj G u i = 1 := by
      intro u hu
      rw [Finset.sum_eq_single x]
      · rw [adj_comm, adj_one (h.dom u (by rintro rfl; exact hu h.1))]
      · intro j _ hj; exact h.adj_out hu j hj
      · intro hc; exact absurd (mem_univ x) hc
    have outS : ∑ u ∈ Kᶜ, ∑ i, adj G u i = (Fintype.card V : ℝ) - 1 - f := by
      rw [Finset.sum_congr rfl fun u hu => out u (by simpa using hu), Finset.sum_const, nsmul_eq_mul,
        mul_one, compl_card hf]
    rw [outS]
    have inn : ∀ u ∈ K, ∑ i, adj G u i = f + ∑ i ∈ Kᶜ, adj G u i := by
      intro u hu
      rw [← Finset.sum_add_sum_compl K]
      congr 1
      have h3 := sum_adj_clique h.clique (fun _ => 1) hu
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h3
      rw [h3, hf]; push_cast; ring
    have hsw : ∑ j ∈ K, ∑ i ∈ Kᶜ, adj G j i = ∑ i ∈ Kᶜ, ∑ j ∈ K, adj G j i := Finset.sum_comm
    have hone : ∀ i ∈ Kᶜ, ∑ j ∈ K, adj G j i = 1 := by
      intro i hi
      have hiK : i ∉ K := by simpa using hi
      rw [← out i hiK, ← Finset.sum_add_sum_compl K (fun j => adj G i j)]
      have : ∑ j ∈ Kᶜ, adj G i j = 0 := by
        refine Finset.sum_eq_zero fun j hj => h.adj_out hiK j ?_
        rintro rfl; exact (by simpa using hj : j ∉ K) h.1
      rw [this, add_zero]
      exact Finset.sum_congr rfl fun j _ => adj_comm G j i
    rw [Finset.sum_congr rfl inn, Finset.sum_add_distrib, Finset.sum_const, hf, nsmul_eq_mul,
      hsw, Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one, compl_card hf]
    push_cast; ring
  refine ⟨s, hs0, by rw [← hlam]; exact hls, by rw [hls] at e4; exact e4, ?_⟩
  rw [irr, avgDegree_eq, hedges, ← hlam, mul_sub, mul_div_cancel₀ _ hn0.ne', hls]
  ring

theorem root_unique {f N s t : ℝ} (hf : 0 ≤ f) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : (f+s)*(f+s+1)*s = N*(1+s)) (h2 : (f+t)*(f+t+1)*t = N*(1+t)) : s = t := by
  have key : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → (f+s)*(f+s+1)*s = N*(1+s) →
      (f+t)*(f+t+1)*t = N*(1+t) → ¬ s < t := by
    intro s t hs ht h1 h2 hlt
    have ht0 : 0 < t := lt_of_le_of_lt hs hlt
    have a1 : (f+s)*(f+s+1) ≤ (f+t)*(f+t+1) := by
      apply mul_le_mul <;> linarith
    have a2 : s*(1+t) < t*(1+s) := by linarith
    have a3 : (f+s)*(f+s+1)*(s*(1+t)) ≤ (f+t)*(f+t+1)*(s*(1+t)) :=
      mul_le_mul_of_nonneg_right a1 (by positivity)
    have a4 : (f+t)*(f+t+1)*(s*(1+t)) < (f+t)*(f+t+1)*(t*(1+s)) :=
      mul_lt_mul_of_pos_left a2 (by positivity)
    have a5 : (f+s)*(f+s+1)*(s*(1+t)) = N*(1+s)*(1+t) := by rw [← h1]; ring
    have a6 : (f+t)*(f+t+1)*(t*(1+s)) = N*(1+t)*(1+s) := by rw [← h2]; ring
    linarith
  exact le_antisymm (not_lt.1 (key ht hs h2 h1)) (not_lt.1 (key hs ht h1 h2))

/-- Two pineapples on the same vertex set with the same clique size have the same `irr`. -/
theorem IsPine.irr_eq [Nonempty V] {G H : SimpleGraph V} {x y : V} {K L : Finset V}
    (hG : IsPine G x K) (hH : IsPine H y L) (hc : K.card = L.card) : irr G = irr H := by
  obtain ⟨f, hf⟩ : ∃ f, K.card = f + 1 := ⟨K.card - 1, by
    have := Finset.card_pos.2 ⟨x, hG.1⟩; omega⟩
  obtain ⟨s, hs0, _, hs, hsi⟩ := hG.root hf
  obtain ⟨t, ht0, _, ht, hti⟩ := hH.root (hc ▸ hf)
  have hst := root_unique (Nat.cast_nonneg f) hs0 ht0 hs ht
  have hn0 : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [hst, ← hti] at hsi
  exact mul_left_cancel₀ hn0.ne' hsi

/-! ### Step 5: uniqueness -/

/-- In a pineapple with at least one pendant vertex and at least three vertices, every entry of the
normalised eigenvector other than the one at `x` is positive and less than `1`. -/
theorem IsPine.lt_one {G : SimpleGraph V} {x : V} {K : Finset V} (h : IsPine G x K)
    (hcard : 3 ≤ Fintype.card V) {p : V} (hp : p ∉ K) {v : V → ℝ} {lam : ℝ} (hv0 : ∀ u, 0 ≤ v u)
    (hvx : v x = 1) (hv : ∀ u, ∑ w, adj G u w * v w = lam * v u) :
    ∀ u, u ≠ x → v u < 1 ∧ 0 < v u := by
  obtain ⟨h1, h2, h3⟩ := h.eqs hvx hv
  have hSK1 : 1 ≤ ∑ i ∈ K, v i := by
    rw [← hvx]; exact Finset.single_le_sum (f := v) (fun i _ => hv0 i) h.1
  have hSp0 : 0 ≤ ∑ i ∈ Kᶜ, v i := Finset.sum_nonneg fun i _ => hv0 i
  have hlam0 : 0 ≤ lam := by linarith
  have hpv := h3 p hp
  have hlam : 0 < lam := by
    rcases hlam0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hpv; norm_num at hpv
    · exact h0
  have hpos : ∀ u, u ∉ K → 0 < v u := by
    intro u hu
    have := h3 u hu
    by_contra hc
    have h0 : v u = 0 := le_antisymm (not_lt.1 hc) (hv0 u)
    rw [h0, mul_zero] at this; norm_num at this
  have hSp : 0 < ∑ i ∈ Kᶜ, v i := Finset.sum_pos (fun i hi => hpos i (by simpa using hi))
    ⟨p, by simpa using hp⟩
  -- `λ > 1`
  have hl1 : 1 < lam := by
    obtain ⟨q, hq, hqx⟩ : ∃ q, q ≠ p ∧ q ≠ x := by
      have hlt : ({p, x} : Finset V).card < (univ : Finset V).card := by
        have := Finset.card_le_two (a := p) (b := x)
        rw [Finset.card_univ]; omega
      obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [mem_insert, mem_singleton] at hq
      push Not at hq
      exact ⟨q, hq.1, hq.2⟩
    by_contra hc
    have hle : lam ≤ 1 := not_lt.1 hc
    have hvp : 1 ≤ v p := by
      by_contra hcc
      have : lam * v p < 1 := by
        have := mul_le_mul_of_nonneg_right hle (hv0 p)
        linarith [not_le.1 hcc]
      linarith
    by_cases hqK : q ∈ K
    · have hge : 1 + v q ≤ ∑ i ∈ K, v i := by
        have hsub : ({x, q} : Finset V) ⊆ K := by
          intro j hj
          rw [mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact h.1
          · exact hqK
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := v) hsub (fun i _ _ => hv0 i)
        rw [Finset.sum_pair hqx.symm, hvx] at this
        exact this
      have hge2 : v p ≤ ∑ i ∈ Kᶜ, v i :=
        Finset.single_le_sum (f := v) (fun i _ => hv0 i) (by simpa using hp)
      have hq2 := h2 q hqK hqx
      have hvq : v q = 0 := le_antisymm (by linarith) (hv0 q)
      rw [hvq, mul_zero] at hq2
      linarith
    · have hge2 : v p + v q ≤ ∑ i ∈ Kᶜ, v i := by
        have hsub : ({p, q} : Finset V) ⊆ Kᶜ := by
          intro j hj
          rw [mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl
          · simpa using hp
          · simpa using hqK
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := v) hsub (fun i _ _ => hv0 i)
        rwa [Finset.sum_pair hq.symm] at this
      have := hpos q hqK
      linarith
  intro u hu
  by_cases huK : u ∈ K
  · have hu2 := h2 u huK hu
    constructor
    · by_contra hc
      have : (lam+1) * 1 ≤ (lam+1) * v u := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by linarith)
      linarith
    · by_contra hc
      have h0 : v u = 0 := le_antisymm (not_lt.1 hc) (hv0 u)
      rw [h0, mul_zero] at hu2; linarith
  · refine ⟨?_, hpos u huK⟩
    have hu3 := h3 u huK
    by_contra hc
    have : lam * 1 ≤ lam * v u := mul_le_mul_of_nonneg_left (not_lt.1 hc) hlam0
    linarith

/-- The weights of the comparison graph are those of `G` up to scaling, and equality in the
comparison step forces `G` to be the comparison graph. -/
theorem eq_thr_of_irr_eq [Nonempty V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {v : V → ℝ} (hv0 : ∀ u, 0 ≤ v u) (hpos : 0 < ∑ u, v u ^ 2)
    (hv : ∀ u, ∑ w, adj G u w * v w = lam1 G * v u) {x : V} (hx : ∀ u, v u ≤ v x) {K : Finset V}
    (hP : IsPine (thr v x ((∑ z, v z ^ 2) / Fintype.card V)) x K) {q : V} (hq : q ∉ K)
    (heq : irr G = irr (thr v x ((∑ z, v z ^ 2) / Fintype.card V))) :
    G = thr v x ((∑ z, v z ^ 2) / Fintype.card V) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (∑ z, v z ^ 2) / (Fintype.card V : ℝ) := ⟨_, rfl⟩
  rw [← hμ] at hP heq ⊢
  obtain ⟨H, hH⟩ : ∃ H, H = thr v x μ := ⟨_, rfl⟩
  have hvx : 0 < v x := by
    by_contra hc
    have : ∑ u, v u ^ 2 = 0 := Finset.sum_eq_zero fun u _ => by
      have : v u = 0 := le_antisymm ((hx u).trans (not_lt.1 hc)) (hv0 u)
      rw [this]; norm_num
    linarith
  obtain ⟨p, hp⟩ := exists_parent hG x
  -- the chain of inequalities is tight
  have c1 := phi_eq_irr G v hv
  have c2 := phi_le_irr (thr v x μ) v
  have c3 := thr_sum_ge hG hv0 hx μ
  rw [← hμ] at c1 c2
  have c4 : ∑ u, ∑ w, adj (thr v x μ) u w * (v u * v w - μ) = irr (thr v x μ) * ∑ z, v z ^ 2 := by
    apply le_antisymm c2
    rw [← heq, ← c1]; exact c3
  have hvH : ∀ u, ∑ w, adj (thr v x μ) u w * v w = lam1 (thr v x μ) * v u :=
    eigen_of_phi_eq (thr v x μ) v (by rw [← hμ]; exact c4)
  have tight : ∀ u w, adj G u w * (v u * v w - μ) = bd v x μ p u w := by
    have hsum : ∑ u, ∑ w, adj G u w * (v u * v w - μ) = ∑ u, ∑ w, bd v x μ p u w := by
      rw [bd_sum, c4, c1, heq]
    have hle := fun u w => bd_ge hv0 hx μ hp u w
    have h1 := (Finset.sum_eq_sum_iff_of_le
      (fun u _ => Finset.sum_le_sum fun w _ => hle u w)).1 hsum
    intro u w
    exact (Finset.sum_eq_sum_iff_of_le (fun w _ => hle u w)).1 (h1 u (mem_univ u)) w (mem_univ w)
  -- strict domination of `x`
  have hstrict : ∀ u, u ≠ x → v u < v x ∧ 0 < v u := by
    intro u hu
    have := hP.lt_one hcard hq (v := fun u => v u / v x) (lam := lam1 (thr v x μ))
      (fun u => div_nonneg (hv0 u) hvx.le) (div_self hvx.ne') (fun u => by
        have : ∑ w, adj (thr v x μ) u w * (v w / v x) = (∑ w, adj (thr v x μ) u w * v w) / v x := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun w _ => by ring
        rw [this, hvH u]; ring) u hu
    refine ⟨?_, ?_⟩
    · have h1 := this.1
      rwa [div_lt_one hvx] at h1
    · exact (div_pos_iff_of_pos_right hvx).1 this.2
  -- all parents are `x`
  have hpar : ∀ u, u ≠ x → p u = x := by
    intro u hu
    by_contra hne
    have h1 := tight u (p u)
    rw [adj_one (hp u hu).1, one_mul] at h1
    have h2 : 0 ≤ (if p u ≠ x ∧ p (p u) = u then v (p u) * v x - μ else 0) := by
      rw [ite_eq_right]
      rintro ⟨ha, hb⟩
      have d1 := (hp u hu).2
      have d2 := (hp (p u) ha).2
      rw [hb] at d2
      omega
    have h3 : 0 ≤ (if u ≠ x ∧ p u ≠ x ∧ u ≠ p u then max 0 (v u * v (p u) - μ) else 0) := by
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    unfold bd at h1
    rw [ite_eq_left ⟨hu, rfl⟩] at h1
    have h4 := mul_lt_mul_of_pos_left (hstrict (p u) hne).1 (hstrict u hu).2
    linarith
  have hdom : ∀ u, u ≠ x → G.Adj u x := fun u hu => by
    have := (hp u hu).1
    rwa [hpar u hu] at this
  -- off `x`, the adjacency of `G` is determined up to ties
  have hoff : ∀ u w, u ≠ x → w ≠ x → u ≠ w →
      adj G u w * (v u * v w - μ) = max 0 (v u * v w - μ) := by
    intro u w hu hw hne
    rw [tight u w]
    unfold bd
    rw [ite_eq_right (fun h => hw (by rw [← h.2, hpar u hu])),
      ite_eq_right (fun h => hu (by rw [← h.2, hpar w hw])), ite_eq_left ⟨hu, hw, hne⟩]
    ring
  have hle : ∀ u w, adj G u w ≤ adj (thr v x μ) u w := by
    intro u w
    by_cases ha : G.Adj u w
    · have hT : (thr v x μ).Adj u w := by
        rw [thr_adj]
        refine ⟨ha.ne, ?_⟩
        by_cases hu : u = x
        · exact Or.inl hu
        by_cases hw : w = x
        · exact Or.inr (Or.inl hw)
        refine Or.inr (Or.inr ?_)
        have := hoff u w hu hw ha.ne
        rw [adj_one ha, one_mul] at this
        have h0 := le_max_left 0 (v u * v w - μ)
        linarith
      rw [adj_one ha, adj_one hT]
    · rw [adj_zero ha]; exact adj_nonneg _ _ _
  -- the pendant vertex `q` pins down `λ₁`
  have hqx : q ≠ x := by rintro rfl; exact hq hP.1
  have hlam : lam1 G = lam1 (thr v x μ) := by
    have h1 : ∀ w, adj G q w = adj (thr v x μ) q w := by
      intro w
      by_cases hw : w = x
      · subst hw
        rw [adj_one (hdom q hqx), adj_one (hP.dom q hqx).symm]
      · apply le_antisymm (hle q w)
        rw [hP.adj_out hq w hw]; exact adj_nonneg _ _ _
    have h2 := hv q
    rw [Finset.sum_congr rfl fun w _ => by rw [h1 w], hvH q] at h2
    exact (mul_right_cancel₀ (hstrict q hqx).2.ne' h2).symm
  have hadj : ∀ u w, adj G u w = adj (thr v x μ) u w := by
    intro u
    have h1 : ∑ w, adj G u w * v w = ∑ w, adj (thr v x μ) u w * v w := by
      rw [hv u, hvH u, hlam]
    have h2 := (Finset.sum_eq_sum_iff_of_le
      (fun w _ => mul_le_mul_of_nonneg_right (hle u w) (hv0 w))).1 h1
    intro w
    have hvw : 0 < v w := by
      by_cases hw : w = x
      · rw [hw]; exact hvx
      · exact (hstrict w hw).2
    exact mul_right_cancel₀ hvw.ne' (h2 w (mem_univ w))
  ext u w
  constructor
  · intro ha
    by_contra hc
    have := hadj u w
    rw [adj_one ha, adj_zero hc] at this
    norm_num at this
  · intro ha
    by_contra hc
    have := hadj u w
    rw [adj_one ha, adj_zero hc] at this
    norm_num at this

/-! ### Step 6: the concrete pineapple graphs, isomorphism, and the main theorems -/

/-- The pineapple graph on `n` vertices with clique size `k`: vertices `0, …, k-1` form a clique and
each of the remaining `n-k` vertices is joined to vertex `0` only. -/
def pineapple (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ (i.val < k ∧ j.val < k))
  symm := ⟨fun i j h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem pineapple_isPine {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsPine (pineapple n k) ⟨0, by omega⟩ (univ.filter fun i : Fin n => i.val < k) ∧
      (univ.filter fun i : Fin n => i.val < k).card = k := by
  refine ⟨⟨by simp; omega, fun i j => ?_⟩, ?_⟩
  · simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, pineapple, ne_eq]
  · rw [Fin.card_filter_val_lt]
    omega

theorem IsPine.connected {G : SimpleGraph V} {x : V} {K : Finset V} (h : IsPine G x K) :
    G.Connected := by
  have : Nonempty V := ⟨x⟩
  have hr : ∀ u, G.Reachable x u := by
    intro u
    by_cases hu : u = x
    · rw [hu]
    · exact (h.dom u hu).reachable
  exact ⟨fun u w => (hr u).symm.trans (hr w)⟩

theorem IsPine.iso {G H : SimpleGraph V} {x y : V} {K L : Finset V}
    (hG : IsPine G x K) (hH : IsPine H y L) (hc : K.card = L.card) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨e0⟩ : Nonempty ({u // u ∈ K} ≃ {u // u ∈ L}) := ⟨Finset.equivOfCardEq hc⟩
  obtain ⟨e, he⟩ : ∃ e : {u // u ∈ K} ≃ {u // u ∈ L}, e ⟨x, hG.1⟩ = ⟨y, hH.1⟩ :=
    ⟨e0.trans (Equiv.swap (e0 ⟨x, hG.1⟩) ⟨y, hH.1⟩), by simp⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : V ≃ V, φ = e.extendSubtype := ⟨_, rfl⟩
  have hx : φ x = y := by
    rw [hφ, Equiv.extendSubtype_apply_of_mem e x hG.1, he]
  have hmem : ∀ u, φ u ∈ L ↔ u ∈ K := by
    intro u
    by_cases hu : u ∈ K
    · refine ⟨fun _ => hu, fun _ => ?_⟩
      rw [hφ]; exact Equiv.extendSubtype_mem e u hu
    · refine ⟨fun h => ?_, fun h => absurd h hu⟩
      rw [hφ] at h
      exact absurd h (Equiv.extendSubtype_not_mem e u hu)
  have heq : ∀ u, φ u = y ↔ u = x := fun u => by rw [← hx, φ.apply_eq_iff_eq]
  refine ⟨⟨φ, ?_⟩⟩
  intro u w
  rw [hG.2, hH.2, heq, heq, hmem, hmem, ne_eq, ne_eq, φ.apply_eq_iff_eq]

theorem adj_iso {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u w : V) : adj H (e u) (e w) = adj G u w := by
  by_cases h : G.Adj u w
  · rw [adj_one h, adj_one (e.map_adj_iff.2 h)]
  · rw [adj_zero h, adj_zero (fun h' => h (e.map_adj_iff.1 h'))]

theorem irr_le_of_iso [Nonempty V] {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : irr G ≤ irr H := by
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have he : ∀ g : W → ℝ, ∑ u, g (e u) = ∑ w, g w := fun g => e.toEquiv.sum_comp g
  have hlam : lam1 G ≤ lam1 H := by
    obtain ⟨v, hv0, hpos, hv⟩ := exists_perron G
    have h1 := rayleigh_le H (fun w => v (e.symm w))
    have hq := quad_perron G v hv
    have a1 : ∑ w, v (e.symm w) ^ 2 = ∑ u, v u ^ 2 := by
      rw [← he]; simp
    have a2 : ∑ u, ∑ w, adj H u w * (v (e.symm u) * v (e.symm w))
        = ∑ u, ∑ w, adj G u w * (v u * v w) := by
      rw [← he]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← he]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [adj_iso e]; simp
    rw [a1, a2, hq] at h1
    exact le_of_mul_le_mul_right h1 hpos
  have havg : avgDegree G = avgDegree H := by
    rw [avgDegree_eq, avgDegree_eq, hc]
    congr 1
    rw [← he]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← he]
    exact Finset.sum_congr rfl fun w _ => (adj_iso e u w).symm
  rw [irr, irr, havg]
  linarith

theorem irr_iso [Nonempty V] {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : irr G = irr H :=
  le_antisymm (irr_le_of_iso e) (irr_le_of_iso e.symm)

theorem thr_dom (v : V → ℝ) (x : V) (μ : ℝ) (u : V) (hu : u ≠ x) : (thr v x μ).Adj x u :=
  (thr_adj v x μ x u).2 ⟨hu.symm, Or.inl rfl⟩

theorem thr_connected (v : V → ℝ) (x : V) (μ : ℝ) : (thr v x μ).Connected := by
  have : Nonempty V := ⟨x⟩
  have hr : ∀ u, (thr v x μ).Reachable x u := by
    intro u
    by_cases hu : u = x
    · rw [hu]
    · exact (thr_dom v x μ u hu).reachable
  exact ⟨fun u w => (hr u).symm.trans (hr w)⟩

/-- Every connected graph is dominated by a pineapple or a near-pineapple, with rigidity. -/
theorem comparison [Nonempty V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ (H : SimpleGraph V) (x : V), H.Connected ∧ irr G ≤ irr H ∧
      ((∃ K, IsPine H x K ∧ ((∃ q, q ∉ K) → 3 ≤ Fintype.card V → irr G = irr H → G = H)) ∨
        ∃ C w, Near H x C w) := by
  obtain ⟨v, hv0, hpos, hv⟩ := exists_perron G
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (univ : Finset V) v univ_nonempty
  have hx' : ∀ u, v u ≤ v x := fun u => hx u (mem_univ u)
  refine ⟨thr v x ((∑ z, v z ^ 2) / Fintype.card V), x, thr_connected _ _ _, ?_, ?_⟩
  · have h1 := phi_eq_irr G v hv
    have h2 := phi_le_irr (thr v x ((∑ z, v z ^ 2) / Fintype.card V)) v
    have h3 := thr_sum_ge hG hv0 hx' ((∑ z, v z ^ 2) / Fintype.card V)
    rw [h1] at h3
    exact le_of_mul_le_mul_right (h3.trans h2) hpos
  · rcases thr_cases hv0 x ((∑ z, v z ^ 2) / Fintype.card V) with ⟨K, hK⟩ | hN
    · left
      exact ⟨K, hK, fun ⟨q, hq⟩ h3 heq => eq_thr_of_irr_eq hG h3 hv0 hpos hv hx' hK hq heq⟩
    · exact Or.inr hN

theorem half_ceil (n : ℕ) : ⌈(n:ℝ)/2⌉₊ = (n+1)/2 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have h : n ≤ 2 * ((n+1)/2) := by omega
    have h' : (n:ℝ) ≤ 2 * (((n+1)/2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · have h1 := Nat.le_ceil ((n:ℝ)/2)
    have h2 : (n:ℝ) ≤ 2 * (⌈(n:ℝ)/2⌉₊ : ℝ) := by linarith
    have h3 : n ≤ 2 * ⌈(n:ℝ)/2⌉₊ := by exact_mod_cast h2
    omega

theorem pineapple_root {n f : ℕ} (hf : f + 1 ≤ n) :
    ∃ s : ℝ, 0 ≤ s ∧ lam1 (pineapple n (f+1)) = f + s ∧
      ((f:ℝ)+s)*(f+s+1)*s = ((n:ℝ)-1-f)*(1+s) ∧
      (n : ℝ) * irr (pineapple n (f+1))
        = (n:ℝ)^2/4 - 3*(n:ℝ)/2 + 9/4 + ((n:ℝ)*s - ((n:ℝ)/2-f+1/2)^2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hP, hc⟩ := pineapple_isPine (n := n) (k := f+1) (by omega) hf
  have := hP.root hc
  rwa [Fintype.card_fin] at this

theorem pineapple_connected {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : (pineapple n k).Connected :=
  (pineapple_isPine hk hkn).1.connected

theorem pos_of_root {f N s : ℝ} (hs : 0 ≤ s) (hN : 0 < N)
    (h : (f+s)*(f+s+1)*s = N*(1+s)) : 0 < s := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0] at h; norm_num at h; exact absurd h.symm hN.ne'
  · exact h0

/-- **Conjecture 3 (Aouchiche et al. 2008), for every `n ≥ 10`.** Among connected graphs on `n ≥ 10`
vertices, the spectral radius minus the average degree is maximised by the pineapple graph with
clique size `⌈n/2⌉ + 1`, and only by graphs isomorphic to it. -/
theorem pineapple_conjecture (n : ℕ) (hn : 10 ≤ n) :
    (pineapple n (⌈(n:ℝ)/2⌉₊ + 1)).Connected ∧
    ∀ G : SimpleGraph (Fin n), G.Connected →
      irr G ≤ irr (pineapple n (⌈(n:ℝ)/2⌉₊ + 1)) ∧
      (irr G = irr (pineapple n (⌈(n:ℝ)/2⌉₊ + 1)) ↔
        Nonempty (G ≃g pineapple n (⌈(n:ℝ)/2⌉₊ + 1))) := by
  rw [half_ceil]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hg : (n+1)/2 + 1 ≤ n := by omega
  have hg2 : (n+1)/2 + 2 ≤ n := by omega
  obtain ⟨t, ht0, _, ht, hti⟩ := pineapple_root hg
  have hN : (0:ℝ) < (n:ℝ) - 1 - ((n+1)/2 : ℕ) := by
    have : (((n+1)/2 : ℕ):ℝ) + 2 ≤ n := by exact_mod_cast hg2
    linarith
  have htp := pos_of_root ht0 hN ht
  have href := pine_ref n hn t htp ht
  obtain ⟨hP, hPc⟩ := pineapple_isPine (n := n) (k := (n+1)/2+1) (by omega) hg
  refine ⟨hP.connected, fun G hG => ?_⟩
  obtain ⟨H, x, _, hGH, hcase⟩ := comparison hG
  have strict : ∀ {a b : ℝ}, (n:ℝ) * a < n * b → a < b := fun h => lt_of_mul_lt_mul_left h hn0.le
  have main : irr G ≤ irr (pineapple n ((n+1)/2 + 1)) ∧
      (irr G = irr (pineapple n ((n+1)/2 + 1)) → Nonempty (G ≃g pineapple n ((n+1)/2 + 1))) := by
    rcases hcase with ⟨K, hK, hrig⟩ | ⟨C, w, hNear⟩
    · obtain ⟨f, hf⟩ : ∃ f, K.card = f + 1 := ⟨K.card - 1, by
        have := Finset.card_pos.2 ⟨x, hK.1⟩; omega⟩
      have hKn : f + 1 ≤ n := by
        have := Finset.card_le_univ K
        rw [Fintype.card_fin, hf] at this; exact this
      by_cases hfg : f = (n+1)/2
      · have hHP : irr H = irr (pineapple n ((n+1)/2 + 1)) :=
          hK.irr_eq hP (by rw [hf, hPc, hfg])
        refine ⟨hHP ▸ hGH, fun heq => ?_⟩
        have hq : ∃ q, q ∉ K := by
          have : K.card < (univ : Finset (Fin n)).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card this
          exact ⟨q, hq⟩
        have hGH' := hrig hq (by rw [Fintype.card_fin]; omega) (heq.trans hHP.symm)
        rw [hGH']
        exact hK.iso hP (by rw [hf, hPc, hfg])
      · obtain ⟨s, hs0, _, hs, hsi⟩ := hK.root hf
        rw [Fintype.card_fin] at hs hsi
        have hlt := pine_cmp n f hn hKn hfg s t hs0 htp hs ht
        have : irr H < irr (pineapple n ((n+1)/2 + 1)) := strict (by rw [hsi, hti]; linarith)
        exact ⟨(hGH.trans_lt this).le, fun heq => absurd heq (hGH.trans_lt this).ne⟩
    · have hb := (near_bound hNear).1
      rw [Fintype.card_fin] at hb
      have : irr H < irr (pineapple n ((n+1)/2 + 1)) := strict (by rw [hti]; linarith)
      exact ⟨(hGH.trans_lt this).le, fun heq => absurd heq (hGH.trans_lt this).ne⟩
  exact ⟨main.1, main.2, fun ⟨e⟩ => irr_iso e⟩

/-! ### Step 7: every order `n ≥ 1` -/

/-- For `4 ≤ n ≤ 9` some pineapple already beats every near-pineapple. -/
theorem small_ref (n : ℕ) (h3 : 4 ≤ n) (h9 : n ≤ 9) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ (n = 4 → 9/10 ≤ (n:ℝ) * irr (pineapple n k)) ∧
      (n ≠ 4 → (n:ℝ)^2/4 - 3*(n:ℝ)/2 + 16/5 ≤ (n:ℝ) * irr (pineapple n k)) := by
  -- the star (`f = 0`) for `n ≤ 7`, clique size five (`f = 4`) for `n = 8, 9`
  by_cases h7 : n ≤ 7
  · obtain ⟨s, hs0, _, hs, hsi⟩ := pineapple_root (n := n) (f := 0) (by omega)
    have hN : (0:ℝ) < (n:ℝ) - 1 - (0:ℕ) := by
      have : (4:ℝ) ≤ n := by exact_mod_cast h3
      push_cast; linarith
    have hsp := pos_of_root hs0 hN hs
    refine ⟨0+1, le_rfl, by omega, ?_, ?_⟩
    · rintro rfl
      have hr := root_ge (r := 69/40) (by norm_num) hsp (by norm_num) hs (by norm_num)
      rw [hsi]; push_cast; linarith
    · intro h4
      rw [hsi]
      have : n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl
      · have hr := root_ge (r := 199/100) (by norm_num) hsp (by norm_num) hs (by norm_num)
        push_cast; linarith
      · have hr := root_ge (r := 11/5) (by norm_num) hsp (by norm_num) hs (by norm_num)
        push_cast; linarith
      · have hr := root_ge (r := 243/100) (by norm_num) hsp (by norm_num) hs (by norm_num)
        push_cast; linarith
  · obtain ⟨s, hs0, _, hs, hsi⟩ := pineapple_root (n := n) (f := 4) (by omega)
    have hN : (0:ℝ) < (n:ℝ) - 1 - (4:ℕ) := by
      have : (8:ℝ) ≤ n := by exact_mod_cast (by omega : 8 ≤ n)
      push_cast; linarith
    have hsp := pos_of_root hs0 hN hs
    refine ⟨4+1, by omega, by omega, fun h => by omega, fun _ => ?_⟩
    rw [hsi]
    have : n = 8 ∨ n = 9 := by omega
    rcases this with rfl | rfl
    · have hr := root_ge (r := 3/20) (by norm_num) hsp (by norm_num) hs (by norm_num)
      push_cast; linarith
    · have hr := root_ge (r := 11/50) (by norm_num) hsp (by norm_num) hs (by norm_num)
      push_cast; linarith

/-- **Conjecture 3 as printed, for every order.** Every connected graph on `n ≥ 1` vertices that
maximises the spectral radius minus the average degree among connected graphs on `n` vertices is a
pineapple graph. -/
theorem maximizer_is_pineapple (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hmax : ∀ H : SimpleGraph (Fin n), H.Connected → irr H ≤ irr G) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ Nonempty (G ≃g pineapple n k) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases h10 : 10 ≤ n
  · obtain ⟨hc, h⟩ := pineapple_conjecture n h10
    obtain ⟨h1, h2⟩ := h G hG
    refine ⟨_, ?_, ?_, h2.1 (le_antisymm h1 (hmax _ hc))⟩
    · omega
    · rw [half_ceil]; omega
  by_cases h2 : n ≤ 2
  · -- a connected graph on at most two vertices is complete
    have hP : IsPine G ⟨0, by omega⟩ univ := by
      refine ⟨mem_univ _, fun u w => ⟨fun h => ⟨h.ne, Or.inr (Or.inr ⟨mem_univ _, mem_univ _⟩)⟩, ?_⟩⟩
      rintro ⟨hne, _⟩
      obtain ⟨p, hp⟩ := exists_parent hG w
      have h1 := (hp u hne).1
      have h2' : p u = w := by
        by_contra hc
        have h3 := h1.ne
        have a1 := u.isLt
        have a2 := w.isLt
        have a3 := (p u).isLt
        have b1 : u.val ≠ w.val := fun h => hne (Fin.ext h)
        have b2 : (p u).val ≠ w.val := fun h => hc (Fin.ext h)
        have b3 : u.val ≠ (p u).val := fun h => h3 (Fin.ext h)
        omega
      rwa [h2'] at h1
    obtain ⟨hQ, hQc⟩ := pineapple_isPine (n := n) (k := n) hn le_rfl
    exact ⟨n, hn, le_rfl, hP.iso hQ (by rw [hQc, Finset.card_univ, Fintype.card_fin])⟩
  obtain ⟨H, x, hH, hGH, hcase⟩ := comparison hG
  have heq : irr G = irr H := le_antisymm hGH (hmax H hH)
  rcases hcase with ⟨K, hK, hrig⟩ | ⟨C, w, hNear⟩
  · obtain ⟨f, hf⟩ : ∃ f, K.card = f + 1 := ⟨K.card - 1, by
      have := Finset.card_pos.2 ⟨x, hK.1⟩; omega⟩
    have hKn : f + 1 ≤ n := by
      have := Finset.card_le_univ K
      rw [Fintype.card_fin, hf] at this; exact this
    by_cases hq : ∃ q, q ∉ K
    · have hGH' := hrig hq (by rw [Fintype.card_fin]; omega) heq
      obtain ⟨hQ, hQc⟩ := pineapple_isPine (n := n) (k := f+1) (by omega) hKn
      refine ⟨f+1, by omega, hKn, ?_⟩
      rw [hGH']
      exact hK.iso hQ (by rw [hQc, hf])
    · -- `H` complete: `irr H = 0`, but the star has positive `irr`
      exfalso
      push Not at hq
      have hfn : f + 1 = n := by
        have h1 : K = univ := Finset.eq_univ_iff_forall.2 hq
        rw [h1, Finset.card_univ, Fintype.card_fin] at hf
        exact hf.symm
      obtain ⟨s, hs0, _, hs, hsi⟩ := hK.root hf
      rw [Fintype.card_fin] at hs hsi
      have hfn' : (n:ℝ) = f + 1 := by exact_mod_cast hfn.symm
      have hf1 : (2:ℝ) ≤ f := by exact_mod_cast (by omega : 2 ≤ f)
      have hs00 : s = 0 := by
        have e0 : ((n:ℝ) - 1 - f) = 0 := by rw [hfn']; ring
        rw [e0, zero_mul] at hs
        have hp : 0 < ((f:ℝ)+s)*(f+s+1) := by positivity
        exact (mul_eq_zero.1 hs).resolve_left hp.ne'
      have hH0 : (n:ℝ) * irr H = 0 := by
        rw [hsi, hs00, hfn']; ring
      obtain ⟨t, ht0, _, ht, hti⟩ := pineapple_root (n := n) (f := 0) (by omega)
      have hstar := hmax (pineapple n (0+1)) (pineapple_connected (by omega) (by omega))
      rw [heq] at hstar
      have h1 := mul_le_mul_of_nonneg_left hstar hn0.le
      rw [hH0, hti, hfn'] at h1
      rw [hfn'] at ht
      push_cast at h1 ht
      have htp : 0 < t := pos_of_root (f := 0) (N := f) ht0 (by linarith) (by linarith)
      have ht2 : t * t = f := by
        have : (t*t) * (1+t) = f * (1+t) := by linarith
        exact mul_right_cancel₀ (by linarith : (1+t) ≠ 0) this
      -- (t² + 1) t ≤ 2 t², so (t-1)² ≤ 0, so f = 1
      have h4 : (t*t+1)*t ≤ 2*(t*t) := by rw [ht2]; linarith
      have h5 : t*(t-1)^2 ≤ 0 := by linarith
      have h6 : (t-1)^2 ≤ 0 := by
        by_contra hc
        have := mul_pos htp (not_le.1 hc)
        linarith
      have h7 : t = 1 := by
        have : (t-1)^2 = 0 := le_antisymm h6 (sq_nonneg _)
        have := pow_eq_zero_iff (two_ne_zero) |>.1 this
        linarith
      rw [h7] at ht2
      linarith
  · exfalso
    obtain ⟨hb, h4, hb4⟩ := near_bound hNear
    rw [Fintype.card_fin] at hb h4 hb4
    obtain ⟨k, hk1, hkn, hr4, hr⟩ := small_ref n h4 (by omega)
    have hle := hmax (pineapple n k) (pineapple_connected hk1 hkn)
    rw [heq] at hle
    have h1 := mul_le_mul_of_nonneg_left hle hn0.le
    by_cases hn4 : n = 4
    · have a1 := hr4 hn4
      have a2 := hb4 hn4
      linarith
    · have a1 := hr hn4
      linarith

/-- The statement of Tait and Tobin (Theorem 21: "For sufficiently large `n`, `G` is a pineapple
graph") with "sufficiently large" replaced by `n ≥ 10` and the clique size made explicit. -/
theorem theorem21_effective (n : ℕ) (hn : 10 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hmax : ∀ H : SimpleGraph (Fin n), H.Connected → irr H ≤ irr G) :
    Nonempty (G ≃g pineapple n (⌈(n:ℝ)/2⌉₊ + 1)) := by
  obtain ⟨hc, h⟩ := pineapple_conjecture n hn
  obtain ⟨h1, h2⟩ := h G hG
  exact h2.1 (le_antisymm h1 (hmax _ hc))

/-! ### Faithfulness and non-vacuity checks -/

/-- `λ₁` is the spectral radius: every eigenvalue has absolute value at most `λ₁`. -/
theorem abs_le_lam1 [Nonempty V] (G : SimpleGraph V) {ν : ℝ} (hν : ν ∈ spectrum ℝ (adj G)) :
    |ν| ≤ lam1 G := by
  rw [spectrum_eq] at hν
  obtain ⟨i, rfl⟩ := hν
  obtain ⟨z, hz⟩ : ∃ z : V → ℝ, z = ⇑((adj_isHermitian G).eigenvectorBasis i) := ⟨_, rfl⟩
  have hzA : adj G *ᵥ z = (adj_isHermitian G).eigenvalues i • z := by
    rw [hz, (adj_isHermitian G).mulVec_eigenvectorBasis i]
  have hz0 : 0 < ∑ u, z u ^ 2 := by
    have h1 : ‖(adj_isHermitian G).eigenvectorBasis i‖ = 1 :=
      (adj_isHermitian G).eigenvectorBasis.orthonormal.1 i
    have h2 : ‖(adj_isHermitian G).eigenvectorBasis i‖ ^ 2 = ∑ u, z u ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hz]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [← h2, h1]; norm_num
  have hb : ∀ u, |(adj_isHermitian G).eigenvalues i| * |z u| ≤ ∑ w, adj G u w * |z w| := by
    intro u
    have h1 := congrFun hzA u
    have h2 : (adj G *ᵥ z) u = ∑ w, adj G u w * z w := rfl
    rw [h2, Pi.smul_apply, smul_eq_mul] at h1
    rw [← abs_mul, ← h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [abs_mul, abs_of_nonneg (adj_nonneg G u w)]
  have h3 := rayleigh_le G (fun u => |z u|)
  have hsq : ∑ u, |z u| ^ 2 = ∑ u, z u ^ 2 := by simp only [sq_abs]
  rw [hsq] at h3
  have h4 : |(adj_isHermitian G).eigenvalues i| * ∑ u, z u ^ 2
      ≤ ∑ u, ∑ w, adj G u w * (|z u| * |z w|) := by
    rw [← hsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have h5 := mul_le_mul_of_nonneg_right (hb u) (abs_nonneg (z u))
    have h6 : (∑ w, adj G u w * |z w|) * |z u| = ∑ w, adj G u w * (|z u| * |z w|) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [h6] at h5
    calc _ = |(adj_isHermitian G).eigenvalues i| * |z u| * |z u| := by ring
      _ ≤ _ := h5
  exact le_of_mul_le_mul_right (h4.trans h3) hz0

/-- The hypothesis of `maximizer_is_pineapple` is satisfiable for every `n ≥ 1`. -/
theorem exists_maximizer (n : ℕ) (hn : 1 ≤ n) : ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∀ H : SimpleGraph (Fin n), H.Connected → irr H ≤ irr G := by
  classical
  obtain ⟨G, hG, hmax⟩ := Set.exists_max_image {G : SimpleGraph (Fin n) | G.Connected} irr
    (Set.toFinite _) ⟨pineapple n 1, pineapple_connected le_rfl hn⟩
  exact ⟨G, hG, hmax⟩

/-- The structure `Near` is inhabited: `K₄` minus an edge. -/
theorem near_example : Near (pineapple 4 3 ⊔ SimpleGraph.fromEdgeSet {s(1, 3)}) 0 {0, 1, 2} 3 where
  hx := by decide
  dom := by simp [pineapple]; decide
  clique := by simp [pineapple]
  indep := by
    intro u hu u' hu'
    fin_cases u <;> fin_cases u' <;> simp_all
  hw := by decide
  nested := by
    intro u hu j hj
    fin_cases u <;> simp_all
  missing := ⟨2, by decide, by simp [pineapple]⟩
  second := ⟨1, by decide, by simp [pineapple]⟩

end PineappleConjecture
