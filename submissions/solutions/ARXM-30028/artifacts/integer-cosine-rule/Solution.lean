import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace LatticeCosine

abbrev Point := ℤ × ℤ

def length (v : Point) : ℕ := Int.gcd v.1 v.2

def scale (n : ℕ) (v : Point) : Point := (n * v.1, n * v.2)

def diff (v u : Point) : Point := (v.1 - u.1, v.2 - u.2)

def det (u v : Point) : ℤ := u.1 * v.2 - u.2 * v.1

structure LatticeMap where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def LatticeMap.apply (M : LatticeMap) (v : Point) : Point :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

def LatticeMap.det (M : LatticeMap) : ℤ := M.a * M.d - M.b * M.c

private theorem length_dvd_apply (M : LatticeMap) (v : Point) :
    length v ∣ length (M.apply v) := by
  apply Int.dvd_gcd
  · exact Int.dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
  · exact Int.dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)

theorem length_apply (M : LatticeMap) (hM : M.det = 1 ∨ M.det = -1)
    (v : Point) : length (M.apply v) = length v := by
  have hdet : M.det * M.det = 1 := by rcases hM with h | h <;> rw [h] <;> decide
  let N : LatticeMap := ⟨M.det * M.d, -(M.det * M.b), -(M.det * M.c), M.det * M.a⟩
  have hInv : N.apply (M.apply v) = v := by
    have hx : (N.apply (M.apply v)).1 = (M.det * M.det) * v.1 := by
      dsimp [N, LatticeMap.apply, LatticeMap.det]
      ring
    have hy : (N.apply (M.apply v)).2 = (M.det * M.det) * v.2 := by
      dsimp [N, LatticeMap.apply, LatticeMap.det]
      ring
    exact Prod.ext (by simpa [hdet] using hx) (by simpa [hdet] using hy)
  have hReverse := length_dvd_apply N (M.apply v)
  rw [hInv] at hReverse
  exact Nat.dvd_antisymm hReverse (length_dvd_apply M v)

theorem length_scale (n : ℕ) (v : Point) : length (scale n v) = n * length v := by
  simp [length, scale, Int.gcd_mul_left]

/-- The source's ordered primitive rays in integer coordinates with determinant ±1.
The residue is zero when the sine is one. The source's cosine is then one. -/
def NormalAngle (u v : Point) (s r : ℤ) : Prop :=
  0 < s ∧ 0 ≤ r ∧ r < s ∧
    ∃ M : LatticeMap, (M.det = 1 ∨ M.det = -1) ∧
      M.apply u = (1, 0) ∧ M.apply v = (r, s)

def cosine (s r : ℤ) : ℤ := if s = 1 then 1 else r

theorem normal_angle_exists (u v : Point) (hu : length u = 1) (hn : det u v ≠ 0) :
    ∃ s r : ℤ, NormalAngle u v s r := by
  let p := Int.gcdA u.1 u.2
  let q := Int.gcdB u.1 u.2
  have hBezout : u.1 * p + u.2 * q = 1 := by
    have h := Int.gcd_eq_gcd_ab u.1 u.2
    change (length u : ℤ) = u.1 * p + u.2 * q at h
    simpa [hu] using h.symm
  let k : ℤ := if det u v < 0 then -1 else 1
  let s := k * det u v
  have hs : 0 < s := by
    dsimp [s, k]
    split <;> rename_i h <;> simp <;> omega
  let x := p * v.1 + q * v.2
  let t := x / s
  let r := x % s
  refine ⟨s, r, hs, Int.emod_nonneg _ (ne_of_gt hs), Int.emod_lt_of_pos _ hs, ?_⟩
  let M : LatticeMap := ⟨p + t * k * u.2, q - t * k * u.1, -(k * u.2), k * u.1⟩
  have hdet : M.det = k * (u.1 * p + u.2 * q) := by
    dsimp [M, LatticeMap.det]
    ring
  rw [hBezout, mul_one] at hdet
  have hMu : M.apply u = (1, 0) := by
    apply Prod.ext
    · change (p + t * k * u.2) * u.1 + (q - t * k * u.1) * u.2 = 1
      linear_combination hBezout
    · change -(k * u.2) * u.1 + (k * u.1) * u.2 = 0
      ring
  have hMv : M.apply v = (r, s) := by
    apply Prod.ext
    · change (p + t * k * u.2) * v.1 + (q - t * k * u.1) * v.2 = r
      calc
        _ = x - t * s := by dsimp [x, s, det]; ring
        _ = r := by
          have h := Int.emod_add_mul_ediv x s
          change r + s * t = x at h
          rw [mul_comm t s]
          omega
    · change -(k * u.2) * v.1 + (k * u.1) * v.2 = s
      dsimp [s, det]
      ring
  refine ⟨M, ?_, hMu, hMv⟩
  rw [hdet]
  unfold k
  split <;> simp

theorem normal_angle_coprime {u v : Point} {s r : ℤ} (hv : length v = 1)
    (h : NormalAngle u v s r) : Int.gcd r s = 1 := by
  obtain ⟨_, _, _, M, hM, _, hMv⟩ := h
  simpa [hMv, length] using (length_apply M hM v).trans hv

/-- A cosine rule in the forward direction for arbitrary primitive ray directions. -/
theorem cosine_rule {u v : Point} {s r : ℤ} (h : NormalAngle u v s r) (b c : ℕ) :
    length (diff (scale b v) (scale c u)) =
      Int.gcd ((b : ℤ) * cosine s r - c) ((b : ℤ) * s) := by
  obtain ⟨_, hr, hrs, M, hM, hMu, hMv⟩ := h
  have hMap : M.apply (diff (scale b v) (scale c u)) =
      diff (scale b (M.apply v)) (scale c (M.apply u)) := by
    apply Prod.ext <;> dsimp [LatticeMap.apply, diff, scale] <;> ring
  rw [← length_apply M hM, hMap, hMu, hMv]
  change Int.gcd ((b : ℤ) * r - (c * 1)) ((b : ℤ) * s - c * 0) =
    Int.gcd ((b : ℤ) * cosine s r - c) ((b : ℤ) * s)
  simp only [mul_one, mul_zero, sub_zero]
  by_cases hUnit : s = 1
  · have hr0 : r = 0 := by omega
    subst s
    subst r
    change Int.gcd (0 - (c : ℤ)) (b * 1) = Int.gcd (b * 1 - (c : ℤ)) (b * 1)
    simp [sub_eq_add_neg, add_comm]
  · simp [cosine, hUnit]

private theorem factor_ray (v : Point) (h : 0 < length v) :
    ∃ u : Point, length u = 1 ∧ v = scale (length v) u := by
  obtain ⟨x, y, hPrim, hx, hy⟩ := Int.exists_gcd_one h
  refine ⟨(x, y), hPrim, Prod.ext ?_ ?_⟩
  · simpa [scale, length, mul_comm] using hx
  · simpa [scale, length, mul_comm] using hy

/-- All noncollinear pairs of edge displacements admit the formula. -/
theorem arbitrary_triangle (B C : Point) (hBC : det B C ≠ 0) :
    ∃ u v : Point, ∃ s r : ℤ,
      length u = 1 ∧ length v = 1 ∧
      B = scale (length B) u ∧ C = scale (length C) v ∧
      NormalAngle u v s r ∧
      length (diff C B) =
        Int.gcd ((length C : ℤ) * cosine s r - length B) ((length C : ℤ) * s) := by
  have nonzero_length (w : Point) (hw : w ≠ (0, 0)) : 0 < length w := by
    rw [Nat.pos_iff_ne_zero]
    intro hz
    obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp hz
    exact hw (Prod.ext h1 h2)
  have hb : B ≠ (0, 0) := by intro h; exact hBC (by simp [h, det])
  have hc : C ≠ (0, 0) := by intro h; exact hBC (by simp [h, det])
  obtain ⟨u, hu, hB⟩ := factor_ray B (nonzero_length B hb)
  obtain ⟨v, hv, hC⟩ := factor_ray C (nonzero_length C hc)
  have hscaled : det B C = (length B : ℤ) * (length C : ℤ) * det u v := by
    calc
      det B C = det (scale (length B) u) (scale (length C) v) := congrArg₂ det hB hC
      _ = _ := by dsimp [det, scale]; ring
  have hUV : det u v ≠ 0 := by
    intro hz
    exact hBC (by simp [hscaled, hz])
  obtain ⟨s, r, hNormal⟩ := normal_angle_exists u v hu hUV
  refine ⟨u, v, s, r, hu, hv, hB, hC, hNormal, ?_⟩
  calc
    length (diff C B) =
        length (diff (scale (length C) v) (scale (length B) u)) :=
      congrArg length (congrArg₂ diff hC hB)
    _ = _ := cosine_rule hNormal (length C) (length B)

/-- The order is BC, AC, AB, sine, cosine, with AB the first ray. -/
def Realizable (a b c : ℕ) (s t : ℤ) : Prop :=
  0 < b ∧ 0 < c ∧
    ∃ u v : Point, ∃ r : ℤ,
      length u = 1 ∧ length v = 1 ∧ NormalAngle u v s r ∧
      length (diff (scale b v) (scale c u)) = a ∧ cosine s r = t

/-- An exact characterization of all cosines compatible with three lengths and a sine. -/
theorem realizable_iff (a b c : ℕ) (s t : ℤ) :
    Realizable a b c s t ↔
      0 < b ∧ 0 < c ∧ 0 < s ∧ ∃ r : ℤ,
        0 ≤ r ∧ r < s ∧ Int.gcd r s = 1 ∧ cosine s r = t ∧
          Int.gcd ((b : ℤ) * t - c) ((b : ℤ) * s) = a := by
  constructor
  · rintro ⟨hb, hc, u, v, r, _, hv, hN, hLen, hCos⟩
    refine ⟨hb, hc, hN.1, r, hN.2.1, hN.2.2.1, normal_angle_coprime hv hN, hCos, ?_⟩
    rw [← hCos, ← cosine_rule hN, hLen]
  · rintro ⟨hb, hc, hs, r, hr, hrs, hPrim, hCos, hGcd⟩
    have hN : NormalAngle (1, 0) (r, s) s r :=
      ⟨hs, hr, hrs, ⟨1, 0, 0, 1⟩, Or.inl rfl, by decide, by simp [LatticeMap.apply]⟩
    refine ⟨hb, hc, (1, 0), (r, s), r, by decide, hPrim, hN, ?_, hCos⟩
    rw [cosine_rule hN, hCos, hGcd]

theorem no_cosine_from_lengths_and_sine :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℤ → ℤ, ∀ a b c s t, Realizable a b c s t → f a b c s = t := by
  rintro ⟨f, h⟩
  have h2 : Realizable 1 1 1 5 2 :=
    (realizable_iff ..).mpr ⟨by decide, by decide, by decide, 2,
      by decide, by decide, by decide, by decide, by decide⟩
  have h3 : Realizable 1 1 1 5 3 :=
    (realizable_iff ..).mpr ⟨by decide, by decide, by decide, 3,
      by decide, by decide, by decide, by decide, by decide⟩
  have hf2 := h 1 1 1 5 2 h2
  have hf3 := h 1 1 1 5 3 h3
  omega

/-- With unit side lengths and prime sine p, the cosine can be any of 2,…,p-1. -/
theorem unit_lengths_prime_sine (p : ℕ) (hp : p.Prime) (t : ℤ) :
    Realizable 1 1 1 p t ↔ 2 ≤ t ∧ t < p := by
  have hp2 := hp.two_le
  have hp1 : (p : ℤ) ≠ 1 := by omega
  have hcos (r : ℤ) : cosine p r = r := by simp [cosine, hp1]
  have coprime_of_positive_lt {x : ℤ} (hx : 0 < x) (hxp : x < p) :
      Int.gcd x p = 1 := by
    have hAbs : 0 < x.natAbs ∧ x.natAbs < p := by omega
    have hndvd : ¬ p ∣ x.natAbs := fun h => (Nat.not_le_of_gt hAbs.2) (Nat.le_of_dvd hAbs.1 h)
    simpa [Int.gcd_def, Nat.gcd_comm, Nat.Coprime] using hp.coprime_iff_not_dvd.mpr hndvd
  constructor
  · intro h
    obtain ⟨_, _, _, r, hr, hrp, hPrim, hT, hGcd⟩ := (realizable_iff ..).mp h
    rw [hcos] at hT
    subst t
    have hr0 : r ≠ 0 := by
      rintro rfl
      have : p = 1 := by simpa using hPrim
      omega
    have hr1 : r ≠ 1 := by
      rintro rfl
      have : p = 1 := by simpa using hGcd
      omega
    omega
  · rintro ⟨ht, htp⟩
    refine (realizable_iff ..).mpr ⟨by decide, by decide, by omega, t, by omega, htp,
      coprime_of_positive_lt (by omega) htp, hcos t, ?_⟩
    simpa using coprime_of_positive_lt (x := t - 1) (by omega) (by omega)

end LatticeCosine
