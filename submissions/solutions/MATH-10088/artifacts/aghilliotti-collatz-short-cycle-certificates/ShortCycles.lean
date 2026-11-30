import Mathlib.Tactic

/-!
# Exact arithmetic exclusion of positive Collatz cycles with at most 200 odd steps

The shortcut step combines each odd operation with its first halving.
-/

namespace CollatzShortCycles

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def oddCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => n % 2 + oddCount (step n) t

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < (step^[t]) n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact step_pos ih

private theorem lower_step (n : ℕ) :
    3 ^ (n % 2) * n ≤ 2 * step n ∧ (0 < n % 2 → 3 ^ (n % 2) * n < 2 * step n) := by
  by_cases h : n % 2 = 0
  · simp [step, h]
    omega
  · have h1 : n % 2 = 1 := by omega
    have heq : 2 * step n = 3 * n + 1 := by simp [step, h]; omega
    rw [h1, pow_one, heq]
    omega

private theorem upper_step {m n : ℕ} (hm : m ≤ n) :
    (2 * m ^ (n % 2)) * step n ≤ (3 * m + 1) ^ (n % 2) * n := by
  by_cases h : n % 2 = 0
  · simp [step, h]
    omega
  · have h1 : n % 2 = 1 := by omega
    have hscale : 2 * step n = 3 * n + 1 := by simp [step, h]; omega
    rw [h1, pow_one, pow_one, mul_comm 2 m, mul_assoc, hscale]
    nlinarith

private theorem orbit_lower (t : ℕ) (n : ℕ) (hn : 0 < n) :
    3 ^ oddCount n t * n ≤ 2 ^ t * (step^[t]) n ∧
      (0 < oddCount n t → 3 ^ oddCount n t * n < 2 ^ t * (step^[t]) n) := by
  induction t generalizing n with
  | zero => simp [oddCount]
  | succ t ih =>
      obtain ⟨hleft, hleft_strict⟩ := lower_step n
      obtain ⟨hright, hright_strict⟩ := ih (step n) (step_pos hn)
      rw [oddCount, Function.iterate_succ_apply, pow_add, pow_succ]
      have A : 3 ^ (n % 2) * 3 ^ oddCount (step n) t * n =
          3 ^ oddCount (step n) t * (3 ^ (n % 2) * n) := by ring
      have B : 3 ^ oddCount (step n) t * (2 * step n) =
          2 * (3 ^ oddCount (step n) t * step n) := by ring
      have C : 2 * (2 ^ t * (step^[t]) (step n)) =
          2 ^ t * 2 * (step^[t]) (step n) := by ring
      rw [A, ← C]
      constructor
      · calc
          _ ≤ 3 ^ oddCount (step n) t * (2 * step n) := Nat.mul_le_mul_left _ hleft
          _ = 2 * (3 ^ oddCount (step n) t * step n) := B
          _ ≤ _ := Nat.mul_le_mul_left _ hright
      · intro hsum
        by_cases hodd : 0 < n % 2
        · calc
            _ < 3 ^ oddCount (step n) t * (2 * step n) :=
              Nat.mul_lt_mul_of_pos_left (hleft_strict hodd) (by positivity)
            _ = 2 * (3 ^ oddCount (step n) t * step n) := B
            _ ≤ _ := Nat.mul_le_mul_left _ hright
        · have hrest : 0 < oddCount (step n) t := by omega
          calc
            _ ≤ 3 ^ oddCount (step n) t * (2 * step n) := Nat.mul_le_mul_left _ hleft
            _ = 2 * (3 ^ oddCount (step n) t * step n) := B
            _ < _ := Nat.mul_lt_mul_of_pos_left (hright_strict hrest) (by decide)

private theorem orbit_upper (m t n : ℕ) (hmin : ∀ j, m ≤ (step^[j]) n) :
    2 ^ t * m ^ oddCount n t * (step^[t]) n ≤ (3 * m + 1) ^ oddCount n t * n := by
  induction t generalizing n with
  | zero => simp [oddCount]
  | succ t ih =>
      have hmin' (j : ℕ) : m ≤ (step^[j]) (step n) := by
        simpa only [Function.iterate_succ_apply] using hmin (j + 1)
      have hn : m ≤ n := hmin 0
      have hleft := upper_step hn
      have hright := ih (step n) hmin'
      rw [oddCount, Function.iterate_succ_apply, pow_succ, pow_add, pow_add]
      calc
        _ = (2 * m ^ (n % 2)) * (2 ^ t * m ^ oddCount (step n) t * (step^[t]) (step n)) := by ring
        _ ≤ (2 * m ^ (n % 2)) * ((3 * m + 1) ^ oddCount (step n) t * step n) :=
          Nat.mul_le_mul_left _ hright
        _ = (3 * m + 1) ^ oddCount (step n) t * ((2 * m ^ (n % 2)) * step n) := by ring
        _ ≤ (3 * m + 1) ^ oddCount (step n) t * ((3 * m + 1) ^ (n % 2) * n) :=
          Nat.mul_le_mul_left _ hleft
        _ = _ := by ring

/-- A positive return at the least value in its orbit forces the two integer power bounds. -/
theorem cycle_power_bounds {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hreturn : (step^[p]) m = m) (hmin : ∀ j, m ≤ (step^[j]) m) :
    let k := oddCount m p
    0 < k ∧ 3 ^ k < 2 ^ p ∧ 2 ^ p * m ^ k ≤ (3 * m + 1) ^ k := by
  dsimp
  have hupper := orbit_upper m p m hmin
  rw [hreturn] at hupper
  have hu := Nat.le_of_mul_le_mul_right hupper hm
  have hk : 0 < oddCount m p := by
    by_contra hn
    have hz : oddCount m p = 0 := by omega
    rw [hz, pow_zero, pow_zero, mul_one] at hu
    have htwo : 2 ^ 0 < (2 : ℕ) ^ p := Nat.pow_lt_pow_right (by decide) hp
    change 1 < (2 : ℕ) ^ p at htwo
    omega
  have hl := (orbit_lower p m hm).2 hk
  rw [hreturn] at hl
  exact ⟨hk, Nat.lt_of_mul_lt_mul_right hl, hu⟩

private def heightBound : ℕ := 12825

private def nextTwoPower (k : ℕ) : ℕ := 2 ^ (Nat.log2 (3 ^ k) + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private theorem powerTable :
    (List.range 200).all (fun i =>
      decide ((3 * heightBound + 1) ^ (i + 1) < nextTwoPower (i + 1) * heightBound ^ (i + 1))) = true := by
  decide +kernel

private theorem height_bound {k p m : ℕ} (hk : 0 < k) (hK : k ≤ 200)
    (hl : 3 ^ k < 2 ^ p) (hu : 2 ^ p * m ^ k ≤ (3 * m + 1) ^ k) :
    m < heightBound := by
  by_contra h
  have hm : heightBound ≤ m := by omega
  have hexp : Nat.log2 (3 ^ k) + 1 ≤ p := by
    have hh : (3 ^ k).log2 < p := (Nat.log2_lt (by positivity)).2 hl
    omega
  have hp2 : nextTwoPower k ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hexp
  have hmem : k - 1 ∈ List.range 200 := List.mem_range.mpr (by omega)
  have hchecked := (List.all_eq_true.mp powerTable) (k - 1) hmem
  have hsucc : k - 1 + 1 = k := by omega
  rw [hsucc] at hchecked
  have hc : (3 * heightBound + 1) ^ k < nextTwoPower k * heightBound ^ k :=
    of_decide_eq_true hchecked
  have hscale : (3 * m + 1) * heightBound ≤ (3 * heightBound + 1) * m := by nlinarith
  have hpow := Nat.pow_le_pow_left hscale k
  rw [mul_pow, mul_pow] at hpow
  have hmpos : 0 < m := lt_of_lt_of_le (by decide : 0 < heightBound) hm
  have : nextTwoPower k * m ^ k * heightBound ^ k <
      nextTwoPower k * m ^ k * heightBound ^ k := calc
    _ ≤ (2 ^ p * m ^ k) * heightBound ^ k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp2)
    _ ≤ (3 * m + 1) ^ k * heightBound ^ k := Nat.mul_le_mul_right _ hu
    _ ≤ (3 * heightBound + 1) ^ k * m ^ k := hpow
    _ < (nextTwoPower k * heightBound ^ k) * m ^ k :=
      Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by ring
  exact (lt_irrefl _ this)

private def dropsBelow (bound n : ℕ) : ℕ → Bool
  | 0 => decide (n < bound)
  | fuel + 1 => if n < bound then true else dropsBelow bound (step n) fuel

private theorem drop_sound {b n fuel : ℕ} (h : dropsBelow b n fuel = true) :
    ∃ t, t ≤ fuel ∧ (step^[t]) n < b := by
  induction fuel generalizing n with
  | zero =>
      exact ⟨0, by omega, of_decide_eq_true h⟩
  | succ fuel ih =>
      by_cases hn : n < b
      · exact ⟨0, by omega, hn⟩
      · have h' : dropsBelow b (step n) fuel = true := by simpa [dropsBelow, hn] using h
        obtain ⟨t, ht, hlt⟩ := ih h'
        exact ⟨t + 1, by omega, by simpa only [Function.iterate_succ_apply] using hlt⟩

private def dropEntry (a b : ℕ) : Bool :=
  let n := 2 + 128 * a + b
  dropsBelow n n 105

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private theorem dropTable :
    (List.range 101).all (fun a => (List.range 128).all (dropEntry a)) = true := by
  decide +kernel

private theorem small_drop {m : ℕ} (hm : 1 < m) (hsmall : m < heightBound) :
    ∃ t, (step^[t]) m < m := by
  have hbound : m < 12825 := hsmall
  have ha : (m - 2) / 128 ∈ List.range 101 := List.mem_range.mpr (by omega)
  have hb : (m - 2) % 128 ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have htab := List.all_eq_true.mp (List.all_eq_true.mp dropTable _ ha) _ hb
  have heq : 2 + 128 * ((m - 2) / 128) + (m - 2) % 128 = m := by omega
  unfold dropEntry at htab
  rw [heq] at htab
  obtain ⟨t, _, ht⟩ := drop_sound htab
  exact ⟨t, ht⟩

private theorem oddCount_succ_last (n t : ℕ) :
    oddCount n (t + 1) = oddCount n t + (step^[t]) n % 2 := by
  induction t generalizing n with
  | zero => simp [oddCount]
  | succ t ih =>
      change n % 2 + oddCount (step n) (t + 1) =
        (n % 2 + oddCount (step n) t) + (step^[t + 1]) n % 2
      rw [ih (step n), Function.iterate_succ_apply, Nat.add_assoc]

private theorem shifted_return {n p : ℕ} (h : (step^[p]) n = n) (j : ℕ) :
    (step^[p]) ((step^[j]) n) = (step^[j]) n := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h]

private theorem shift_count {n p : ℕ} (h : (step^[p]) n = n) :
    oddCount (step n) p = oddCount n p := by
  have h₁ := oddCount_succ_last n p
  rw [oddCount, h] at h₁
  omega

private theorem shifted_count {n p : ℕ} (h : (step^[p]) n = n) (j : ℕ) :
    oddCount ((step^[j]) n) p = oddCount n p := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', shift_count (shifted_return h j), ih]

/-- Every positive shortcut cycle whose period contains at most 200 odd steps contains 1. -/
theorem short_positive_cycle_contains_one {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hreturn : (step^[p]) n = n)
    (hsize : oddCount n p ≤ 200) :
    ∃ j, (step^[j]) n = 1 := by
  classical
  let IsReachable (m : ℕ) := ∃ j, (step^[j]) n = m
  have hsome : ∃ m, IsReachable m := ⟨n, 0, rfl⟩
  let m := Nat.find hsome
  obtain ⟨j, hj⟩ : IsReachable m := Nat.find_spec hsome
  have hmpos : 0 < m := by rw [← hj]; exact iterate_pos hn j
  have hmmin (t : ℕ) : m ≤ (step^[t]) m := by
    apply Nat.find_min' hsome
    exact ⟨t + j, by rw [Function.iterate_add_apply, hj]⟩
  have hretm : (step^[p]) m = m := by rw [← hj]; exact shifted_return hreturn j
  have hkm : oddCount m p ≤ 200 := by rwa [← hj, shifted_count hreturn]
  obtain ⟨hk, hl, hu⟩ := cycle_power_bounds hp hmpos hretm hmmin
  have hsmall := height_bound hk hkm hl hu
  have h1 : m = 1 := by
    by_contra hne
    obtain ⟨t, ht⟩ := small_drop (by omega : 1 < m) hsmall
    exact (not_lt_of_ge (hmmin t)) ht
  exact ⟨j, hj.trans h1⟩

/-- Any positive periodic point whose forward orbit avoids 1 has more than 200 odd steps. -/
theorem odd_count_gt_200_of_nontrivial_cycle {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hreturn : (step^[p]) n = n)
    (havoid : ∀ j, (step^[j]) n ≠ 1) :
    200 < oddCount n p := by
  by_contra! hsize
  obtain ⟨j, hj⟩ := short_positive_cycle_contains_one hn hp hreturn hsize
  exact havoid j hj

private theorem step_double (n : ℕ) : step (2 * n) = n := by
  have he : (2 * n) % 2 = 0 := by omega
  simp [step, he]

private theorem two_power_orbit (k n : ℕ) :
    (step^[k]) (2 ^ k * n) = n ∧ oddCount (2 ^ k * n) k = 0 := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
      have he : (2 * (2 ^ k * n)) % 2 = 0 := by omega
      rw [pow_succ', mul_assoc, Function.iterate_succ_apply, oddCount, step_double, he, zero_add]
      exact ih

private theorem oddCount_add (n a b : ℕ) :
    oddCount n (a + b) = oddCount n b + oddCount ((step^[b]) n) a := by
  induction b generalizing n with
  | zero => simp [oddCount]
  | succ b ih =>
      change n % 2 + oddCount (step n) (a + b) =
        (n % 2 + oddCount (step n) b) + oddCount ((step^[b + 1]) n) a
      rw [ih (step n), Function.iterate_succ_apply, Nat.add_assoc]

/-- The exponent of 2 in an inverse step, selected by the input's residue modulo 9. -/
def liftLength (n : ℕ) : ℕ := if n % 9 = 1 then 8 else if n % 9 = 4 then 6 else 4

/-- A growing odd predecessor within residue class 1 modulo 3. -/
def lift (n : ℕ) : ℕ := (2 ^ liftLength n * n - 1) / 3

private theorem lift_facts {n : ℕ} (hn : 0 < n) (hc : n % 3 = 1) :
    n < lift n ∧ lift n % 3 = 1 ∧ lift n % 2 = 1 ∧
      3 * lift n + 1 = 2 ^ liftLength n * n ∧ 0 < liftLength n := by
  by_cases h1 : n % 9 = 1
  · norm_num [lift, liftLength, h1]
    omega
  · by_cases h4 : n % 9 = 4
    · norm_num [lift, liftLength, h1, h4]
      omega
    · have h7 : n % 9 = 7 := by omega
      norm_num [lift, liftLength, h1, h4]
      omega

theorem lift_returns_in_one_odd_step {n : ℕ} (hn : 0 < n) (hc : n % 3 = 1) :
    (step^[liftLength n]) (lift n) = n ∧ oddCount (lift n) (liftLength n) = 1 := by
  obtain ⟨_, _, hodd, hscale, hlen⟩ := lift_facts hn hc
  have hlen' : liftLength n - 1 + 1 = liftLength n := by omega
  have hpow : 2 ^ liftLength n * n = 2 * (2 ^ (liftLength n - 1) * n) := by
    conv_lhs => rw [← hlen', pow_succ', mul_assoc]
  have hstep : step (lift n) = 2 ^ (liftLength n - 1) * n := by
    unfold step
    simp only [hodd, Nat.one_ne_zero, ite_false, hscale, hpow]
    omega
  nth_rewrite 1 2 [← hlen']
  rw [Function.iterate_succ_apply, oddCount, hstep, hodd]
  obtain ⟨hit, count⟩ := two_power_orbit (liftLength n - 1) n
  exact ⟨hit, by omega⟩

/-- The named inverse family starts at 1 and uses the residue-selected lift at every stage. -/
def residueTower : ℕ → ℕ
  | 0 => 1
  | k + 1 => lift (residueTower k)

/-- Every seed in the inverse family is odd, is 1 modulo 3, and reaches 1 with a certified odd-step count. -/
theorem residueTower_coverage (k : ℕ) :
    0 < residueTower k ∧ residueTower k % 3 = 1 ∧ residueTower k % 2 = 1 ∧
      ∃ t, (step^[t]) (residueTower k) = 1 ∧ oddCount (residueTower k) t = k := by
  induction k with
  | zero =>
      refine ⟨by decide, by decide, by decide, 0, rfl, rfl⟩
  | succ k ih =>
      obtain ⟨hn, hc, _, t, ht, htOdd⟩ := ih
      obtain ⟨hgrowth, hc', ho', _, _⟩ := lift_facts hn hc
      obtain ⟨hstep, hstepOdd⟩ := lift_returns_in_one_odd_step hn hc
      change 0 < lift (residueTower k) ∧ lift (residueTower k) % 3 = 1 ∧
        lift (residueTower k) % 2 = 1 ∧
        ∃ u, (step^[u]) (lift (residueTower k)) = 1 ∧
          oddCount (lift (residueTower k)) u = k + 1
      refine ⟨lt_trans hn hgrowth, hc', ho', t + liftLength (residueTower k), ?_, ?_⟩
      · rw [Function.iterate_add_apply, hstep, ht]
      · rw [oddCount_add, hstep, hstepOdd, htOdd]
        omega

/-- The covered family has infinitely many distinct seeds. -/
theorem residueTower_strictMono : StrictMono residueTower := by
  apply strictMono_nat_of_lt_succ
  intro k
  obtain ⟨hn, hc, _, _⟩ := residueTower_coverage k
  exact (lift_facts hn hc).1

end CollatzShortCycles
