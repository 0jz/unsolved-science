/-!
# ARXC-30003 · the `𝒜_k` series of arXiv:2608.24245v2 (Szykuła, *Synchronizing Automata: Open Problems*)

This formalizes the merged proof by @Brean0 (PR #317). That submission calls this "Conjecture 6". In the v2 paper, Conjecture 6 is the
*general* claim (compress-with-another threshold is `O(n)` for every synchronizing strongly
connected automaton); the statement about the specific series `𝒜_k` is **Conjecture 8**. This file
is about Conjecture 8 only.

Lean 4 core only (no Mathlib, no `sorry`, no custom axioms, no `native_decide`).

States of `𝒜_k` are the naturals `0 … 3k+5`; letters are `Bool` with `true = a`, `false = b`.
Words act left to right. `δa`, `δb` follow the paper's case split (same as the submission's
`verify_arxc30003_conj6.py`), clause by clause and in the same order.

Machine-checked here:
* `δa_lt`, `δb_lt`: both letters map `Q = {0,…,3k+5}` into itself, for every `k`.
* `wk_compresses` (**every** `k ≥ 1`): `w_k = (ba)^(k+2)(ab)^(k+2)` has length `4k+8 = 4n/3` and sends
  `q₀`, `q₂` and `q_{2k+5}` to the same state `q₂` (the upper bound of Part 2).
* `conj8_k1`, `conj8_k2` (**full statement** for `k = 1, 2`, i.e. `n = 9, 12`): `𝒜_k` is
  synchronizing; no word of length `< 4k+8` compresses `q₀` with another state; and the only word of
  length `4k+8` that does is `w_k`, which compresses `q₀` with exactly `q₂` and `q_{2k+5}`.

NOT formalized for arbitrary `k`: synchronization (Part 1) and the lower bound/uniqueness (Part 2).
-/

namespace ARXC30003

def δa (k i : Nat) : Nat :=
  if i = 0 then 0
  else if 1 ≤ i ∧ i ≤ 2*k+3 ∧ i % 2 = 1 then i+1
  else if 1 < i ∧ i < 2*k+3 ∧ i % 2 = 0 then i-1
  else if 2*k+4 ≤ i ∧ i < 3*k+5 ∧ i % 2 = 0 then i+1
  else if 2*k+7 ≤ i ∧ i ≤ 3*k+5 ∧ i % 2 = 1 then i-1
  else if i = 2*k+5 then 3
  else if i = 3*k+5 ∧ i % 2 = 0 then 3*k+5
  else i

def δb (k i : Nat) : Nat :=
  if i < 2*k+3 ∧ i % 2 = 0 then i+1
  else if 0 < i ∧ i ≤ 2*k+3 ∧ i % 2 = 1 then i-1
  else if 2*k+5 ≤ i ∧ i < 3*k+5 ∧ i % 2 = 1 then i+1
  else if 2*k+6 ≤ i ∧ i ≤ 3*k+5 ∧ i % 2 = 0 then i-1
  else if i = 2*k+4 then 2
  else if i = 3*k+5 ∧ i % 2 = 1 then 3*k+5
  else i

/-- Every state of `Q_{3k+6}` has an `a`-successor inside `Q_{3k+6}` (the table is total). -/
theorem δa_lt (k i : Nat) (h : i < 3*k+6) : δa k i < 3*k+6 := by
  unfold δa; repeat' split
  all_goals omega

theorem δb_lt (k i : Nat) (h : i < 3*k+6) : δb k i < 3*k+6 := by
  unfold δb; repeat' split
  all_goals omega

def step (k i : Nat) : Bool → Nat
  | true => δa k i
  | false => δb k i

/-- `run k i w` is `q_i · w` (left-to-right action). -/
def run (k : Nat) : Nat → List Bool → Nat
  | i, [] => i
  | i, c :: w => run k (step k i c) w

theorem run_append (k : Nat) (u v : List Bool) (i : Nat) :
    run k i (u ++ v) = run k (run k i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons c u ih => exact ih _

/-- `u^n`. -/
def wpow (u : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => u ++ wpow u n

theorem wpow_length (u : List Bool) (n : Nat) : (wpow u n).length = u.length * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wpow, ih, Nat.mul_succ, Nat.add_comm]

def BA : List Bool := [false, true]
def AB : List Bool := [true, false]

/-- `w_k = (ba)^(k+2) (ab)^(k+2)`. -/
def wk (k : Nat) : List Bool := wpow BA (k+2) ++ wpow AB (k+2)

theorem wk_length (k : Nat) : (wk k).length = 4*k+8 := by
  simp [wk, List.length_append, wpow_length, BA, AB]; omega

/-- iterate -/
def itr (f : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => itr f n (f i)

theorem itr_succ' (f : Nat → Nat) (n i : Nat) : itr f (n+1) i = f (itr f n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact ih (f i)

def fba (k i : Nat) : Nat := δa k (δb k i)
def gab (k i : Nat) : Nat := δb k (δa k i)

theorem run_wpow_BA (k n i : Nat) : run k i (wpow BA n) = itr (fba k) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    show run k i (BA ++ wpow BA n) = _
    rw [run_append, ih]; rfl

theorem run_wpow_AB (k n i : Nat) : run k i (wpow AB n) = itr (gab k) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    show run k i (AB ++ wpow AB n) = _
    rw [run_append, ih]; rfl

/-- Evaluate a two-letter step `δ₂ (δ₁ i)` at an atom `i` under linear-arithmetic hypotheses. -/
macro "evalf " k:term:max i:term:max : tactic => `(tactic| (
  unfold fba
  generalize hx : δb $k $i = x
  revert hx
  unfold δa δb
  repeat' split
  all_goals omega))

macro "evalg " k:term:max i:term:max : tactic => `(tactic| (
  unfold gab
  generalize hx : δa $k $i = x
  revert hx
  unfold δa δb
  repeat' split
  all_goals omega))

theorem fba_even' (k j i : Nat) (hi : i = 2*j) (h : j ≤ k+1) : fba k i = 2*j+2 := by evalf k i
theorem fba_even (k j : Nat) (h : j ≤ k+1) : fba k (2*j) = 2*j+2 := fba_even' k j _ rfl h
theorem fba_top' (k i : Nat) (hi : i = 2*k+4) : fba k i = 1 := by evalf k i
theorem fba_top (k : Nat) : fba k (2*k+4) = 1 := fba_top' k _ rfl
theorem gab_odd' (k j i : Nat) (hi : i = 2*j+1) (h : j ≤ k) : gab k i = 2*j+3 := by evalg k i
theorem gab_odd (k j : Nat) (h : j ≤ k) : gab k (2*j+1) = 2*j+3 := gab_odd' k j _ rfl h
theorem gab_top' (k i : Nat) (hi : i = 2*k+3) : gab k i = 2 := by evalg k i
theorem gab_top (k : Nat) : gab k (2*k+3) = 2 := gab_top' k _ rfl

/-- The tail bounce function `τ` of the submission. -/
def τ (k s : Nat) : Nat := if s ≤ k then 2*k+5+s else 4*k+6-s

set_option maxHeartbeats 4000000 in
theorem fba_tail' (k t i : Nat) (hi : i = τ k (2*t)) (h : t+1 ≤ k) :
    fba k i = τ k (2*t+2) := by
  unfold τ at *
  split at hi <;> split <;> evalf k i

theorem fba_tail (k t : Nat) (h : t+1 ≤ k) : fba k (τ k (2*t)) = τ k (2*t+2) :=
  fba_tail' k t _ rfl h

set_option maxHeartbeats 4000000 in
theorem gab_tail' (k t i : Nat) (hi : i = τ k (2*t+2)) (h : t ≤ k) :
    gab k i = τ k (2*t) := by
  unfold τ at *
  split at hi <;> split <;> evalg k i

theorem gab_tail (k t : Nat) (h : t ≤ k) : gab k (τ k (2*t+2)) = τ k (2*t) :=
  gab_tail' k t _ rfl h

theorem fba_2k6 (k : Nat) (hk : 1 ≤ k) : fba k (2*k+6) = 3 :=
  (fun i (hi : i = 2*k+6) => show fba k i = 3 by evalf k i) _ rfl
theorem fba_3 (k : Nat) : fba k 3 = 1 :=
  (fun i (hi : i = 3) => show fba k i = 1 by evalf k i) _ rfl
theorem gab_2k5 (k : Nat) : gab k (2*k+5) = 2 :=
  (fun i (hi : i = 2*k+5) => show gab k i = 2 by evalg k i) _ rfl

theorem traj_f0 (k : Nat) : ∀ j, j ≤ k+2 → itr (fba k) j 0 = 2*j := by
  intro j; induction j with
  | zero => intro; rfl
  | succ j ih => intro h; rw [itr_succ', ih (by omega), fba_even k j (by omega)]; omega

theorem traj_f2 (k : Nat) : ∀ j, j ≤ k+1 → itr (fba k) j 2 = 2*j+2 := by
  intro j; induction j with
  | zero => intro; rfl
  | succ j ih =>
    intro h; rw [itr_succ', ih (by omega)]
    have := fba_even k (j+1) (by omega); rw [show 2*(j+1) = 2*j+2 by omega] at this
    rw [this]; omega

theorem traj_ftail (k : Nat) : ∀ t, t ≤ k → itr (fba k) t (2*k+5) = τ k (2*t) := by
  intro t; induction t with
  | zero => intro; simp [itr, τ]
  | succ t ih => intro h; rw [itr_succ', ih (by omega), fba_tail k t (by omega)]; rfl

theorem traj_gtop (k : Nat) : ∀ j, j ≤ k+1 → itr (gab k) j (2*k+4) = τ k (2*(k+1-j)) := by
  intro j; induction j with
  | zero => intro; show 2*k+4 = τ k (2*(k+1-0)); unfold τ; split <;> omega
  | succ j ih =>
    intro h; rw [itr_succ', ih (by omega)]
    have := gab_tail k (k-j) (by omega)
    rw [show 2*(k-j)+2 = 2*(k+1-j) by omega, show 2*(k-j) = 2*(k+1-(j+1)) by omega] at this
    exact this

theorem traj_g1 (k : Nat) : ∀ j, j ≤ k+1 → itr (gab k) j 1 = 2*j+1 := by
  intro j; induction j with
  | zero => intro; rfl
  | succ j ih => intro h; rw [itr_succ', ih (by omega), gab_odd k j (by omega)]; omega

/-- **General `k ≥ 1`.** `w_k` (length `4k+8`) compresses `q₀` with `q₂` and with `q_{2k+5}`:
all three are sent to `q₂`. -/
theorem wk_compresses (k : Nat) (hk : 1 ≤ k) :
    (wk k).length = 4*k+8 ∧
    run k 0 (wk k) = 2 ∧ run k 2 (wk k) = 2 ∧ run k (2*k+5) (wk k) = 2 := by
  have F0 : itr (fba k) (k+2) 0 = 2*k+4 := by rw [traj_f0 k (k+2) (Nat.le_refl _)]; omega
  have F2 : itr (fba k) (k+2) 2 = 1 := by
    rw [itr_succ', traj_f2 k (k+1) (Nat.le_refl _), show 2*(k+1)+2 = 2*k+4 by omega, fba_top]
  have F5 : itr (fba k) (k+2) (2*k+5) = 1 := by
    have hτ : τ k (2*k) = 2*k+6 := by unfold τ; split <;> omega
    rw [itr_succ', itr_succ', traj_ftail k k (Nat.le_refl _), hτ, fba_2k6 k hk, fba_3]
  have G4 : itr (gab k) (k+2) (2*k+4) = 2 := by
    rw [itr_succ', traj_gtop k (k+1) (Nat.le_refl _)]
    have hτ : τ k (2*(k+1-(k+1))) = 2*k+5 := by unfold τ; split <;> omega
    rw [hτ, gab_2k5]
  have G1 : itr (gab k) (k+2) 1 = 2 := by
    rw [itr_succ', traj_g1 k (k+1) (Nat.le_refl _), show 2*(k+1)+1 = 2*k+3 by omega, gab_top]
  refine ⟨wk_length k, ?_, ?_, ?_⟩
  · -- q₀ ↦ q_{2k+4} ↦ q₂
    rw [wk, run_append, run_wpow_BA, run_wpow_AB, F0, G4]
  · -- q₂ ↦ q₁ ↦ q₂
    rw [wk, run_append, run_wpow_BA, run_wpow_AB, F2, G1]
  · -- q_{2k+5} ↦ q_{2k+6} ↦ q₃ ↦ q₁ ↦ q₂
    rw [wk, run_append, run_wpow_BA, run_wpow_AB, F5, G1]

/-! ## Complete statement for small `k` (certified exhaustive search, kernel-checked) -/

/-- images `[q₀·u, q₁·u, …, q_{n-1}·u]` -/
def imgs (k : Nat) (u : List Bool) : List Nat := (List.range' 0 (3*k+6)).map (fun q => run k q u)

/-- the head of the list reappears in the tail -/
def headDup : List Nat → Bool
  | [] => false
  | x :: r => r.any (· == x)

/-- some state `q ∈ {1,…,n-1}` is compressed with `q₀` by `u` -/
def bad (k : Nat) (u : List Bool) : Bool := headDup (imgs k u)

theorem bad_false {k : Nat} {u : List Bool} (h : bad k u = false) (q : Nat)
    (hq0 : 0 < q) (hq : q < 3*k+6) : run k 0 u ≠ run k q u := by
  intro he
  have : bad k u = true := by
    unfold bad imgs
    rw [show 3*k+6 = (3*k+5)+1 by omega, List.range'_succ]
    simp only [List.map_cons, headDup, List.any_eq_true, List.mem_map, beq_iff_eq]
    exact ⟨run k q u, ⟨q, by rw [List.mem_range']; exact ⟨q-1, by omega, by omega⟩, rfl⟩, he.symm⟩
  rw [h] at this; exact Bool.noConfusion this

/-- at full length: compressing words must be `w_k`, and only `q₂`, `q_{2k+5}` are compressed -/
def finalOK (k : Nat) (u : List Bool) (s : List Nat) : Bool :=
  !(headDup s) || (u == wk k && (List.range' 1 (3*k+5)).all fun q =>
      !(run k 0 u == run k q u) || q == 2 || q == 2*k+5)

/-- exhaustive search over all extensions of `u` of length `d`; `s` caches `imgs k u` -/
def chk (k : Nat) : Nat → List Bool → List Nat → Bool
  | 0, u, s => finalOK k u s
  | d+1, u, s => !(headDup s) && chk k d (u ++ [false]) (s.map (δb k))
                              && chk k d (u ++ [true]) (s.map (δa k))

theorem imgs_snoc (k : Nat) (u : List Bool) (c : Bool) :
    imgs k (u ++ [c]) = (imgs k u).map (fun x => step k x c) := by
  unfold imgs; rw [List.map_map]; congr 1; funext q
  simp [Function.comp, run_append, run]

theorem chk_sound (k : Nat) : ∀ d u, chk k d u (imgs k u) = true →
    (∀ w : List Bool, w.length < d → bad k (u ++ w) = false) ∧
    (∀ w : List Bool, w.length = d → finalOK k (u ++ w) (imgs k (u ++ w)) = true) := by
  intro d; induction d with
  | zero =>
    intro u h; refine ⟨fun w hw => by omega, fun w hw => ?_⟩
    rw [List.length_eq_zero_iff.mp hw, List.append_nil]; exact h
  | succ d ih =>
    intro u h
    have hb : (imgs k u).map (δb k) = imgs k (u ++ [false]) := by rw [imgs_snoc]; rfl
    have ha : (imgs k u).map (δa k) = imgs k (u ++ [true]) := by rw [imgs_snoc]; rfl
    simp only [chk, Bool.and_eq_true, Bool.not_eq_true', hb, ha] at h
    obtain ⟨⟨h0, hf⟩, ht⟩ := h
    have IHf := ih _ hf; have IHt := ih _ ht
    constructor
    · intro w hw
      match w with
      | [] => simpa [bad] using h0
      | false :: w' =>
        have := IHf.1 w' (by simp at hw; omega)
        simpa [List.append_assoc] using this
      | true :: w' =>
        have := IHt.1 w' (by simp at hw; omega)
        simpa [List.append_assoc] using this
    · intro w hw
      match w with
      | [] => simp at hw
      | false :: w' =>
        have := IHf.2 w' (by simp at hw; omega)
        simpa [List.append_assoc] using this
      | true :: w' =>
        have := IHt.2 w' (by simp at hw; omega)
        simpa [List.append_assoc] using this

theorem chk_succ_imgs (k d : Nat) (u : List Bool) :
    chk k (d+1) u (imgs k u) = (!(headDup (imgs k u)) && chk k d (u ++ [false]) (imgs k (u ++ [false]))
      && chk k d (u ++ [true]) (imgs k (u ++ [true]))) := by
  rw [imgs_snoc, imgs_snoc]; rfl

/-- Turn a successful certificate run into the mathematical statement of Part 2. -/
theorem part2_of_chk (k : Nat) (h : chk k (4*k+8) [] (imgs k []) = true) :
    (∀ w : List Bool, w.length < 4*k+8 → ∀ q, 0 < q → q < 3*k+6 → run k 0 w ≠ run k q w) ∧
    (∀ w : List Bool, w.length = 4*k+8 → ∀ q, 0 < q → q < 3*k+6 → run k 0 w = run k q w →
        w = wk k ∧ (q = 2 ∨ q = 2*k+5)) := by
  have H := chk_sound k _ [] h
  refine ⟨fun w hw q h0 hq => bad_false (H.1 w hw) q h0 hq, fun w hw q h0 hq he => ?_⟩
  have hf := H.2 w hw
  simp only [List.nil_append] at hf
  have hb : headDup (imgs k w) = true := by
    cases hh : headDup (imgs k w) with
    | true => rfl
    | false => exact absurd he (bad_false hh q h0 hq)
  simp only [finalOK, hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at hf
  obtain ⟨hw', hall⟩ := hf
  refine ⟨hw', ?_⟩
  have := hall q (by rw [List.mem_range']; exact ⟨q-1, by omega, by omega⟩)
  simp [he] at this; omega

/-- A synchronizing word, checked on every state. -/
def syncOK (k : Nat) (w : List Bool) : Bool :=
  (List.range (3*k+6)).all fun i => run k i w == run k 0 w

theorem sync_of (k : Nat) (w : List Bool) (h : syncOK k w = true) :
    ∀ i, i < 3*k+6 → run k i w = run k 0 w := by
  intro i hi
  unfold syncOK at h; rw [List.all_eq_true] at h
  simpa using h i (List.mem_range.mpr hi)

def ofString (s : String) : List Bool := s.toList.map (· == 'a')

def sync1 : List Bool := ofString "bababaabababbabaababababaabababaababab"

set_option maxHeartbeats 0 in
theorem sync1_ok : syncOK 1 sync1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk1_ok : chk 1 12 [] (imgs 1 []) = true := by decide +kernel

/-- **Conjecture 8, full statement, `k = 1` (n = 9).** -/
theorem conj8_k1 :
    (∃ w : List Bool, ∀ i, i < 9 → run 1 i w = run 1 0 w) ∧
    (∀ w : List Bool, w.length < 12 → ∀ q, 0 < q → q < 9 → run 1 0 w ≠ run 1 q w) ∧
    (∀ w : List Bool, w.length = 12 → ∀ q, 0 < q → q < 9 → run 1 0 w = run 1 q w →
        w = wk 1 ∧ (q = 2 ∨ q = 7)) :=
  ⟨⟨sync1, sync_of 1 sync1 sync1_ok⟩, part2_of_chk 1 chk1_ok⟩

def sync2 : List Bool :=
  ofString "babababaababababbababaababababababaabababababaababababaabababab"

set_option maxHeartbeats 0 in
theorem sync2_ok : syncOK 2 sync2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk2_ok_0 :
    chk 2 13 ([] ++ [false] ++ [false] ++ [false]) (imgs 2 ([] ++ [false] ++ [false] ++ [false])) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk2_ok_1 :
    chk 2 13 ([] ++ [false] ++ [false] ++ [true]) (imgs 2 ([] ++ [false] ++ [false] ++ [true])) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk2_ok_2 :
    chk 2 13 ([] ++ [false] ++ [true] ++ [false]) (imgs 2 ([] ++ [false] ++ [true] ++ [false])) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk2_ok_3 :
    chk 2 13 ([] ++ [false] ++ [true] ++ [true]) (imgs 2 ([] ++ [false] ++ [true] ++ [true])) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk2_ok_4 :
    chk 2 13 ([] ++ [true] ++ [false] ++ [false]) (imgs 2 ([] ++ [true] ++ [false] ++ [false])) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk2_ok_5 :
    chk 2 13 ([] ++ [true] ++ [false] ++ [true]) (imgs 2 ([] ++ [true] ++ [false] ++ [true])) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk2_ok_6 :
    chk 2 13 ([] ++ [true] ++ [true] ++ [false]) (imgs 2 ([] ++ [true] ++ [true] ++ [false])) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk2_ok_7 :
    chk 2 13 ([] ++ [true] ++ [true] ++ [true]) (imgs 2 ([] ++ [true] ++ [true] ++ [true])) = true := by decide +kernel

/-- the `k = 2` search, split into 8 subtrees by the first three letters (keeps kernel memory low) -/
theorem chk2_ok : chk 2 16 [] (imgs 2 []) = true := by
  rw [chk_succ_imgs 2 15 [], chk_succ_imgs 2 14 ([] ++ [false]), chk_succ_imgs 2 14 ([] ++ [true]),
    chk_succ_imgs 2 13 ([] ++ [false] ++ [false]), chk_succ_imgs 2 13 ([] ++ [false] ++ [true]),
    chk_succ_imgs 2 13 ([] ++ [true] ++ [false]), chk_succ_imgs 2 13 ([] ++ [true] ++ [true]),
    chk2_ok_0, chk2_ok_1, chk2_ok_2, chk2_ok_3, chk2_ok_4, chk2_ok_5, chk2_ok_6, chk2_ok_7]
  decide +kernel

/-- **Conjecture 8, full statement, `k = 2` (n = 12).** -/
theorem conj8_k2 :
    (∃ w : List Bool, ∀ i, i < 12 → run 2 i w = run 2 0 w) ∧
    (∀ w : List Bool, w.length < 16 → ∀ q, 0 < q → q < 12 → run 2 0 w ≠ run 2 q w) ∧
    (∀ w : List Bool, w.length = 16 → ∀ q, 0 < q → q < 12 → run 2 0 w = run 2 q w →
        w = wk 2 ∧ (q = 2 ∨ q = 9)) :=
  ⟨⟨sync2, sync_of 2 sync2 sync2_ok⟩, part2_of_chk 2 chk2_ok⟩

end ARXC30003

#print axioms ARXC30003.wk_compresses
#print axioms ARXC30003.conj8_k1
#print axioms ARXC30003.conj8_k2
