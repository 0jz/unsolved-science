import Mathlib

/-!
# Small van der Waerden numbers, checked by the Lean kernel

`W r k` is the least `N` such that every `r`-colouring of `{1, …, N}` contains a monochromatic
arithmetic progression with `k` terms (common difference `> 0`).

Main results (all values classical; no `native_decide`, standard axioms only):
* `W_isLeast`: `W r k` is a genuine least element (van der Waerden's theorem, via Mathlib's
  Hales–Jewett theorem);
* `main`: `W 2 3 = 9`, `W 2 4 = 35`, `W 3 3 = 27` (Chvátal 1970);
* lower bounds `W 2 5 ≥ 178`, `W 2 6 ≥ 1132`, `W 3 4 ≥ 293`, `W 4 3 ≥ 76` (known to be sharp, sharpness is NOT
  proved here) and `W 2 7 ≥ 3704`, `W 3 5 ≥ 2174`, `W 4 4 ≥ 1049` (exact values unknown).

Upper bounds: a decision tree (found by an untrusted external search program) is replayed by a
checker which is proved sound below; at each leaf unit propagation derives a position that can
have none of the colours. The symmetry used is a permutation of the colours.
-/

set_option maxRecDepth 100000

namespace VanDerWaerden

/-! ## Definitions -/

/-- `VDW r k N`: every `r`-colouring of `{1, …, N}` has a monochromatic `k`-term arithmetic
progression `a, a+d, …, a+(k-1)d` (common difference `d > 0`) inside `{1, …, N}`. -/
def VDW (r k N : ℕ) : Prop :=
  ∀ χ : Finset.Icc 1 N → Fin r, ∃ a d : ℕ, 0 < d ∧ ∃ c : Fin r,
    ∀ i < k, ∃ h : a + i * d ∈ Finset.Icc 1 N, χ ⟨a + i * d, h⟩ = c

/-- The van der Waerden number: the least `N` with `VDW r k N`. -/
noncomputable def W (r k : ℕ) : ℕ := sInf {N | VDW r k N}

/-! ## Van der Waerden's theorem (from Mathlib's Hales–Jewett): `W r k` is well defined -/

theorem VDW.exists (r k : ℕ) : ∃ N, VDW r k N := by
  classical
  obtain ⟨ι, hι, hJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  refine ⟨1 + Fintype.card ι * k, fun χ => ?_⟩
  have hb : ∀ v : ι → Fin k, 1 + ∑ x, (v x : ℕ) ∈ Finset.Icc 1 (1 + Fintype.card ι * k) := by
    intro v
    rw [Finset.mem_Icc]
    refine ⟨by omega, ?_⟩
    have : ∑ x, (v x : ℕ) ≤ ∑ _x : ι, k := Finset.sum_le_sum fun x _ => (v x).2.le
    simp at this
    omega
  obtain ⟨l, c, hl⟩ := hJ fun v => χ ⟨1 + ∑ x, (v x : ℕ), hb v⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, 1, one_pos, c, fun i hi => absurd hi (by omega)⟩
  -- constant part and number of active coordinates
  set d := (Finset.univ.filter fun x => l.idxFun x = none).card with hd
  set s := ∑ x, (((l.idxFun x).getD ⟨0, hk⟩ : Fin k) : ℕ) with hs
  have hsum : ∀ i : Fin k, ∑ x, ((l i x : Fin k) : ℕ) = s + i * d := by
    intro i
    rw [hs, hd, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Combinatorics.Line.apply_def]
    cases h : l.idxFun x <;> simp [Option.getD, h]
  have hdpos : 0 < d := by
    obtain ⟨x, hx⟩ := l.proper
    exact Finset.card_pos.2 ⟨x, by simp [hx]⟩
  refine ⟨1 + s, d, hdpos, c, fun i hi => ?_⟩
  have e : 1 + s + i * d = 1 + ∑ x, ((l ⟨i, hi⟩ x : Fin k) : ℕ) := by
    rw [hsum ⟨i, hi⟩]; simp only []; omega
  refine ⟨e ▸ hb _, ?_⟩
  have := hl ⟨i, hi⟩
  simp only at this
  rw [← this]
  congr 1
  exact Subtype.ext e

theorem VDW.mono {r k N M : ℕ} (h : VDW r k N) (hNM : N ≤ M) : VDW r k M := by
  intro χ
  have hs : ∀ x : ℕ, x ∈ Finset.Icc 1 N → x ∈ Finset.Icc 1 M := by
    intro x hx; rw [Finset.mem_Icc] at *; omega
  obtain ⟨a, d, hd, c, hc⟩ := h fun x => χ ⟨x.1, hs _ x.2⟩
  exact ⟨a, d, hd, c, fun i hi => let ⟨h1, h2⟩ := hc i hi; ⟨hs _ h1, h2⟩⟩

theorem vdw_W (r k : ℕ) : VDW r k (W r k) := Nat.sInf_mem (s := {N | VDW r k N}) (VDW.exists r k)

theorem W_le {r k N : ℕ} (h : VDW r k N) : W r k ≤ N := Nat.sInf_le h

theorem lt_W {r k N : ℕ} (h : ¬ VDW r k N) : N < W r k := by
  by_contra hn
  exact h ((vdw_W r k).mono (not_lt.1 hn))

theorem W_eq {r k N : ℕ} (h1 : VDW r k (N + 1)) (h2 : ¬ VDW r k N) : W r k = N + 1 :=
  le_antisymm (W_le h1) (lt_W h2)

/-! ## Zero-based colourings without monochromatic progressions -/

/-- `χ` restricted to `{0, …, N-1}` has no monochromatic `k`-AP. -/
def Free {r : ℕ} (k N : ℕ) (χ : ℕ → Fin r) : Prop :=
  ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d < N) → ∀ c, ¬ ∀ i < k, χ (a + i * d) = c

theorem vdw_of_forall_not_free {r k N : ℕ} (hr : 0 < r) (hk : 0 < k)
    (h : ∀ χ : ℕ → Fin r, ¬ Free k N χ) : VDW r k N := by
  intro χ
  classical
  let χ' : ℕ → Fin r := fun n => if h : n + 1 ∈ Finset.Icc 1 N then χ ⟨n + 1, h⟩ else ⟨0, hr⟩
  have := h χ'
  unfold Free at this
  push Not at this
  obtain ⟨a, d, hd, hN, c, hc⟩ := this
  refine ⟨a + 1, d, hd, c, fun i hi => ?_⟩
  have hm : a + 1 + i * d ∈ Finset.Icc 1 N := by
    have := hN i hi
    rw [Finset.mem_Icc]; omega
  refine ⟨hm, ?_⟩
  rw [← hc i hi]
  have e : a + i * d + 1 = a + 1 + i * d := by omega
  have hm' : a + i * d + 1 ∈ Finset.Icc 1 N := e ▸ hm
  simp only [χ', dif_pos hm']
  congr 1
  exact Subtype.ext e.symm

theorem not_vdw_of_free {r k N : ℕ} (hk : 0 < k) (χ : ℕ → Fin r) (h : Free k N χ) :
    ¬ VDW r k N := by
  intro hV
  obtain ⟨a, d, hd, c, hc⟩ := hV fun x => χ (x.1 - 1)
  have h0 : 1 ≤ a := by
    obtain ⟨h1, -⟩ := hc 0 hk
    rw [Finset.mem_Icc] at h1; omega
  refine h (a - 1) d hd (fun i hi => ?_) c fun i hi => ?_
  · obtain ⟨h1, -⟩ := hc i hi
    rw [Finset.mem_Icc] at h1; omega
  · obtain ⟨h1, h2⟩ := hc i hi
    rw [← h2]
    have e : a + i * d - 1 = a - 1 + i * d := by omega
    show χ (a - 1 + i * d) = χ (a + i * d - 1)
    rw [e]

theorem Free.comp {r k N : ℕ} {χ : ℕ → Fin r} (h : Free k N χ) (σ : Equiv.Perm (Fin r)) :
    Free k N (fun n => σ (χ n)) := by
  intro a d hd hN c hc
  refine h a d hd hN (σ.symm c) fun i hi => ?_
  rw [← hc i hi]; simp

/-- Key deduction: if all members of a `k`-AP except the `j`-th one, `q`, have colour `c`,
then `q` does not have colour `c`. -/
theorem Free.deduce {r k N : ℕ} {χ : ℕ → Fin r} (h : Free k N χ) {q d j : ℕ} {c : Fin r}
    (hd : 0 < d) (hq : q < N) (hj : j * d ≤ q)
    (H : ∀ i < k, i ≠ j → q + i * d - j * d < N ∧ χ (q + i * d - j * d) = c) : χ q ≠ c := by
  intro hqc
  have e : ∀ i, q - j * d + i * d = q + i * d - j * d := fun i => by omega
  have e2 : q + j * d - j * d = q := by omega
  refine h (q - j * d) d hd (fun i hi => ?_) c fun i hi => ?_
  · rw [e]
    by_cases hij : i = j
    · subst hij; omega
    · exact (H i hi hij).1
  · rw [e]
    by_cases hij : i = j
    · subst hij; rw [e2, hqc]
    · exact (H i hi hij).2

/-! ## Sets of positions as bit masks -/

/-- every position in the mask `F` is `< N` and does not have colour `c` -/
def Forb {r : ℕ} (N : ℕ) (χ : ℕ → Fin r) (c : Fin r) (F : ℕ) : Prop :=
  ∀ q, F.testBit q = true → q < N ∧ χ q ≠ c

/-- every position in the mask `m` is `< N` and has colour `c` -/
def Mono {r : ℕ} (N : ℕ) (χ : ℕ → Fin r) (c : Fin r) (m : ℕ) : Prop :=
  ∀ q, m.testBit q = true → q < N ∧ χ q = c

/-- `o` is a sound one-step propagation operator. -/
def OSound (k N : ℕ) (o : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (χ : ℕ → Fin r), Free k N χ → ∀ c m, Mono N χ c m → Forb N χ c (o m)

theorem Forb.lor {r N : ℕ} {χ : ℕ → Fin r} {c F G} (hF : Forb N χ c F) (hG : Forb N χ c G) :
    Forb N χ c (Nat.lor F G) := by
  intro q hq
  have : (F ||| G).testBit q = true := hq
  rw [Nat.testBit_or, Bool.or_eq_true] at this
  exact this.elim (hF q) (hG q)

theorem Forb.bit {r N : ℕ} {χ : ℕ → Fin r} {c F p} (hF : Forb N χ c F) (hp : p < N)
    (hc : χ p ≠ c) : Forb N χ c (Nat.lor F (Nat.shiftLeft 1 p)) := by
  refine hF.lor fun q hq => ?_
  have : (1 <<< p).testBit q = true := hq
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at this
  have : p = q := by simpa using this
  subst this; exact ⟨hp, hc⟩

theorem exists_bit_of_ne {x : ℕ} (h : Nat.ble 1 x = true) : ∃ q, x.testBit q = true := by
  have : x ≠ 0 := by have := Nat.le_of_ble_eq_true h; omega
  exact Nat.exists_testBit_of_ne_zero this

/-! ## The two-colour checker -/

/-- alternate propagation for both colours until a position is excluded from both colours -/
def leaf2 (o : ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih F0 F1 =>
    Bool.rec ((fun G0 => ih G0 (Nat.lor F1 (o G0))) (Nat.lor F0 (o F1))) true
      (Nat.ble 1 (Nat.land F0 F1))) fuel

/-- Replays a decision tree. Tokens of 11 bits: 8 bits position `p`, two flags saying whether the
child `χ p = 0` / `χ p = 1` is closed by propagation, and a flag asking for one propagation pass
before branching. Returns `0` on failure and `1 + (remaining certificate)` on success. -/
def dfs2 (N : ℕ) (o : ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ _ => 0) (fun _ ih c F0 F1 =>
    (fun p t => Bool.rec 0
     (Bool.rec (fun F0 F1 => Nat.rec 0 (fun s _ =>
       (fun G0 => Bool.rec (ih s G0 F1) (Bool.rec 0 (Nat.succ s) (leaf2 o 20 G0 F1))
          (Nat.testBit t 9)) (Nat.lor F0 (Nat.shiftLeft 1 p)))
      ((fun G1 => Bool.rec (ih (Nat.shiftRight c 11) F0 G1)
          (Bool.rec 0 (Nat.succ (Nat.shiftRight c 11)) (leaf2 o 20 F0 G1))
          (Nat.testBit t 8)) (Nat.lor F1 (Nat.shiftLeft 1 p))))
      (fun F0 F1 => (fun F0 => (fun F1 => Nat.rec 0 (fun s _ =>
       (fun G0 => Bool.rec (ih s G0 F1) (Bool.rec 0 (Nat.succ s) (leaf2 o 20 G0 F1))
          (Nat.testBit t 9)) (Nat.lor F0 (Nat.shiftLeft 1 p)))
      ((fun G1 => Bool.rec (ih (Nat.shiftRight c 11) F0 G1)
          (Bool.rec 0 (Nat.succ (Nat.shiftRight c 11)) (leaf2 o 20 F0 G1))
          (Nat.testBit t 8)) (Nat.lor F1 (Nat.shiftLeft 1 p)))) (Nat.lor F1 (o F0)))
        (Nat.lor F0 (o F1)))
      (Nat.testBit t 10) F0 F1)
      (Nat.blt p N))
    (Nat.land c 255) (Nat.land c 2047)) fuel

/-- no AP-free 2-colouring is compatible with the masks -/
def Refuted (k N F0 F1 : ℕ) : Prop :=
  ∀ χ : ℕ → Fin 2, Free k N χ → Forb N χ 0 F0 → Forb N χ 1 F1 → False

theorem forb0_mono {N F} {χ : ℕ → Fin 2} (h : Forb N χ 0 F) : Mono N χ 1 F := fun q hq =>
  ⟨(h q hq).1, by have := (h q hq).2; omega⟩
theorem forb1_mono {N F} {χ : ℕ → Fin 2} (h : Forb N χ 1 F) : Mono N χ 0 F := fun q hq =>
  ⟨(h q hq).1, by have := (h q hq).2; omega⟩

theorem leaf2_sound {k N : ℕ} {o : ℕ → ℕ} (ho : OSound k N o) (fuel : ℕ) :
    ∀ F0 F1, leaf2 o fuel F0 F1 = true → Refuted k N F0 F1 := by
  induction fuel with
  | zero => intro F0 F1 h; exact absurd h (by simp [leaf2])
  | succ n ih =>
    intro F0 F1 h χ hχ h0 h1
    cases hb : Nat.ble 1 (Nat.land F0 F1) with
    | true =>
      obtain ⟨q, hq⟩ := exists_bit_of_ne hb
      have hq : (F0 &&& F1).testBit q = true := hq
      rw [Nat.testBit_and, Bool.and_eq_true] at hq
      have a := (h0 q hq.1).2
      have b := (h1 q hq.2).2
      omega
    | false =>
      have h' : leaf2 o n (Nat.lor F0 (o F1)) (Nat.lor F1 (o (Nat.lor F0 (o F1)))) = true := by
        have e : leaf2 o (n + 1) F0 F1 =
          Bool.rec (leaf2 o n (Nat.lor F0 (o F1)) (Nat.lor F1 (o (Nat.lor F0 (o F1))))) true
            (Nat.ble 1 (Nat.land F0 F1)) := rfl
        rw [e, hb] at h; exact h
      have g0 := h0.lor (ho _ χ hχ 0 F1 (forb1_mono h1))
      exact ih _ _ h' χ hχ g0 (h1.lor (ho _ χ hχ 1 _ (forb0_mono g0)))

/-- branching on the colour of `p` -/
theorem Refuted.branch {k N F0 F1 G0 G1 : ℕ} (p : ℕ) (hp : p < N)
    (e1 : Nat.lor F1 (Nat.shiftLeft 1 p) = G1) (e0 : Nat.lor F0 (Nat.shiftLeft 1 p) = G0)
    (h1 : Refuted k N F0 G1) (h0 : Refuted k N G0 F1) : Refuted k N F0 F1 := by
  subst e0 e1
  intro χ hχ hF0 hF1
  by_cases hc : χ p = 1
  · exact h0 χ hχ (hF0.bit hp (by rw [hc]; decide)) hF1
  · exact h1 χ hχ hF0 (hF1.bit hp hc)

theorem Refuted.pass {k N : ℕ} {o : ℕ → ℕ} (ho : OSound k N o) {F0 F1 : ℕ}
    (h : Refuted k N (Nat.lor F0 (o F1)) (Nat.lor F1 (o (Nat.lor F0 (o F1))))) :
    Refuted k N F0 F1 := by
  intro χ hχ h0 h1
  have g0 := h0.lor (ho _ χ hχ 0 F1 (forb1_mono h1))
  exact h χ hχ g0 (h1.lor (ho _ χ hχ 1 _ (forb0_mono g0)))

theorem dfs2_sound {k N : ℕ} {o : ℕ → ℕ} (ho : OSound k N o) (fuel : ℕ) :
    ∀ c F0 F1, Nat.ble 1 (dfs2 N o fuel c F0 F1) = true → Refuted k N F0 F1 := by
  induction fuel with
  | zero => intro c F0 F1 h; exact absurd h (by simp [dfs2])
  | succ n ih =>
    intro c F0 F1 h
    have key : ∀ (fl : Bool) (s G0 G1 : ℕ),
        Nat.ble 1 (Bool.rec (dfs2 N o n s G0 G1) (Bool.rec 0 (Nat.succ s) (leaf2 o 20 G0 G1)) fl : ℕ)
          = true → Refuted k N G0 G1 := by
      intro fl s G0 G1 hh
      cases fl with
      | false => exact ih _ _ _ hh
      | true =>
        cases hl : leaf2 o 20 G0 G1 with
        | true => exact leaf2_sound ho _ _ _ hl
        | false => rw [hl] at hh; exact absurd hh Bool.false_ne_true
    set p := Nat.land c 255 with hp
    set t := Nat.land c 2047 with ht
    let body : ℕ → ℕ → ℕ := fun F0 F1 => Nat.rec 0 (fun s _ =>
        Bool.rec (dfs2 N o n s (Nat.lor F0 (Nat.shiftLeft 1 p)) F1)
          (Bool.rec 0 (Nat.succ s) (leaf2 o 20 (Nat.lor F0 (Nat.shiftLeft 1 p)) F1)) (Nat.testBit t 9))
        (Bool.rec (dfs2 N o n (Nat.shiftRight c 11) F0 (Nat.lor F1 (Nat.shiftLeft 1 p)))
          (Bool.rec 0 (Nat.succ (Nat.shiftRight c 11))
            (leaf2 o 20 F0 (Nat.lor F1 (Nat.shiftLeft 1 p)))) (Nat.testBit t 8) : ℕ)
    have hbody : p < N → ∀ F0 F1, Nat.ble 1 (body F0 F1) = true → Refuted k N F0 F1 := by
      intro hpN F0 F1 h
      have h2 := key (Nat.testBit t 8) (Nat.shiftRight c 11) F0 (Nat.lor F1 (Nat.shiftLeft 1 p))
      simp only [body] at h
      revert h h2
      generalize (Bool.rec (dfs2 N o n (Nat.shiftRight c 11) F0 (Nat.lor F1 (Nat.shiftLeft 1 p)))
          (Bool.rec 0 (Nat.succ (Nat.shiftRight c 11))
            (leaf2 o 20 F0 (Nat.lor F1 (Nat.shiftLeft 1 p)))) (Nat.testBit t 8) : ℕ) = R
      intro h h2
      cases R with
      | zero => exact absurd h Bool.false_ne_true
      | succ s =>
        exact Refuted.branch p hpN rfl rfl (h2 (by simp [Nat.ble_eq]))
          (key (Nat.testBit t 9) s _ _ h)
    have e : dfs2 N o (n + 1) c F0 F1 =
      Bool.rec 0 ((Bool.rec (fun F0 F1 => body F0 F1)
        (fun F0 F1 => body (Nat.lor F0 (o F1)) (Nat.lor F1 (o (Nat.lor F0 (o F1)))))
        (Nat.testBit t 10) : ℕ → ℕ → ℕ) F0 F1) (Nat.blt p N) := rfl
    rw [e] at h
    cases hN : Nat.blt p N with
    | false => rw [hN] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hN] at h
      have hpN : p < N := Nat.le_of_ble_eq_true hN
      cases h10 : Nat.testBit t 10 with
      | false => rw [h10] at h; exact hbody hpN _ _ h
      | true => rw [h10] at h; exact Refuted.pass ho (hbody hpN _ _ h)

/-- By colour symmetry it suffices to refute colourings in which `mid` has colour `0`. -/
theorem vdw2_of_refuted {k N : ℕ} (hk : 0 < k) (mid F : ℕ) (hm : mid < N)
    (hF : F = Nat.shiftLeft 1 mid) (h : Refuted k N 0 F) : VDW 2 k N := by
  refine vdw_of_forall_not_free (by omega) hk fun χ hχ => ?_
  refine h _ (hχ.comp (Equiv.swap (χ mid) 0)) (fun q hq => absurd hq (by simp)) ?_
  have : Forb N (fun n => Equiv.swap (χ mid) 0 (χ n)) 1 (Nat.lor 0 (Nat.shiftLeft 1 mid)) := by
    refine Forb.bit (fun q hq => absurd hq (by simp)) hm ?_
    simp
  have e : Nat.lor 0 (Nat.shiftLeft 1 mid) = Nat.shiftLeft 1 mid := Nat.zero_or _
  rw [e] at this
  rw [hF]; exact this

/-! ## The three-colour checker -/

def leaf3 (o : ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ => false) (fun _ ih F0 F1 F2 =>
    Bool.rec (ih (Nat.lor F0 (o (Nat.land F1 F2))) (Nat.lor F1 (o (Nat.land F0 F2)))
      (Nat.lor F2 (o (Nat.land F0 F1)))) true
      (Nat.ble 1 (Nat.land F0 (Nat.land F1 F2)))) fuel

/-- Decision tree for three colours; a node `(p, c, t₁, t₂)` splits `χ p = c` / `χ p ≠ c`. -/
inductive Tree
  | leaf : Tree
  | node : ℕ → ℕ → Tree → Tree → Tree

/-- add the information `χ p = c` (`eq = true`) or `χ p ≠ c` to the mask of colour `e` -/
def upd (e c p : ℕ) (eq : Bool) (F : ℕ) : ℕ :=
  bif (Nat.beq e c).xor eq then Nat.lor F (Nat.shiftLeft 1 p) else F

def check3 (N : ℕ) (o : ℕ → ℕ) : Tree → ℕ → ℕ → ℕ → Bool
  | .leaf, F0, F1, F2 => leaf3 o 30 F0 F1 F2
  | .node p c t1 t2, F0, F1, F2 => Nat.blt p N && Nat.blt c 3 &&
      check3 N o t1 (upd 0 c p true F0) (upd 1 c p true F1) (upd 2 c p true F2) &&
      check3 N o t2 (upd 0 c p false F0) (upd 1 c p false F1) (upd 2 c p false F2)

def Refuted3 (k N F0 F1 F2 : ℕ) : Prop :=
  ∀ χ : ℕ → Fin 3, Free k N χ → Forb N χ 0 F0 → Forb N χ 1 F1 → Forb N χ 2 F2 → False

theorem mono_of_forb {N F G} {χ : ℕ → Fin 3} {a b c : Fin 3} (habc : ∀ x : Fin 3, x ≠ a → x ≠ b → x = c)
    (hF : Forb N χ a F) (hG : Forb N χ b G) : Mono N χ c (Nat.land F G) := by
  intro q hq
  have hq : (F &&& G).testBit q = true := hq
  rw [Nat.testBit_and, Bool.and_eq_true] at hq
  exact ⟨(hF q hq.1).1, habc _ (hF q hq.1).2 (hG q hq.2).2⟩

theorem leaf3_sound {k N : ℕ} {o : ℕ → ℕ} (ho : OSound k N o) (fuel : ℕ) :
    ∀ F0 F1 F2, leaf3 o fuel F0 F1 F2 = true → Refuted3 k N F0 F1 F2 := by
  induction fuel with
  | zero => intro F0 F1 F2 h; exact absurd h (by simp [leaf3])
  | succ n ih =>
    intro F0 F1 F2 h χ hχ h0 h1 h2
    cases hb : Nat.ble 1 (Nat.land F0 (Nat.land F1 F2)) with
    | true =>
      obtain ⟨q, hq⟩ := exists_bit_of_ne hb
      have hq : (F0 &&& (F1 &&& F2)).testBit q = true := hq
      rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hq
      have a := (h0 q hq.1).2
      have b := (h1 q hq.2.1).2
      have c := (h2 q hq.2.2).2
      omega
    | false =>
      have e : leaf3 o (n + 1) F0 F1 F2 =
          Bool.rec (leaf3 o n (Nat.lor F0 (o (Nat.land F1 F2))) (Nat.lor F1 (o (Nat.land F0 F2)))
            (Nat.lor F2 (o (Nat.land F0 F1)))) true (Nat.ble 1 (Nat.land F0 (Nat.land F1 F2))) := rfl
      rw [e, hb] at h
      exact ih _ _ _ h χ hχ
        (h0.lor (ho _ χ hχ 0 _ (mono_of_forb (by decide) h1 h2)))
        (h1.lor (ho _ χ hχ 1 _ (mono_of_forb (by decide) h0 h2)))
        (h2.lor (ho _ χ hχ 2 _ (mono_of_forb (by decide) h0 h1)))

theorem upd_sound {N p : ℕ} {χ : ℕ → Fin 3} {e c : Fin 3} {F : ℕ} (hp : p < N)
    (hF : Forb N χ e F) {eq : Bool} (h : (χ p = c) ↔ eq = true) :
    Forb N χ e (upd e c p eq F) := by
  unfold upd
  cases hb : (Nat.beq e c).xor eq with
  | false => exact hF
  | true =>
    refine hF.bit hp ?_
    intro hpe
    cases eq with
    | true =>
      have : χ p = c := h.2 rfl
      have : e = c := hpe ▸ this
      subst this; simp at hb
    | false =>
      simp only [Bool.xor_false] at hb
      have : (e : ℕ) = c := Nat.eq_of_beq_eq_true hb
      have : e = c := Fin.ext this
      exact absurd (h.1 (hpe.trans this)) (by simp)

theorem check3_sound {k N : ℕ} {o : ℕ → ℕ} (ho : OSound k N o) (t : Tree) :
    ∀ F0 F1 F2, check3 N o t F0 F1 F2 = true → Refuted3 k N F0 F1 F2 := by
  induction t with
  | leaf => intro F0 F1 F2 h; exact leaf3_sound ho _ _ _ _ h
  | node p c t1 t2 ih1 ih2 =>
    intro F0 F1 F2 h χ hχ h0 h1 h2
    simp only [check3, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp, hc⟩, g1⟩, g2⟩ := h
    have hp : p < N := Nat.le_of_ble_eq_true hp
    have hc : c < 3 := Nat.le_of_ble_eq_true hc
    by_cases hpc : χ p = ⟨c, hc⟩
    · exact ih1 _ _ _ g1 χ hχ
        (upd_sound (e := 0) (c := ⟨c, hc⟩) hp h0 (by simp [hpc]))
        (upd_sound (e := 1) (c := ⟨c, hc⟩) hp h1 (by simp [hpc]))
        (upd_sound (e := 2) (c := ⟨c, hc⟩) hp h2 (by simp [hpc]))
    · exact ih2 _ _ _ g2 χ hχ
        (upd_sound (e := 0) (c := ⟨c, hc⟩) hp h0 (by simp [hpc]))
        (upd_sound (e := 1) (c := ⟨c, hc⟩) hp h1 (by simp [hpc]))
        (upd_sound (e := 2) (c := ⟨c, hc⟩) hp h2 (by simp [hpc]))

theorem vdw3_of_refuted {k N : ℕ} (hk : 0 < k) (mid : ℕ) (hm : mid < N)
    (h : Refuted3 k N 0 (Nat.shiftLeft 1 mid) (Nat.shiftLeft 1 mid)) : VDW 3 k N := by
  refine vdw_of_forall_not_free (by omega) hk fun χ hχ => ?_
  have z : ∀ c : Fin 3, c ≠ 0 → Forb N (fun n => Equiv.swap (χ mid) 0 (χ n)) c
      (Nat.shiftLeft 1 mid) := by
    intro c hc
    have := Forb.bit (N := N) (χ := fun n => Equiv.swap (χ mid) 0 (χ n)) (c := c) (F := 0)
      (p := mid) (fun q hq => absurd hq (by simp)) hm (by simpa using hc.symm)
    have e : Nat.lor 0 (Nat.shiftLeft 1 mid) = Nat.shiftLeft 1 mid := Nat.zero_or _
    rwa [e] at this
  exact h _ (hχ.comp (Equiv.swap (χ mid) 0)) (fun q hq => absurd hq (by simp))
    (z 1 (by decide)) (z 2 (by decide))

/-! ## A simple generic propagation operator (used for small cases) -/

/-- positions `q` such that `q + (i-j)d ∈ m` for all `i < n`, `i ≠ j` -/
def andS (j d m full : ℕ) : ℕ → ℕ
  | 0 => full
  | i + 1 => bif Nat.beq i j then andS j d m full i else
      Nat.land (andS j d m full i)
        (bif Nat.ble j i then Nat.shiftRight m ((i - j) * d) else Nat.shiftLeft m ((j - i) * d))

/-- union over `j < n` -/
def orS (k d m full : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.lor (orS k d m full j) (andS j d m full k)

/-- union over `1 ≤ d ≤ n` -/
def outS (k m full : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => Nat.lor (outS k m full d) (orS k (d + 1) m full k)

theorem andS_spec {j d m full q : ℕ} : ∀ n, (andS j d m full n).testBit q = true →
    full.testBit q = true ∧ ∀ i < n, i ≠ j →
      j * d ≤ q + i * d ∧ m.testBit (q + i * d - j * d) = true := by
  intro n
  induction n with
  | zero => intro h; exact ⟨h, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro h
    unfold andS at h
    by_cases hnj : n = j
    · have hb : Nat.beq n j = true := by simpa using hnj
      rw [hb] at h
      refine ⟨(ih h).1, fun i hi hij => (ih h).2 i (by omega) hij⟩
    · have hb : Nat.beq n j = false := by
        cases hb : Nat.beq n j with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) hnj
      rw [hb] at h
      simp only [cond_false] at h
      have h : ((andS j d m full n) &&& (bif Nat.ble j n then m >>> ((n - j) * d)
        else m <<< ((j - n) * d))).testBit q = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨(ih h1).1, fun i hi hij => ?_⟩
      by_cases hin : i < n
      · exact (ih h1).2 i hin hij
      · have : i = n := by omega
        subst this
        cases hl : Nat.ble j i with
        | true =>
          have hji : j ≤ i := Nat.le_of_ble_eq_true hl
          rw [hl] at h2
          simp only [cond_true, Nat.testBit_shiftRight] at h2
          have := Nat.mul_le_mul_right d hji
          refine ⟨by omega, ?_⟩
          rw [Nat.sub_mul] at h2
          rw [show q + i * d - j * d = i * d - j * d + q by omega]; exact h2
        | false =>
          have hji : i < j := by
            by_contra hh
            rw [Nat.ble_eq_true_of_le (not_lt.1 hh)] at hl
            exact absurd hl (by simp)
          rw [hl] at h2
          simp only [cond_false, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
          have := Nat.mul_le_mul_right d hji.le
          rw [Nat.sub_mul] at h2
          refine ⟨by omega, ?_⟩
          rw [show q + i * d - j * d = q - (j * d - i * d) by omega]; exact h2.2

theorem orS_spec {k d m full q : ℕ} : ∀ n, (orS k d m full n).testBit q = true →
    ∃ j < n, (andS j d m full k).testBit q = true := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [orS])
  | succ n ih =>
    intro h
    have h : (orS k d m full n ||| andS n d m full k).testBit q = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j, hj, h⟩ := ih h; exact ⟨j, by omega, h⟩
    · exact ⟨n, by omega, h⟩

theorem outS_spec {k m full q : ℕ} : ∀ n, (outS k m full n).testBit q = true →
    ∃ d, 0 < d ∧ ∃ j < k, (andS j d m full k).testBit q = true := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [outS])
  | succ n ih =>
    intro h
    have h : (outS k m full n ||| orS k (n+1) m full k).testBit q = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · exact ⟨n + 1, by omega, orS_spec _ h⟩

theorem outS_sound (k N full D : ℕ) (hk : 2 ≤ k) (hf : full = 2 ^ N - 1) :
    OSound k N (fun m => outS k m full D) := by
  intro r χ hχ c m hm q hq
  obtain ⟨d, hd, j, hj, h⟩ := outS_spec _ hq
  obtain ⟨h1, h2⟩ := andS_spec _ h
  have hqN : q < N := by
    rw [hf, Nat.testBit_two_pow_sub_one] at h1; simpa using h1
  refine ⟨hqN, ?_⟩
  have hjq : j * d ≤ q := by
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have := (h2 0 (by omega) (Ne.symm hj0)).1; simpa using this
  exact hχ.deduce hd hqN hjq fun i hi hij => hm _ (h2 i hi hij).2

/-- the same for `k = 3`, unrolled -/
def outT (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => Nat.lor (outT m d)
      (Nat.lor (Nat.land (Nat.shiftRight m (d + 1)) (Nat.shiftRight m (2 * (d + 1))))
        (Nat.land (Nat.shiftLeft m (d + 1))
          (Nat.lor (Nat.shiftRight m (d + 1)) (Nat.shiftLeft m (2 * (d + 1))))))

theorem outT_spec {m q : ℕ} : ∀ n, (outT m n).testBit q = true → ∃ d, 0 < d ∧
    ((m.testBit (q + d) = true ∧ m.testBit (q + 2 * d) = true) ∨
     (d ≤ q ∧ m.testBit (q - d) = true ∧ m.testBit (q + d) = true) ∨
     (2 * d ≤ q ∧ m.testBit (q - d) = true ∧ m.testBit (q - 2 * d) = true)) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [outT])
  | succ n ih =>
    intro h
    have h : (outT m n ||| (m >>> (n+1) &&& m >>> (2 * (n+1)) |||
      m <<< (n+1) &&& (m >>> (n+1) ||| m <<< (2 * (n+1))))).testBit q = true := h
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.add_comm _ q] at h
    rcases h with h | h | ⟨⟨h1, h2⟩, h | ⟨h3, h4⟩⟩
    · exact ih h
    · exact ⟨n + 1, by omega, Or.inl h⟩
    · exact ⟨n + 1, by omega, Or.inr (Or.inl ⟨h1, h2, h⟩)⟩
    · exact ⟨n + 1, by omega, Or.inr (Or.inr ⟨h3, h2, h4⟩)⟩

theorem outT_sound (N full D : ℕ) (hf : full = 2 ^ N - 1) :
    OSound 3 N (fun m => Nat.land (outT m D) full) := by
  intro r χ hχ c m hm q hq
  have hq : (outT m D &&& full).testBit q = true := hq
  rw [Nat.testBit_and, Bool.and_eq_true] at hq
  obtain ⟨h1, h2⟩ := hq
  have hqN : q < N := by
    rw [hf, Nat.testBit_two_pow_sub_one] at h2; simpa using h2
  refine ⟨hqN, ?_⟩
  obtain ⟨d, hd, ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩ := outT_spec _ h1
  · refine hχ.deduce (j := 0) hd hqN (by omega) fun i hi hij => ?_
    interval_cases i
    · exact absurd rfl hij
    · simpa using hm _ h1
    · simpa using hm _ h2
  · refine hχ.deduce (j := 1) hd hqN (by omega) fun i hi hij => ?_
    interval_cases i
    · simpa using hm _ h1
    · exact absurd rfl hij
    · have := hm _ h2
      rwa [show q + d = q + 2 * d - 1 * d by omega] at this
  · refine hχ.deduce (j := 2) hd hqN (by omega) fun i hi hij => ?_
    interval_cases i
    · simpa using hm _ h2
    · have := hm _ h1
      rwa [show q - d = q + 1 * d - 2 * d by omega] at this
    · exact absurd rfl hij

/-! ## Lower bounds: checking an explicit colouring given by bit masks -/

/-- `⋂_{i<n} (m - i d)` -/
def andL (m d : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => Nat.land (andL m d i) (Nat.shiftRight m (i * d))

def noAP (k m : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => Nat.beq (andL m (d + 1) k) 0 && noAP k m d

theorem andL_spec {m d a : ℕ} : ∀ n, 0 < n → (∀ i < n, m.testBit (a + i * d) = true) →
    (andL m d n).testBit a = true := by
  have key : ∀ n, m.testBit a = true → (∀ i < n, m.testBit (a + i * d) = true) →
      (andL m d n).testBit a = true := by
    intro n h0
    induction n with
    | zero => intro _; exact h0
    | succ n ih =>
      intro h
      show (andL m d n &&& m >>> (n * d)).testBit a = true
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm (n * d) a, h n (by omega),
        ih fun i hi => h i (by omega)]
      rfl
  intro n hn h
  exact key n (by simpa using h 0 hn) h

theorem noAP_spec {k m : ℕ} : ∀ D, noAP k m D = true → ∀ d, 0 < d → d ≤ D → andL m d k = 0 := by
  intro D
  induction D with
  | zero => intro _ d h1 h2; omega
  | succ n ih =>
    intro h d h1 h2
    simp only [noAP, Bool.and_eq_true] at h
    by_cases hd : d = n + 1
    · subst hd; exact Nat.eq_of_beq_eq_true h.1
    · exact ih h.2 d h1 (by omega)

/-- colour classes `L 0, …, L (r-1)` cover `{0,…,N-1}`, none contains a `k`-AP -/
theorem not_vdw_of_masks {r k N D : ℕ} (hk : 2 ≤ k) (L : Fin r → ℕ)
    (hD : N ≤ (k - 1) * (D + 1))
    (hcov : ∀ n, n < N → ∃ c, (L c).testBit n = true)
    (hAP : ∀ c, noAP k (L c) D = true) : ¬ VDW r k N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro hV
    obtain ⟨a, d, hd, c, hc⟩ := hV fun x => absurd x.2 (by simp)
    obtain ⟨h, -⟩ := hc 0 (by omega)
    simp at h
  obtain ⟨c0, -⟩ := hcov 0 hN
  let χ : ℕ → Fin r := fun n => if h : ∃ c, (L c).testBit n = true then h.choose else c0
  have hχ : ∀ n, n < N → (L (χ n)).testBit n = true := by
    intro n hn
    have h := hcov n hn
    simp only [χ, dif_pos h]
    exact h.choose_spec
  refine not_vdw_of_free (by omega) χ fun a d hd hlt c hc => ?_
  have hdD : d ≤ D := by
    have h1 := hlt (k - 1) (by omega)
    by_contra hcon
    have : (k - 1) * (D + 1) ≤ (k - 1) * d := Nat.mul_le_mul_left _ (by omega)
    omega
  have hz := noAP_spec D (hAP c) d hd hdD
  have := andL_spec (m := L c) (d := d) (a := a) k (by omega) fun i hi => by
    have := hχ _ (hlt i hi)
    rwa [hc i hi] at this
  rw [hz] at this
  simp at this

/-- covering from a single identity on masks -/
theorem cover_of_fold {r N : ℕ} (L : Fin r → ℕ)
    (h : (List.ofFn L).foldr Nat.lor 0 = 2 ^ N - 1) : ∀ n, n < N → ∃ c, (L c).testBit n = true := by
  intro n hn
  have h1 : ((List.ofFn L).foldr Nat.lor 0).testBit n = true := by
    rw [h, Nat.testBit_two_pow_sub_one]; simpa using hn
  have key : ∀ l : List ℕ, (l.foldr Nat.lor 0).testBit n = true → ∃ x ∈ l, x.testBit n = true := by
    intro l
    induction l with
    | nil => intro h; exact absurd h (by simp)
    | cons x l ih =>
      intro h
      have h : (x ||| l.foldr Nat.lor 0).testBit n = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨x, by simp, h⟩
      · obtain ⟨y, hy, h⟩ := ih h; exact ⟨y, by simp [hy], h⟩
  obtain ⟨x, hx, hb⟩ := key _ h1
  obtain ⟨c, rfl⟩ := (List.mem_ofFn' L x).1 hx
  exact ⟨c, hb⟩

/-! ## Explicit colourings: lower bounds -/

/-- colour classes (bit `n` ↔ integer `n+1`): 00110011 -/
def not_vdw_2_3_8_masks : Fin 2 → ℕ := ![0x33, 0xcc]

theorem not_vdw_2_3_8 : ¬ VDW 2 3 8 :=
  not_vdw_of_masks (D := 3) (by norm_num) not_vdw_2_3_8_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-- colour classes (bit `n` ↔ integer `n+1`): power-residue colouring mod 11 -/
def not_vdw_2_4_34_masks : Fin 2 → ℕ := ![0x8ed1da3b, 0x3712e25c4]

theorem not_vdw_2_4_34 : ¬ VDW 2 4 34 :=
  not_vdw_of_masks (D := 11) (by norm_num) not_vdw_2_4_34_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-- colour classes (bit `n` ↔ integer `n+1`): found by a SAT solver -/
def not_vdw_3_3_26_masks : Fin 3 → ℕ := ![0x253290, 0x31a0163, 0xc0cc0c]

theorem not_vdw_3_3_26 : ¬ VDW 3 3 26 :=
  not_vdw_of_masks (D := 12) (by norm_num) not_vdw_3_3_26_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-- colour classes (bit `n` ↔ integer `n+1`): found by a SAT solver -/
def not_vdw_2_5_177_masks : Fin 2 → ℕ := ![0x210e8b7b45d212e8f7b45d210e8b7b45d210e8b7bc5d, 0x1def17484ba2ded17084ba2def17484ba2def174843a2]

theorem not_vdw_2_5_177 : ¬ VDW 2 5 177 :=
  not_vdw_of_masks (D := 44) (by norm_num) not_vdw_2_5_177_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-- colour classes (bit `n` ↔ integer `n+1`): zipped power-residue colouring mod 226 -/
def not_vdw_2_6_1131_masks : Fin 2 → ℕ := ![0x1e417b9f6e8e94cd68e8906217d870df423048b8b5994b8bb7cef413d7905ee7dba3a5335a3a241885f61c37d08c122e2d6652e2edf3bd04f5e417b9f6e8e94cd68e8906217d850df423048b8b5994b8bb7cef413d7905ee7dba3a5335a3a241885f61c37d08c122e2d6652e2edf3bd04f5e417b9f6e8e94cd68e8906217d870df423048b8b5994b8bb7cef413d, 0x61be846091716b3297176f9de8278f20bdcfb7474a66b47448310bec286fa118245c5acca5c5dbe77a09e3c82f73edd1d299ad1d120c42fb0a1be846091716b3297176f9de827af20bdcfb7474a66b47448310bec286fa118245c5acca5c5dbe77a09e3c82f73edd1d299ad1d120c42fb0a1be846091716b3297176f9de8278f20bdcfb7474a66b47448310bec2]

theorem not_vdw_2_6_1131 : ¬ VDW 2 6 1131 :=
  not_vdw_of_masks (D := 226) (by norm_num) not_vdw_2_6_1131_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-- colour classes (bit `n` ↔ integer `n+1`): quadratic residues mod 617 -/
def not_vdw_2_7_3703_masks : Fin 2 → ℕ := ![0x34e9d925c7acb84dead7bbc13d20696553b1645797bdc88417c4302af304704c4c3f3e8ef24ae67524f717cfc32320e20cf540c23e82113bde9ea268dcaa69604bc83ddeb57b21d35e3a49b972fa74ec92e3d65c26f56bdde09e9034b2a9d8b22bcbdee4420be2181579823826261f9f477925733a927b8be7e1919071067aa0611f41089def4f51346e5534b025e41eef5abd90e9af1d24dcb97d3a764971eb2e137ab5eef04f481a5954ec5915e5ef722105f10c0abcc11c13130fcfa3bc92b99d493dc5f3f0c8c838833d50308fa0844ef7a7a89a372a9a5812f20f77ad5ec874d78e926e5cbe9d3b24b8f59709bd5af77827a40d2caa762c8af2f7b91082f886055e608e098987e7d1de495ccea49ee2f9f864641c419ea81847d042277bd3d44d1b954d2c097907bbd6af643a6bc749372e5f4e9d925c7acb84dead7bbc13d20696553b1645797bdc88417c4302af304704c4c3f3e8ef24ae67524f717cfc32320e20cf540c23e82113bde9ea268dcaa69604bc83ddeb57b21d35e3a49b972fa74ec92e3d65c26f56bdde09e9034b2a9d8b22bcbdee4420be2181579823826261f9f477925733a927b8be7e1919071067aa0611f41089def4f51346e5534b025e41eef5abd90e9af1d24dcb97, 0x4b1626da385347b21528443ec2df969aac4e9ba86842377be83bcfd50cfb8fb3b3c0c1710db5198adb08e8303cdcdf1df30abf3dc17deec421615d972355969fb437c2214a84de2ca1c5b6468d058b136d1c29a3d90a94221f616fcb4d56274dd434211bbdf41de7ea867dc7d9d9e060b886da8cc56d8474181e6e6f8ef9855f9ee0bef76210b0aecb91aacb4fda1be110a5426f1650e2db234682c589b68e14d1ec854a110fb0b7e5a6ab13a6ea1a108ddefa0ef3f5433ee3ececf0305c436d4662b6c23a0c0f3737c77cc2afcf705f7bb108585765c8d565a7ed0df08852a1378b28716d91a34162c4db470a68f642a50887d85bf2d35589d3750d0846ef7d0779faa19f71f67678182e21b6a3315b611d06079b9be3be6157e7b82fbdd8842c2bb2e46ab2d3f686f84429509bc59438b6c8d1a0b1626da385347b21528443ec2df969aac4e9ba86842377be83bcfd50cfb8fb3b3c0c1710db5198adb08e8303cdcdf1df30abf3dc17deec421615d972355969fb437c2214a84de2ca1c5b6468d058b136d1c29a3d90a94221f616fcb4d56274dd434211bbdf41de7ea867dc7d9d9e060b886da8cc56d8474181e6e6f8ef9855f9ee0bef76210b0aecb91aacb4fda1be110a5426f1650e2db23468]

theorem not_vdw_2_7_3703 : ¬ VDW 2 7 3703 :=
  not_vdw_of_masks (D := 617) (by norm_num) not_vdw_2_7_3703_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-- colour classes (bit `n` ↔ integer `n+1`): cubic residues mod 97 -/
def not_vdw_3_4_292_masks : Fin 3 → ℕ := ![0x40883a1a6027390196170440e0441d0d30139c80cb0b822070220e869809ce406585c1103, 0xb50480850ed806dc2840482b1a824042876c036e142024158d41202143b601b70a10120ac, 0xa7345609100c02241a8b3940539a2b04880601120d459ca029cd15824403008906a2ce50]

theorem not_vdw_3_4_292 : ¬ VDW 3 4 292 :=
  not_vdw_of_masks (D := 97) (by norm_num) not_vdw_3_4_292_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-- colour classes (bit `n` ↔ integer `n+1`): found by a SAT solver -/
def not_vdw_4_3_75_masks : Fin 4 → ℕ := ![0x10019442c0800ca2161, 0x434229800a1a114c004, 0x20b440103105a200818, 0xc08022d04604011682]

theorem not_vdw_4_3_75 : ¬ VDW 4 3 75 :=
  not_vdw_of_masks (D := 37) (by norm_num) not_vdw_4_3_75_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-- colour classes (bit `n` ↔ integer `n+1`): quartic residues mod 349 -/
def not_vdw_4_4_1048_masks : Fin 4 → ℕ := ![0x1c0042140c24c0c8865a921d0884105c2012005408402401026e02011143500106888070002008021a67480ce00210a06126064432d490e8442082e1009002a042012008137010088a1a80083444038001004010d33a4067001085030930322196a487422104170804801502100900409b80804450d40041a2201c000802008699d203, 0x83a400006009073500a10820e040e481c4682288c20d12b210808560020023a00810020900512725449020101d200003004839a8050841070207240e234114461068959084042b0010011d00408010480289392a24810080e90000180241cd4028420838103920711a08a2308344ac84202158008008e802040082401449c951240804, 0x404b99610040100038044582002b0a220101d90200900840a8012010e8208442e12569844c0c90c0a10800e2025ccb0802008001c0222c1001585110080ec810048042054009008741042217092b4c22606486050840071012e658401004000e011160800ac28880407640802402102a0048043a082110b8495a611303243028420038, 0x2010248a9392280241002040171001001a8404213522c10c4510588e049c081c10421402b382401800009701008124549c91401208010200b8800800d4202109a91608622882c47024e040e08210a0159c1200c00004b808040922a4e48a009040081005c4004006a101084d48b043114416238127020704108500ace09006000025c0]

theorem not_vdw_4_4_1048 : ¬ VDW 4 4 1048 :=
  not_vdw_of_masks (D := 349) (by norm_num) not_vdw_4_4_1048_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-- colour classes (bit `n` ↔ integer `n+1`): zipped power-residue colouring mod 543 -/
def not_vdw_3_5_2173_masks : Fin 3 → ℕ := ![0x10461122510c13040840a0800a1095c82131c1c16c0d418ccc002c7514039d0de80a938b33503c400020949614a7881bb608145b221580978b6122400c15b38e8b004c0a808c2244a21826081081410014212b9042638382d81a8319980058ea28073a1bd015271666a078800041292c294f10376c1028b6442b012f16c24480182b671d160098154118448944304c10210282002842572084c70705b03506333000b1d4500e7437a02a4e2ccd40f10000825258528e206ed820516c8856025e2d8489003056ce3a2c01302a8230891288609820420504005084ae41098e0e0b606a0c66600163a8a01ce86f40549c599a81e2000104a4b0a53c40ddb040a2d910ac04bc5b09120060ad9c7458026055, 0x19980058ea28073a1bd015271666a078800041292c294710376c1028b6442b012f16c24480182b671d160098150118448944304c10210282002842572084c70705b03506333000b1d4500e7437a02a4e2ccd40f10000825258528e206ed820516c8856025e2d8489003056ce3a2c01302a0230891288609820420504005084ae41098e0e0b606a0866600163a8a01ce86f40549c599a81e2000104a4b0a51c40ddb040a2d910ac04bc5b09120060ad9c74580260550461122510c13040840a0800a1095c82131c1c16c0d410ccc002c7514039d0de80a938b33503c400020949614a3881bb608145b221580978b6122400c15b38e8b004c0a808c2244a21826081081410014212b9042638382d81a82, 0xe206ed820516c8856025e2d8489003056ce3a2c01302a0230891288609820420504005084ae41098e0e0b606a0866600163a8a01ce86f40549c599a81e2000104a4b0a51c40ddb040a2d910ac04bc5b09120060ad9c74580260540461122510c13040840a0800a1095c82131c1c16c0d410ccc002c7514039d0de80a938b33503c400020949614a3881bb608145b221580978b6122400c15b38e8b004c0a808c2244a21826081081410014212b9042638382d81a8219980058ea28073a1bd015271666a078800041292c294710376c1028b6442b012f16c24480182b671d160098150118448944304c10210282002842572084c70705b03504333000b1d4500e7437a02a4e2ccd40f10000825258528]

theorem not_vdw_3_5_2173 : ¬ VDW 3 5 2173 :=
  not_vdw_of_masks (D := 543) (by norm_num) not_vdw_3_5_2173_masks (by norm_num)
    (cover_of_fold _ (by decide +kernel)) (by decide +kernel)

/-! ## Small upper bounds -/

theorem vdw_2_3_9 : VDW 2 3 9 :=
  vdw2_of_refuted (by norm_num) 4 16 (by norm_num) (by decide +kernel)
    (dfs2_sound (outS_sound 3 9 511 4 (by norm_num) (by norm_num)) 200 6623922751744 0 16
      (by decide +kernel))

theorem vdw_2_4_35 : VDW 2 4 35 :=
  vdw2_of_refuted (by norm_num) 17 131072 (by norm_num) (by decide +kernel)
    (dfs2_sound (outS_sound 4 35 34359738367 11 (by norm_num) (by norm_num)) 200 184981190936800832577962542563632452676590876607638036471002626293847661078266511685617457704403906472686578392203411191421910657387083462145488831834147322646360746853276726243123962054858974388842502689051420367531846646854765768396962481194579625674278862999497341288680904894469504326091799301012125985196279482733121270206388708013051343829005 0 131072
      (by decide +kernel))

section
local notation "l" => Tree.leaf
local notation "n" => Tree.node
def tree33 : Tree :=
  (n 12 0 (n 14 1 (n 11 1 (n 8 0 (n 6 1 l (n 9 1 l (n 7 0 l (n 18 1 l (n 0 2 l (n 7 1 l (n 9 0 l (n 2 2 l (n 19 1 l (n 5 0 l (n 0 0 l l))))))))))) (n 17 0 (n 4 1 l (n 6 2 l (n 0 0 l (n 4 2 l (n 2 0 l (n 5 0 l (n 0 1 l (n 7 1 l (n 2 1 l l))))))))) (n 26 0 (n 15 0 (n 0 2 l (n 1 0 l (n 1 2 l (n 2 0 l (n 3 0 l (n 3 1 l l)))))) (n 15 1 (n 1 1 l (n 6 0 l (n 10 0 l (n 1 0 l (n 0 1 l l))))) (n 2 0 l (n 4 0 l (n 5 0 l (n 6 0 l (n 0 1 l (n 2 1 l l)))))))) (n 20 0 (n 0 2 l (n 1 1 l (n 4 2 l (n 0 0 l (n 1 0 l l))))) (n 5 0 (n 1 1 l (n 1 2 l (n 0 1 l (n 3 1 l (n 0 0 l (n 4 0 l l)))))) (n 5 1 (n 10 2 l (n 6 1 l (n 0 1 l (n 7 0 l (n 0 0 l (n 1 1 l (n 3 1 l l))))))) (n 15 2 l (n 4 1 l (n 0 0 l (n 3 0 l (n 0 1 l (n 3 1 l l)))))))))))) (n 20 0 (n 10 1 l (n 15 0 l (n 19 2 l (n 5 0 l (n 9 1 l (n 17 0 l (n 21 2 l (n 19 0 l (n 0 0 l (n 3 0 l (n 5 2 l (n 1 0 l (n 1 2 l (n 0 1 l l)))))))))))))) (n 20 1 (n 5 0 (n 15 2 l (n 10 0 l (n 4 1 l (n 6 0 l (n 6 1 l (n 4 0 l l)))))) (n 5 1 (n 17 0 (n 0 1 l (n 1 1 l (n 0 2 l (n 3 1 l (n 3 2 l (n 6 1 l l)))))) (n 6 2 l (n 7 1 l (n 3 2 l (n 4 0 l l))))) (n 4 1 l l))) (n 2 0 (n 24 1 (n 5 0 l (n 6 0 l (n 8 0 l (n 15 2 l (n 9 0 l (n 16 1 l (n 0 2 l (n 1 0 l (n 3 2 l (n 1 2 l (n 5 1 l l))))))))))) (n 1 2 l (n 4 2 l (n 0 0 l (n 3 2 l (n 1 0 l (n 4 1 l (n 5 2 l (n 7 1 l l))))))))) (n 8 0 (n 0 2 l (n 4 1 l l)) (n 23 0 (n 19 2 l (n 9 1 l (n 6 2 l (n 4 1 l (n 0 2 l (n 6 0 l (n 0 1 l (n 4 0 l (n 5 0 l (n 1 1 l l)))))))))) (n 23 1 (n 3 2 l (n 4 1 l (n 0 2 l (n 1 1 l (n 3 0 l (n 6 0 l (n 0 1 l (n 1 0 l l)))))))) (n 5 0 (n 7 2 l (n 1 0 l (n 1 2 l (n 3 0 l l)))) (n 17 0 (n 0 1 l (n 3 0 l (n 3 1 l l))) (n 21 0 (n 4 1 l (n 0 2 l (n 1 0 l (n 4 0 l l)))) (n 21 1 (n 4 0 l (n 6 0 l (n 0 2 l (n 1 0 l l)))) (n 1 0 l l)))))))))))) (n 11 1 (n 20 0 (n 10 2 l (n 15 0 l (n 19 1 l (n 5 0 l (n 9 2 l (n 17 0 l (n 21 1 l (n 19 0 l (n 0 0 l (n 3 0 l (n 5 1 l (n 1 0 l (n 1 1 l (n 0 1 l l)))))))))))))) (n 20 1 (n 2 0 (n 24 1 (n 1 1 l (n 4 1 l (n 0 0 l (n 3 1 l (n 1 0 l (n 4 2 l (n 5 1 l (n 7 1 l l)))))))) (n 5 0 l (n 6 0 l (n 8 0 l (n 15 1 l (n 9 0 l (n 16 2 l (n 0 1 l (n 1 0 l (n 3 1 l (n 1 1 l (n 5 1 l l)))))))))))) (n 8 0 (n 0 1 l (n 4 1 l l)) (n 23 0 (n 19 1 l (n 9 2 l (n 6 1 l (n 4 2 l (n 0 1 l (n 6 0 l (n 0 2 l (n 4 0 l (n 5 0 l (n 1 1 l l)))))))))) (n 23 1 (n 5 0 (n 7 1 l (n 1 0 l (n 1 1 l (n 3 0 l l)))) (n 17 0 (n 0 2 l (n 3 0 l (n 3 1 l l))) (n 21 0 (n 4 2 l (n 0 1 l (n 1 0 l (n 4 0 l l)))) (n 21 1 (n 1 0 l l) (n 4 0 l (n 6 0 l (n 0 1 l (n 1 0 l l)))))))) (n 3 1 l (n 4 2 l (n 0 1 l (n 1 2 l (n 3 0 l (n 6 0 l (n 0 2 l (n 1 0 l l)))))))))))) (n 5 0 (n 15 1 l (n 10 0 l (n 4 2 l (n 6 0 l (n 6 2 l (n 4 0 l l)))))) (n 5 1 (n 4 1 l l) (n 17 0 (n 0 2 l (n 1 2 l (n 0 1 l (n 3 1 l (n 3 2 l (n 6 1 l l)))))) (n 6 1 l (n 0 0 l (n 4 2 l (n 7 1 l (n 0 2 l (n 4 0 l l))))))))))) (n 8 0 (n 6 2 l (n 9 2 l (n 7 0 l (n 18 2 l (n 0 1 l (n 7 2 l (n 9 0 l (n 2 1 l (n 19 2 l (n 5 0 l (n 0 0 l l))))))))))) (n 17 0 (n 4 2 l (n 6 1 l (n 0 0 l (n 4 1 l (n 2 0 l (n 5 0 l (n 0 2 l (n 7 2 l (n 2 1 l l))))))))) (n 26 0 (n 15 0 (n 0 1 l (n 1 0 l (n 1 1 l (n 2 0 l (n 3 0 l (n 3 1 l l)))))) (n 15 1 (n 2 0 l (n 4 0 l (n 5 0 l (n 6 0 l (n 0 2 l (n 2 1 l l)))))) (n 1 2 l (n 6 0 l (n 10 0 l (n 1 0 l (n 0 1 l l))))))) (n 20 0 (n 0 1 l (n 1 2 l (n 4 1 l (n 0 0 l (n 1 0 l l))))) (n 5 0 (n 1 1 l (n 1 2 l (n 0 2 l (n 3 2 l (n 0 0 l (n 4 0 l l)))))) (n 5 1 (n 15 1 l (n 4 2 l (n 0 0 l (n 3 0 l (n 0 2 l (n 3 1 l l)))))) (n 10 1 l (n 6 2 l (n 0 2 l (n 7 0 l (n 0 0 l (n 1 2 l (n 3 1 l l))))))))))))))) (n 12 1 (n 14 0 (n 15 1 (n 9 0 (n 7 1 l (n 10 1 l (n 8 0 l (n 19 1 l (n 1 2 l (n 8 1 l (n 10 0 l (n 0 0 l (n 0 2 l (n 2 0 l (n 1 0 l l))))))))))) (n 18 0 (n 4 1 l (n 5 1 l (n 7 2 l (n 1 0 l (n 5 2 l (n 0 0 l (n 6 0 l (n 8 1 l (n 0 1 l l))))))))) (n 0 0 (n 11 0 (n 1 1 l (n 1 2 l (n 2 1 l (n 5 0 l (n 5 1 l l))))) (n 11 1 (n 2 2 l (n 4 0 l (n 4 1 l l))) (n 1 0 l (n 2 0 l (n 1 2 l (n 5 0 l l)))))) (n 6 0 (n 2 1 l (n 2 2 l (n 1 1 l (n 4 1 l (n 1 0 l (n 5 0 l l)))))) (n 21 0 (n 1 2 l (n 5 2 l (n 1 0 l l))) (n 21 1 (n 11 2 l (n 1 1 l (n 5 2 l (n 4 0 l (n 2 1 l (n 7 0 l (n 4 1 l l))))))) (n 7 1 l (n 8 2 l (n 2 2 l (n 8 0 l (n 1 0 l l))))))))))) (n 6 0 (n 16 1 l (n 11 0 l (n 4 1 l (n 5 2 l (n 7 0 l (n 7 2 l (n 3 1 l (n 4 0 l (n 8 1 l (n 2 0 l l)))))))))) (n 6 1 (n 21 0 (n 11 2 l (n 10 1 l (n 7 1 l (n 1 1 l (n 4 1 l (n 1 2 l (n 4 0 l l))))))) (n 21 1 (n 9 0 (n 1 1 l (n 5 1 l (n 1 0 l l))) (n 7 2 l (n 1 0 l (n 1 2 l (n 0 2 l (n 2 0 l l)))))) (n 4 1 l l))) (n 24 0 (n 2 1 (n 5 2 l (n 8 2 l (n 3 0 l (n 1 1 l (n 5 1 l (n 9 2 l (n 8 0 l (n 1 0 l l)))))))) (n 1 2 l (n 7 0 l (n 7 1 l l)))) (n 18 0 (n 1 2 l (n 2 1 l (n 2 2 l (n 0 0 l (n 4 1 l (n 3 0 l (n 5 2 l (n 1 1 l (n 7 1 l l))))))))) (n 3 0 (n 7 2 l (n 10 0 l (n 1 0 l (n 2 2 l (n 4 0 l (n 1 2 l (n 4 1 l l))))))) (n 3 1 (n 2 1 l (n 4 2 l (n 5 2 l (n 0 0 l (n 1 0 l l))))) (n 21 0 (n 2 1 l (n 4 2 l (n 8 0 l (n 4 1 l (n 5 1 l l))))) (n 9 0 (n 5 1 l l) (n 5 0 (n 8 1 l (n 2 0 l (n 2 1 l (n 4 0 l l)))) (n 5 1 (n 2 0 l (n 2 1 l (n 4 0 l l))) (n 1 0 l l)))))))))))) (n 14 1 (n 10 0 (n 7 1 (n 11 2 l (n 8 1 l (n 3 0 l (n 5 0 l (n 6 0 l (n 5 1 l (n 1 2 l (n 2 2 l (n 0 0 l (n 9 1 l l)))))))))) (n 25 0 (n 19 1 (n 2 2 l (n 6 0 l (n 0 0 l (n 0 1 l (n 2 1 l (n 5 0 l l)))))) (n 4 0 (n 8 0 l (n 6 2 l (n 8 1 l (n 9 0 l l)))) (n 4 1 (n 0 2 l (n 2 0 l (n 2 1 l l))) (n 22 0 (n 21 0 (n 3 2 l (n 2 1 l (n 5 1 l (n 6 0 l l)))) (n 21 1 (n 0 0 l (n 2 1 l (n 2 2 l (n 0 1 l (n 3 0 l l))))) (n 0 0 l (n 2 1 l (n 2 2 l (n 0 1 l (n 3 2 l (n 5 0 l l)))))))) (n 3 0 l (n 3 2 l (n 5 0 l l))))))) (n 3 0 (n 4 1 l (n 5 0 l (n 5 1 l (n 0 0 l (n 6 0 l l))))) (n 9 0 l (n 15 0 l (n 0 0 l (n 6 1 l (n 0 2 l (n 2 2 l (n 6 0 l l)))))))))) (n 16 0 (n 19 1 (n 8 2 l (n 11 1 l (n 0 2 l (n 6 0 l (n 2 2 l (n 0 0 l (n 1 0 l (n 1 1 l l)))))))) (n 1 0 (n 7 1 (n 5 2 l (n 3 0 l (n 3 1 l (n 5 0 l l)))) (n 22 0 (n 2 0 l (n 0 1 l (n 5 0 l (n 0 2 l (n 2 1 l l))))) (n 22 1 (n 0 0 l (n 5 2 l (n 3 0 l (n 2 2 l (n 0 1 l (n 4 1 l (n 8 0 l l))))))) (n 4 0 (n 5 0 (n 0 1 l (n 0 2 l (n 2 1 l l))) (n 5 1 (n 8 0 l (n 2 1 l (n 6 2 l (n 2 0 l (n 6 1 l (n 3 0 l l)))))) (n 0 0 l l))) (n 2 0 l (n 0 1 l (n 3 0 l (n 0 0 l l)))))))) (n 23 0 (n 6 1 l (n 5 1 l (n 11 2 l (n 8 1 l (n 11 0 l (n 2 1 l (n 4 1 l (n 6 2 l (n 0 2 l (n 3 2 l (n 2 0 l (n 0 0 l l)))))))))))) (n 8 1 l (n 9 1 l (n 11 0 l (n 2 0 l (n 3 1 l (n 3 2 l (n 0 0 l l)))))))))) (n 4 0 (n 8 0 l (n 0 2 l (n 2 0 l (n 0 1 l (n 1 1 l (n 1 2 l (n 3 1 l l))))))) (n 5 0 l (n 0 2 l (n 2 1 l (n 6 0 l (n 2 2 l (n 6 1 l l))))))))) (n 11 0 (n 16 2 l (n 8 1 l (n 15 1 (n 5 1 l (n 1 2 l (n 7 0 l (n 5 0 l (n 10 0 l l))))) (n 22 2 l (n 6 0 (n 0 1 l l) (n 6 1 (n 0 2 l (n 2 0 l l)) (n 3 0 l (n 18 0 l (n 21 0 (n 2 0 l (n 2 1 l (n 3 2 l (n 4 0 l l)))) (n 21 1 (n 2 0 l (n 0 0 l (n 2 1 l l))) (n 0 0 l (n 1 0 l (n 1 1 l l))))))))))))) (n 11 1 (n 10 0 (n 21 0 (n 6 1 l (n 17 1 l (n 2 1 l (n 4 1 l (n 8 2 l (n 9 0 l (n 6 0 l (n 0 1 l (n 0 2 l (n 2 0 l l)))))))))) (n 21 1 (n 2 0 l (n 0 2 l (n 4 1 l (n 5 0 l (n 6 1 l (n 7 1 l (n 1 0 l (n 2 1 l l)))))))) (n 6 0 l (n 6 1 l (n 4 2 l (n 8 0 l (n 0 1 l (n 2 2 l (n 0 0 l l))))))))) (n 4 1 l (n 8 0 l (n 16 1 l (n 16 0 (n 17 0 l (n 20 0 l (n 2 1 l (n 5 1 l (n 8 2 l (n 7 1 l (n 0 2 l (n 6 1 l (n 1 0 l (n 2 0 l l)))))))))) (n 0 0 l l)))))) (n 8 0 (n 9 0 l (n 6 1 l (n 7 0 l (n 2 1 l (n 4 2 l (n 7 2 l (n 1 2 l (n 0 0 l (n 6 0 l (n 3 2 l (n 9 1 l l))))))))))) (n 6 2 l (n 7 1 l (n 9 2 l (n 5 0 l (n 0 2 l (n 3 2 l (n 6 1 l (n 15 2 l (n 1 1 l (n 3 0 l (n 7 0 l (n 4 2 l (n 9 0 l l)))))))))))))))))) (n 14 0 (n 15 1 (n 6 0 (n 16 2 l (n 11 0 l (n 4 2 l (n 5 1 l (n 7 0 l (n 7 1 l (n 3 2 l (n 4 0 l (n 8 2 l (n 2 0 l l)))))))))) (n 6 1 (n 24 0 (n 2 1 (n 1 1 l (n 7 0 l (n 7 1 l l))) (n 5 1 l (n 8 1 l (n 3 0 l (n 1 2 l (n 5 2 l (n 9 1 l (n 8 0 l (n 1 0 l l))))))))) (n 18 0 (n 1 1 l (n 2 1 l (n 2 2 l (n 0 0 l (n 4 1 l (n 3 0 l (n 5 1 l (n 1 2 l (n 7 1 l l))))))))) (n 3 0 (n 7 1 l (n 10 0 l (n 1 0 l (n 2 1 l (n 4 0 l (n 1 1 l (n 4 1 l l))))))) (n 3 1 (n 21 0 (n 2 2 l (n 4 1 l (n 8 0 l (n 4 2 l (n 5 1 l l))))) (n 9 0 (n 5 1 l l) (n 5 0 (n 8 1 l (n 2 0 l (n 2 1 l (n 1 0 l (n 4 0 l l))))) (n 5 1 (n 1 0 l l) (n 2 0 l (n 2 2 l (n 4 0 l l))))))) (n 2 2 l (n 4 1 l (n 5 1 l (n 0 0 l (n 1 0 l l))))))))) (n 21 0 (n 11 1 l (n 10 2 l (n 7 2 l (n 1 2 l (n 4 1 l (n 4 2 l (n 0 0 l l))))))) (n 21 1 (n 4 1 l l) (n 9 0 (n 1 2 l (n 5 2 l (n 1 0 l l))) (n 7 1 l (n 1 0 l (n 1 1 l (n 0 1 l (n 2 0 l l)))))))))) (n 9 0 (n 7 2 l (n 10 2 l (n 8 0 l (n 19 2 l (n 1 1 l (n 8 2 l (n 10 0 l (n 0 0 l (n 0 1 l (n 2 0 l (n 1 0 l l))))))))))) (n 18 0 (n 4 2 l (n 5 2 l (n 7 1 l (n 1 0 l (n 5 1 l (n 0 0 l (n 6 0 l (n 8 2 l (n 0 1 l l))))))))) (n 0 0 (n 11 0 (n 1 1 l (n 1 2 l (n 2 2 l (n 5 0 l (n 5 1 l l))))) (n 11 1 (n 1 0 l (n 2 0 l (n 1 1 l (n 5 0 l l)))) (n 2 1 l (n 4 0 l (n 4 1 l l))))) (n 6 0 (n 2 1 l (n 1 2 l (n 2 2 l (n 4 2 l (n 1 0 l (n 5 0 l l)))))) (n 21 0 (n 1 1 l (n 5 1 l (n 1 0 l l))) (n 21 1 (n 7 2 l (n 8 1 l (n 2 1 l (n 8 0 l (n 1 0 l l))))) (n 11 1 l (n 1 2 l (n 5 1 l (n 4 0 l (n 2 2 l (n 7 0 l (n 4 1 l l)))))))))))))) (n 14 1 (n 11 0 (n 16 1 l (n 8 2 l (n 15 1 (n 22 1 l (n 6 0 (n 0 1 l l) (n 6 1 (n 3 0 l (n 18 0 l (n 21 0 (n 2 0 l (n 2 2 l (n 3 1 l (n 4 0 l l)))) (n 21 1 (n 0 0 l (n 1 0 l (n 1 1 l l))) (n 2 0 l (n 0 0 l (n 2 1 l l))))))) (n 0 1 l (n 2 0 l l))))) (n 5 2 l (n 1 1 l (n 7 0 l (n 5 0 l (n 10 0 l l)))))))) (n 11 1 (n 8 0 (n 9 0 l (n 6 2 l (n 7 0 l (n 2 2 l (n 4 1 l (n 7 1 l (n 1 1 l (n 0 0 l (n 6 0 l (n 3 1 l (n 9 1 l l))))))))))) (n 6 1 l (n 7 2 l (n 9 1 l (n 5 0 l (n 0 1 l (n 3 1 l (n 6 2 l (n 15 1 l (n 1 2 l (n 3 0 l (n 7 0 l (n 4 1 l (n 9 0 l l)))))))))))))) (n 10 0 (n 21 0 (n 6 2 l (n 17 2 l (n 2 2 l (n 4 2 l (n 8 1 l (n 9 0 l (n 6 0 l (n 0 1 l (n 0 2 l (n 2 0 l l)))))))))) (n 21 1 (n 6 0 l (n 6 2 l (n 4 1 l (n 8 0 l (n 0 2 l (n 2 1 l (n 0 0 l l))))))) (n 2 0 l (n 0 1 l (n 4 2 l (n 5 0 l (n 6 2 l (n 7 2 l (n 1 0 l (n 2 1 l l)))))))))) (n 4 2 l (n 8 0 l (n 16 2 l (n 16 0 (n 17 0 l (n 20 0 l (n 2 2 l (n 5 2 l (n 8 1 l (n 7 2 l (n 0 1 l (n 6 2 l (n 1 0 l (n 2 0 l l)))))))))) (n 0 0 l l)))))))) (n 10 0 (n 7 1 (n 25 0 (n 19 1 (n 4 0 (n 8 0 l (n 6 1 l (n 8 2 l (n 9 0 l l)))) (n 4 1 (n 22 0 (n 21 0 (n 3 1 l (n 2 2 l (n 5 2 l (n 6 0 l l)))) (n 21 1 (n 0 0 l (n 2 1 l (n 0 2 l (n 2 2 l (n 3 1 l (n 5 0 l l)))))) (n 0 0 l (n 2 1 l (n 0 2 l (n 2 2 l (n 3 0 l l))))))) (n 3 0 l (n 3 1 l (n 5 0 l l)))) (n 0 1 l (n 2 0 l (n 2 1 l l))))) (n 2 1 l (n 6 0 l (n 0 0 l (n 0 2 l (n 2 2 l (n 5 0 l l))))))) (n 3 0 (n 4 2 l (n 5 0 l (n 5 2 l (n 0 0 l (n 6 0 l l))))) (n 9 0 l (n 15 0 l (n 0 0 l (n 6 1 l (n 2 0 l (n 2 1 l (n 0 1 l l))))))))) (n 11 1 l (n 8 2 l (n 3 0 l (n 5 0 l (n 6 0 l (n 5 2 l (n 1 1 l (n 2 1 l (n 0 0 l (n 9 1 l l))))))))))) (n 16 0 (n 19 1 (n 1 0 (n 7 1 (n 22 0 (n 2 0 l (n 0 2 l (n 5 0 l (n 0 1 l (n 2 1 l l))))) (n 22 1 (n 4 0 (n 5 0 (n 0 1 l (n 0 2 l (n 2 1 l l))) (n 5 1 (n 0 0 l l) (n 8 0 l (n 2 2 l (n 6 1 l (n 2 0 l (n 6 2 l (n 3 0 l l)))))))) (n 2 0 l (n 0 2 l (n 3 0 l (n 0 0 l l))))) (n 0 0 l (n 5 1 l (n 3 0 l (n 2 1 l (n 0 2 l (n 4 2 l (n 8 0 l l))))))))) (n 5 1 l (n 3 0 l (n 3 2 l (n 5 0 l l))))) (n 23 0 (n 6 2 l (n 5 2 l (n 11 1 l (n 8 2 l (n 11 0 l (n 2 2 l (n 4 2 l (n 6 1 l (n 0 1 l (n 3 1 l (n 2 0 l (n 0 0 l l)))))))))))) (n 8 2 l (n 9 2 l (n 5 0 l (n 11 0 l (n 2 0 l (n 3 1 l (n 0 1 l (n 3 0 l l)))))))))) (n 8 1 l (n 11 2 l (n 0 1 l (n 6 0 l (n 2 1 l (n 0 0 l (n 1 0 l (n 1 1 l l))))))))) (n 4 0 (n 8 0 l (n 0 1 l (n 2 0 l (n 0 2 l (n 1 1 l (n 1 2 l (n 3 1 l l))))))) (n 5 0 l (n 0 1 l (n 2 2 l (n 6 0 l (n 2 1 l (n 6 1 l l)))))))))))))
end

theorem vdw_3_3_27 : VDW 3 3 27 :=
  vdw3_of_refuted (by norm_num) 13 (by norm_num)
    (check3_sound (outT_sound 27 134217727 13 (by norm_num)) tree33 _ _ _
      (by decide +kernel))

/-! ## Main results -/

theorem W_2_3 : W 2 3 = 9 := W_eq vdw_2_3_9 not_vdw_2_3_8
theorem W_2_4 : W 2 4 = 35 := W_eq vdw_2_4_35 not_vdw_2_4_34
theorem W_3_3 : W 3 3 = 27 := W_eq vdw_3_3_27 not_vdw_3_3_26

theorem W_2_5_lower : 178 ≤ W 2 5 := lt_W not_vdw_2_5_177
theorem W_2_6_lower : 1132 ≤ W 2 6 := lt_W not_vdw_2_6_1131
theorem W_3_4_lower : 293 ≤ W 3 4 := lt_W not_vdw_3_4_292
theorem W_4_3_lower : 76 ≤ W 4 3 := lt_W not_vdw_4_3_75
theorem W_2_7_lower : 3704 ≤ W 2 7 := lt_W not_vdw_2_7_3703
theorem W_3_5_lower : 2174 ≤ W 3 5 := lt_W not_vdw_3_5_2173
theorem W_4_4_lower : 1049 ≤ W 4 4 := lt_W not_vdw_4_4_1048

/-- `W r k` really is the least `N` such that every `r`-colouring of `{1,…,N}` has a
monochromatic `k`-AP (sanity check of the definition). -/
theorem W_isLeast (r k : ℕ) : IsLeast {N | VDW r k N} (W r k) :=
  ⟨vdw_W r k, fun _ h => W_le h⟩

/-- Summary of the exact values proved here. -/
theorem main : W 2 3 = 9 ∧ W 2 4 = 35 ∧ W 3 3 = 27 := ⟨W_2_3, W_2_4, W_3_3⟩

end VanDerWaerden
