import Mathlib

/-!
# Structural Reductions and Sharp Periodicity Certificates for Finite Octal Games (MATH-10110)

This file formalizes structural reductions and exact periodicity criteria for Guy & Smith's
(1956) open problem on the eventual periodicity of the Sprague–Grundy nim-sequences of finite
octal games (`MATH-10110`):

1. **Exact Guy–Smith Octal Game Semantics (`octalOptions`, `mexFinset`, `grundy`):**
   Formalizes any finite octal game `0.d₁d₂…dₖ` (`rules : List (Fin 8)`) via its Sprague–Grundy
   function `grundy rules : ℕ → ℕ`.

2. **Complete Resolution of Non-Splitting Finite Octal Games
   (`nonSplitting_bounded`, `nonSplitting_eventually_periodic`):**
   Every finite octal game whose digits carry no bit-2 splitting rule (`∀ d ∈ rules, d.val < 4`,
   i.e. all `4^k` subtraction-type octal games) satisfies `grundy rules n ≤ rules.length` for
   all `n` and is unconditionally eventually periodic with `n₀ ≥ 1`, `p ≥ 1`, and
   `n₀ + p ≤ 1 + (rules.length + 1) ^ rules.length`. Thus `MATH-10110` reduces completely to
   splitting octal games (`∃ d ∈ rules, 4 ≤ d.val`).

3. **Sharp Guy–Smith Periodicity Certificate Theorem & Boundary Counterexample
   (`guy_smith_periodicity`, `guy_smith_periodicity_general`, `threshold_counterexample_04`):**
   For any finite octal game `rules` of length `k`, if `n₀ ≥ 1`, `p ≥ 1`, and
   `grundy rules (n + p) = grundy rules n` for all `n₀ ≤ n < 2 * n₀ + p + k - 1`, then
   `grundy rules (n + p) = grundy rules n` for all `n ≥ n₀`. We prove the general threshold
   `2 * max n₀ 1 + p + k - 1` for all `n₀ ≥ 0`, and formally exhibit octal game `0.4`
   (`rules = [4]`, `n₀ = 0`, `p = 1`) as a sharp boundary counterexample showing that the
   naive `2 * n₀ + p + k` window fails at `n₀ = 0`.

4. **Exact Pair-XOR Equivalence (`eventuallyPeriodic_iff_bounded_and_pairXorPeriodic`):**
   `EventuallyPeriodic (grundy rules)` holds if and only if `grundy rules` is bounded and the
   2-heap pair-XOR option sequence `m ↦ {g(a) ⊕ g(b) | a + b = m, a,b ≥ 1}` is eventually
   periodic.

5. **Exact Cousin Shift Equivalences (`grundy_04_eq_shift_007`, `grundy_06_eq_shift_037`):**
   Formally proves `∀ n, grundy [4] (n + 1) = grundy [0, 7] n` (linking `0.4` to Dawson's
   Kayles `0.07`) and `∀ n, grundy [6] (n + 1) = grundy [3, 7] n` (reducing the open octal game
   `0.6` to `0.37`).

6. **Verified Benchmark Periodicity Certificates (`periodic_035`, `periodic_007`, `periodic_04`,
   `periodic_077`):**
   Certifies eventual periodicity in Lean's kernel (no `native_decide`) for `0.35` (`n₀=1, p=6`),
   Dawson's Kayles `0.07` (`n₀=53, p=34`), `0.4` (`n₀=54, p=34`), and Kayles `0.77`
   (`n₀=71, p=12`).
-/

namespace OctalGames

open Finset

/-! ### 1. Computable `mex` and Octal Game Definitions -/

/-- Whether octal digit `d : Fin 8` allows splitting into `b` non-empty heaps (`b ∈ {0, 1, 2}`). -/
def hasBit (d : Fin 8) (b : ℕ) : Bool :=
  (d.val / 2 ^ b) % 2 == 1

lemma hasBit_zero_iff (d : Fin 8) : hasBit d 0 = true ↔ d.val % 2 = 1 := by
  simp [hasBit]

lemma hasBit_one_iff (d : Fin 8) : hasBit d 1 = true ↔ (d.val / 2) % 2 = 1 := by
  simp [hasBit]

lemma hasBit_two_iff (d : Fin 8) : hasBit d 2 = true ↔ (d.val / 4) % 2 = 1 := by
  simp [hasBit]

lemma not_hasBit_two_of_lt_four {d : Fin 8} (hd : d.val < 4) : hasBit d 2 = false := by
  simp [hasBit, Nat.div_eq_of_lt hd]

/-- Computable helper for minimum excluded natural number starting from `k`. -/
def mexFrom (S : Finset ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 => if k ∈ S then mexFrom S (k + 1) fuel else k

/-- Minimum excluded natural number (`mex`) of a finite set `S : Finset ℕ`. -/
def mexFinset (S : Finset ℕ) : ℕ :=
  mexFrom S 0 (S.card + 1)

lemma mexFrom_spec (S : Finset ℕ) : ∀ (fuel k : ℕ),
    (S.filter (k ≤ ·)).card < fuel →
    mexFrom S k fuel ∉ S ∧
    (∀ y, k ≤ y → y < mexFrom S k fuel → y ∈ S) ∧
    mexFrom S k fuel ≤ k + (S.filter (k ≤ ·)).card
  | 0, k, hlt => by omega
  | fuel + 1, k, hlt => by
    unfold mexFrom
    by_cases hk : k ∈ S
    · rw [if_pos hk]
      have hsub : S.filter (k + 1 ≤ ·) ⊆ (S.filter (k ≤ ·)).erase k := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
        exact ⟨by omega, hx.1, by omega⟩
      have hmem : k ∈ S.filter (k ≤ ·) := Finset.mem_filter.mpr ⟨hk, le_rfl⟩
      have hcard_lt : (S.filter (k + 1 ≤ ·)).card < (S.filter (k ≤ ·)).card := by
        calc (S.filter (k + 1 ≤ ·)).card
            ≤ ((S.filter (k ≤ ·)).erase k).card := Finset.card_le_card hsub
          _ = (S.filter (k ≤ ·)).card - 1 := Finset.card_erase_of_mem hmem
          _ < (S.filter (k ≤ ·)).card := Nat.sub_lt (Finset.card_pos.mpr ⟨k, hmem⟩) Nat.zero_lt_one
      have ih := mexFrom_spec S fuel (k + 1) (lt_of_lt_of_le hcard_lt (Nat.le_of_lt_succ hlt))
      refine ⟨ih.1, ?_, by omega⟩
      intro y hy1 hy2
      rcases eq_or_lt_of_le hy1 with rfl | hlt_y
      · exact hk
      · exact ih.2.1 y hlt_y hy2
    · rw [if_neg hk]
      refine ⟨hk, ?_, Nat.le_add_right _ _⟩
      intro y hy1 hy2
      omega

lemma mexFinset_not_mem (S : Finset ℕ) : mexFinset S ∉ S := by
  have hlt : (S.filter (0 ≤ ·)).card < S.card + 1 := by
    have : S.filter (0 ≤ ·) = S := by ext x; simp
    rw [this]; omega
  exact (mexFrom_spec S (S.card + 1) 0 hlt).1

lemma mem_of_lt_mexFinset {S : Finset ℕ} {y : ℕ} (hy : y < mexFinset S) : y ∈ S := by
  have hlt : (S.filter (0 ≤ ·)).card < S.card + 1 := by
    have : S.filter (0 ≤ ·) = S := by ext x; simp
    rw [this]; omega
  exact (mexFrom_spec S (S.card + 1) 0 hlt).2.1 y (Nat.zero_le y) hy

lemma mexFinset_le_card (S : Finset ℕ) : mexFinset S ≤ S.card := by
  have hlt : (S.filter (0 ≤ ·)).card < S.card + 1 := by
    have : S.filter (0 ≤ ·) = S := by ext x; simp
    rw [this]; omega
  have h1 := (mexFrom_spec S (S.card + 1) 0 hlt).2.2
  have h2 : (S.filter (0 ≤ ·)).card = S.card := by
    congr 1; ext x; simp
  unfold mexFinset
  rw [h2] at h1
  omega

lemma mexFinset_unique {S : Finset ℕ} {m : ℕ} (hm : m ∉ S) (hlt : ∀ y < m, y ∈ S) :
    mexFinset S = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact mexFinset_not_mem S (hlt _ h1)
  · exact hm (mem_of_lt_mexFinset h2)

/-- Pair-XOR set `{g(a) ^^^ g(b) | a + b = m, a ≥ 1, b ≥ 1}`. -/
def pairXorFinset (g : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  ((Finset.range m).filter (1 ≤ ·)).image (fun a => g a ^^^ g (m - a))

lemma mem_pairXorFinset_iff {g : ℕ → ℕ} {m x : ℕ} :
    x ∈ pairXorFinset g m ↔ ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b = m ∧ g a ^^^ g b = x := by
  simp only [pairXorFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨a, ⟨ham, ha1⟩, rfl⟩
    exact ⟨a, m - a, ha1, by omega, by omega, rfl⟩
  · rintro ⟨a, b, ha1, hb1, hab, rfl⟩
    refine ⟨a, ⟨by omega, ha1⟩, ?_⟩
    rw [show m - a = b by omega]

lemma mem_pairXorFinset_congr {g₁ g₂ : ℕ → ℕ} {m : ℕ}
    (h : ∀ a, 1 ≤ a → a < m → g₁ a = g₂ a) :
    pairXorFinset g₁ m = pairXorFinset g₂ m := by
  ext x
  simp only [mem_pairXorFinset_iff]
  constructor <;> rintro ⟨a, b, ha, hb, hab, hx⟩ <;> refine ⟨a, b, ha, hb, hab, ?_⟩
  · rw [← h a ha (by omega), ← h b hb (by omega), hx]
  · rw [h a ha (by omega), h b hb (by omega), hx]

/-- Set of Sprague–Grundy values reachable in one move from heap size `n` in octal game
`rules = [d₁, …, dₖ]`, relative to a ground function `g : ℕ → ℕ`. -/
def digitOptions (g : ℕ → ℕ) (n i : ℕ) (d : Fin 8) : Finset ℕ :=
  (if hasBit d 0 && n == i then {0} else ∅) ∪
  (if hasBit d 1 && i < n then {g (n - i)} else ∅) ∪
  (if hasBit d 2 && i + 1 < n then pairXorFinset g (n - i) else ∅)

def octalOptionsAux (g : ℕ → ℕ) (n : ℕ) : ℕ → List (Fin 8) → Finset ℕ
  | _, [] => ∅
  | i, d :: ds => digitOptions g n i d ∪ octalOptionsAux g n (i + 1) ds

/-- Option set `O(n)` from a heap of size `n` in finite octal game `0.d₁…dₖ`. -/
def octalOptions (rules : List (Fin 8)) (g : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  octalOptionsAux g n 1 rules

lemma mem_digitOptions_iff {g : ℕ → ℕ} {n i : ℕ} {d : Fin 8} {x : ℕ} :
    x ∈ digitOptions g n i d ↔
      (hasBit d 0 = true ∧ n = i ∧ x = 0) ∨
      (hasBit d 1 = true ∧ i < n ∧ g (n - i) = x) ∨
      (hasBit d 2 = true ∧ i + 1 < n ∧ ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b = n - i ∧ g a ^^^ g b = x) := by
  unfold digitOptions
  simp only [Finset.mem_union, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ((h0 | h1) | h2)
    · split_ifs at h0 with hc
      · simp only [Finset.mem_singleton] at h0
        exact Or.inl ⟨hc.1, hc.2, h0⟩
      · simp at h0
    · split_ifs at h1 with hc
      · simp only [Finset.mem_singleton] at h1
        exact Or.inr (Or.inl ⟨hc.1, hc.2, h1.symm⟩)
      · simp at h1
    · split_ifs at h2 with hc
      · exact Or.inr (Or.inr ⟨hc.1, hc.2, mem_pairXorFinset_iff.mp h2⟩)
      · simp at h2
  · rintro (⟨hb, hn, rfl⟩ | ⟨hb, hn, rfl⟩ | ⟨hb, hn, hpx⟩)
    · left; left; rw [if_pos ⟨hb, hn⟩]; simp
    · left; right; rw [if_pos ⟨hb, hn⟩]; simp
    · right; rw [if_pos ⟨hb, hn⟩]; exact mem_pairXorFinset_iff.mpr hpx

lemma mem_octalOptionsAux_iff {g : ℕ → ℕ} {n : ℕ} :
    ∀ (start : ℕ) (ds : List (Fin 8)) {x : ℕ},
    x ∈ octalOptionsAux g n start ds ↔
      ∃ (idx : ℕ) (h : idx < ds.length), x ∈ digitOptions g n (start + idx) ds[idx]
  | start, [], x => by simp [octalOptionsAux]
  | start, d :: ds, x => by
    simp only [octalOptionsAux, Finset.mem_union, mem_octalOptionsAux_iff (start + 1) ds]
    constructor
    · rintro (h | ⟨idx, hlt, hmem⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
      · refine ⟨idx + 1, Nat.succ_lt_succ hlt, ?_⟩
        rw [show start + (idx + 1) = start + 1 + idx by omega]
        exact hmem
    · rintro ⟨idx, hlt, hmem⟩
      cases idx with
      | zero => exact Or.inl (by simpa using hmem)
      | succ k =>
        right
        refine ⟨k, Nat.lt_of_succ_lt_succ hlt, ?_⟩
        rw [show start + 1 + k = start + (k + 1) by omega]
        exact hmem

lemma mem_octalOptions_iff {rules : List (Fin 8)} {g : ℕ → ℕ} {n x : ℕ} :
    x ∈ octalOptions rules g n ↔
      ∃ (idx : ℕ) (h : idx < rules.length), x ∈ digitOptions g n (idx + 1) rules[idx] := by
  unfold octalOptions
  rw [mem_octalOptionsAux_iff]
  simp only [Nat.add_comm 1]

lemma octalOptions_congr {rules : List (Fin 8)} {g₁ g₂ : ℕ → ℕ} {n : ℕ}
    (h : ∀ m, m < n → g₁ m = g₂ m) :
    octalOptions rules g₁ n = octalOptions rules g₂ n := by
  ext x
  simp only [mem_octalOptions_iff, mem_digitOptions_iff]
  constructor <;> rintro ⟨idx, hidx, H⟩ <;> refine ⟨idx, hidx, ?_⟩
  · rcases H with ⟨hb, hn, rfl⟩ | ⟨hb, hn, rfl⟩ | ⟨hb, hn, a, b, ha, hb', hab, rfl⟩
    · exact Or.inl ⟨hb, hn, rfl⟩
    · exact Or.inr (Or.inl ⟨hb, hn, (h (n - (idx + 1)) (by omega)).symm⟩)
    · exact Or.inr (Or.inr ⟨hb, hn, a, b, ha, hb', hab,
        by rw [h a (by omega), h b (by omega)]⟩)
  · rcases H with ⟨hb, hn, rfl⟩ | ⟨hb, hn, rfl⟩ | ⟨hb, hn, a, b, ha, hb', hab, rfl⟩
    · exact Or.inl ⟨hb, hn, rfl⟩
    · exact Or.inr (Or.inl ⟨hb, hn, h (n - (idx + 1)) (by omega)⟩)
    · exact Or.inr (Or.inr ⟨hb, hn, a, b, ha, hb', hab,
        by rw [h a (by omega), h b (by omega)]⟩)

/-- Auxiliary step for defining `grundy rules` by strong recursion on `ℕ`. -/
noncomputable def grundyAux (rules : List (Fin 8)) (n : ℕ) (f : ∀ m, m < n → ℕ) : ℕ :=
  mexFinset (octalOptions rules (fun m => if h : m < n then f m h else 0) n)

/-- Sprague–Grundy nim-sequence `g(n)` of a finite octal game `0.d₁…dₖ`. -/
noncomputable def grundy (rules : List (Fin 8)) (n : ℕ) : ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ) n (grundyAux rules)

theorem grundy_eq (rules : List (Fin 8)) (n : ℕ) :
    grundy rules n = mexFinset (octalOptions rules (grundy rules) n) := by
  change Nat.strongRecOn (motive := fun _ => ℕ) n (grundyAux rules) = _
  rw [Nat.strongRecOn_eq]
  unfold grundyAux
  congr 1
  apply octalOptions_congr
  intro m hm
  rw [dif_pos hm]
  rfl

/-- Eventual periodicity predicate for a sequence `g : ℕ → α`. -/
def EventuallyPeriodic {α : Type*} (g : ℕ → α) : Prop :=
  ∃ n₀ p, 1 ≤ p ∧ ∀ n, n₀ ≤ n → g (n + p) = g n

/-! ### 2. Complete Resolution of Non-Splitting Finite Octal Games -/

/-- When a finite octal game has no bit-2 splitting moves (`∀ d ∈ rules, d.val < 4`),
every heap's option set has cardinality at most `rules.length`. -/
lemma nonSplitting_card_octalOptions_le {rules : List (Fin 8)}
    (hns : ∀ d ∈ rules, d.val < 4) (g : ℕ → ℕ) (n : ℕ) :
    (octalOptions rules g n).card ≤ rules.length := by
  have haux : ∀ (start : ℕ) (ds : List (Fin 8)),
      (∀ d ∈ ds, d.val < 4) →
      (octalOptionsAux g n start ds).card ≤ ds.length := by
    intro start ds
    induction ds generalizing start with
    | nil => intro _; simp [octalOptionsAux]
    | cons d ds ih =>
      intro hds
      have hd : d.val < 4 := hds d (by simp)
      have hds' : ∀ e ∈ ds, e.val < 4 := fun e he => hds e (by simp [he])
      have hdig : (digitOptions g n start d).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [mem_digitOptions_iff] at hx hy
        rw [not_hasBit_two_of_lt_four hd] at hx hy
        rcases hx with ⟨_, hxn, rfl⟩ | ⟨_, hxn, rfl⟩ | ⟨hb2, _⟩ <;>
        rcases hy with ⟨_, hyn, rfl⟩ | ⟨_, hyn, rfl⟩ | ⟨hb2', _⟩
        · rfl
        · omega
        · simp at hb2'
        · omega
        · rfl
        · simp at hb2'
        · simp at hb2
        · simp at hb2
        · simp at hb2
      have hsub := Finset.card_union_le (digitOptions g n start d) (octalOptionsAux g n (start + 1) ds)
      have ih' := ih (start + 1) hds'
      simp only [octalOptionsAux, List.length_cons]
      omega
  exact haux 1 rules hns

/-- **Boundedness of Non-Splitting Octal Games:**
If `∀ d ∈ rules, d.val < 4`, then `grundy rules n ≤ rules.length` for all `n : ℕ`. -/
theorem nonSplitting_bounded {rules : List (Fin 8)}
    (hns : ∀ d ∈ rules, d.val < 4) (n : ℕ) :
    grundy rules n ≤ rules.length := by
  rw [grundy_eq]
  exact (mexFinset_le_card _).trans (nonSplitting_card_octalOptions_le hns _ n)

/-- **Window Determinism for Non-Splitting Octal Games (`n > k`):**
For any non-splitting octal game of length `k`, `grundy rules n` for `n > k` depends only on
the preceding `k` values `(grundy rules (n - 1), …, grundy rules (n - k))`. -/
lemma nonSplitting_step_determined {rules : List (Fin 8)}
    (hns : ∀ d ∈ rules, d.val < 4) {n m : ℕ}
    (hn : rules.length < n) (hm : rules.length < m)
    (hwin : ∀ j : Fin rules.length,
      grundy rules (n - (j.val + 1)) = grundy rules (m - (j.val + 1))) :
    grundy rules n = grundy rules m := by
  rw [grundy_eq, grundy_eq]
  congr 1
  ext x
  simp only [mem_octalOptions_iff, mem_digitOptions_iff]
  have hno2 : ∀ idx (h : idx < rules.length), hasBit rules[idx] 2 = false :=
    fun idx h => not_hasBit_two_of_lt_four (hns _ (List.getElem_mem h))
  constructor <;> rintro ⟨idx, hidx, H⟩ <;> refine ⟨idx, hidx, ?_⟩
  · rcases H with ⟨_, hni, _⟩ | ⟨hb, _, rfl⟩ | ⟨hb2, _⟩
    · omega
    · refine Or.inr (Or.inl ⟨hb, by omega, ?_⟩)
      exact (hwin ⟨idx, hidx⟩).symm
    · rw [hno2 idx hidx] at hb2; contradiction
  · rcases H with ⟨_, hmi, _⟩ | ⟨hb, _, rfl⟩ | ⟨hb2, _⟩
    · omega
    · refine Or.inr (Or.inl ⟨hb, by omega, ?_⟩)
      exact hwin ⟨idx, hidx⟩
    · rw [hno2 idx hidx] at hb2; contradiction

/-- **Complete Resolution of All Non-Splitting Finite Octal Games:**
Every finite octal game without bit-2 splitting moves (`∀ d ∈ rules, d.val < 4`) is
unconditionally eventually periodic, with `n₀ ≥ 1`, `p ≥ 1`, and
`n₀ + p ≤ 1 + (rules.length + 1) ^ rules.length`.
Thus `MATH-10110` reduces completely to splitting finite octal games (`∃ d ∈ rules, 4 ≤ d.val`). -/
theorem nonSplitting_eventually_periodic {rules : List (Fin 8)}
    (hns : ∀ d ∈ rules, d.val < 4) :
    ∃ n₀ p, 1 ≤ n₀ ∧ 1 ≤ p ∧ n₀ + p ≤ 1 + (rules.length + 1) ^ rules.length ∧
      ∀ n, n₀ ≤ n → grundy rules (n + p) = grundy rules n := by
  set k := rules.length
  let state : ℕ → (Fin k → Fin (k + 1)) := fun t j =>
    ⟨grundy rules (t + j.val + 1), Nat.lt_succ_of_le (nonSplitting_bounded hns _)⟩
  have hcard : Fintype.card (Fin k → Fin (k + 1)) < Fintype.card (Fin ((k + 1) ^ k + 1)) := by
    simp [Fintype.card_pi, Fintype.card_fin]
  obtain ⟨a, b, hab, hst⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin ((k + 1) ^ k + 1) => state t.val) hcard
  have hsplit : ∃ u v : Fin ((k + 1) ^ k + 1), u.val < v.val ∧ state u.val = state v.val := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, hlt, hst⟩
    · exact ⟨b, a, hgt, hst.symm⟩
  rcases hsplit with ⟨u, v, huv, heq⟩
  refine ⟨u.val + 1, v.val - u.val, by omega, by omega, by omega, ?_⟩
  have hbase : ∀ j : Fin k,
      grundy rules ((u.val + 1 + (v.val - u.val)) + j.val) =
      grundy rules ((u.val + 1) + j.val) := by
    intro j
    have hcon := congrFun heq j
    simp only [state, Fin.ext_iff] at hcon
    rw [show u.val + 1 + (v.val - u.val) + j.val = v.val + j.val + 1 by omega,
        show u.val + 1 + j.val = u.val + j.val + 1 by omega]
    exact hcon.symm
  -- Prove by strong induction on `d = n - (u.val + 1)` that `g(n + p) = g(n)`.
  have hstep_all : ∀ d : ℕ,
      grundy rules (u.val + 1 + d + (v.val - u.val)) = grundy rules (u.val + 1 + d) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hdk : d < k
      · rw [show u.val + 1 + d + (v.val - u.val) = u.val + 1 + (v.val - u.val) + d by omega]
        exact hbase ⟨d, hdk⟩
      · have hge : k ≤ d := le_of_not_gt hdk
        apply nonSplitting_step_determined hns (by omega) (by omega)
        intro j
        have h1 : u.val + 1 + d + (v.val - u.val) - (j.val + 1) =
            u.val + 1 + (d - (j.val + 1)) + (v.val - u.val) := by omega
        have h2 : u.val + 1 + d - (j.val + 1) = u.val + 1 + (d - (j.val + 1)) := by omega
        rw [h1, h2]
        exact ih (d - (j.val + 1)) (by omega)
  intro n hn
  have h1 := hstep_all (n - (u.val + 1))
  rw [show u.val + 1 + (n - (u.val + 1)) = n by omega] at h1
  exact h1

/-! ### 3. Sharp Guy–Smith Periodicity Certificate Theorem & Counterexample -/

/-- **General Sharp Guy–Smith Periodicity Certificate Theorem (for all `n₀ ≥ 0`):**
For any finite octal game `rules` of length `k = rules.length`, any `n₀ ≥ 0` and `p ≥ 1`:
if `grundy rules (n + p) = grundy rules n` for all `n` with
`n₀ ≤ n < 2 * max n₀ 1 + p + k - 1`, then `grundy rules (n + p) = grundy rules n` for all `n ≥ n₀`. -/
theorem guy_smith_periodicity_general (rules : List (Fin 8)) {n₀ p : ℕ} (hp : 1 ≤ p)
    (hwin : ∀ n, n₀ ≤ n → n < 2 * max n₀ 1 + p + rules.length - 1 →
      grundy rules (n + p) = grundy rules n) :
    ∀ n, n₀ ≤ n → grundy rules (n + p) = grundy rules n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn₀
    by_cases hlt : n < 2 * max n₀ 1 + p + rules.length - 1
    · exact hwin n hn₀ hlt
    have hge : 2 * max n₀ 1 + p + rules.length - 1 ≤ n := le_of_not_gt hlt
    rw [grundy_eq, grundy_eq]
    congr 1
    ext x
    simp only [mem_octalOptions_iff, mem_digitOptions_iff]
    constructor <;> rintro ⟨idx, hidx, H⟩ <;> refine ⟨idx, hidx, ?_⟩
    · -- Direction `n + p -> n`
      rcases H with ⟨_, hni, _⟩ | ⟨hb, hlt_in, rfl⟩ | ⟨hb, hlt_in, a', b', ha', hb', hab, rfl⟩
      · have : rules.length < n + p := by omega
        omega
      · refine Or.inr (Or.inl ⟨hb, by omega, ?_⟩)
        have hm_ge : n₀ ≤ n - (idx + 1) := by omega
        have hm_lt : n - (idx + 1) < n := by omega
        rw [show n + p - (idx + 1) = n - (idx + 1) + p by omega]
        exact (ih _ hm_lt hm_ge).symm
      · have hsum : 2 * max n₀ 1 + 2 * p - 1 ≤ a' + b' := by omega
        have hsplit_ge : max n₀ 1 + p ≤ a' ∨ max n₀ 1 + p ≤ b' := by omega
        rcases hsplit_ge with ha_big | hb_big
        · refine Or.inr (Or.inr ⟨hb, by omega, a' - p, b', by omega, hb', by omega, ?_⟩)
          have hm_ge : n₀ ≤ a' - p := by omega
          have hm_lt : a' - p < n := by omega
          have heq := ih (a' - p) hm_lt hm_ge
          rw [show a' - p + p = a' by omega] at heq
          rw [heq]
        · refine Or.inr (Or.inr ⟨hb, by omega, a', b' - p, ha', by omega, by omega, ?_⟩)
          have hm_ge : n₀ ≤ b' - p := by omega
          have hm_lt : b' - p < n := by omega
          have heq := ih (b' - p) hm_lt hm_ge
          rw [show b' - p + p = b' by omega] at heq
          rw [heq]
    · -- Direction `n -> n + p`
      rcases H with ⟨_, hni, _⟩ | ⟨hb, hlt_in, rfl⟩ | ⟨hb, hlt_in, a, b, ha, hb', hab, rfl⟩
      · omega
      · refine Or.inr (Or.inl ⟨hb, by omega, ?_⟩)
        have hm_ge : n₀ ≤ n - (idx + 1) := by omega
        have hm_lt : n - (idx + 1) < n := by omega
        rw [show n + p - (idx + 1) = n - (idx + 1) + p by omega]
        exact ih _ hm_lt hm_ge
      · have hsum : 2 * max n₀ 1 - 1 ≤ a + b := by omega
        have hsplit_ge : max n₀ 1 ≤ a ∨ max n₀ 1 ≤ b := by omega
        rcases hsplit_ge with ha_big | hb_big
        · refine Or.inr (Or.inr ⟨hb, by omega, a + p, b, by omega, hb', by omega, ?_⟩)
          have hm_ge : n₀ ≤ a := by omega
          have hm_lt : a < n := by omega
          rw [ih a hm_lt hm_ge]
        · refine Or.inr (Or.inr ⟨hb, by omega, a, b + p, ha, by omega, by omega, ?_⟩)
          have hm_ge : n₀ ≤ b := by omega
          have hm_lt : b < n := by omega
          rw [ih b hm_lt hm_ge]

/-- **Standard Guy–Smith Periodicity Certificate Theorem (`n₀ ≥ 1`):**
If `n₀ ≥ 1`, `p ≥ 1`, and `grundy rules (n + p) = grundy rules n` for all
`n₀ ≤ n < 2 * n₀ + p + rules.length - 1`, then `grundy rules (n + p) = grundy rules n`
for all `n ≥ n₀`. -/
theorem guy_smith_periodicity (rules : List (Fin 8)) {n₀ p : ℕ}
    (hn₀ : 1 ≤ n₀) (hp : 1 ≤ p)
    (hwin : ∀ n, n₀ ≤ n → n < 2 * n₀ + p + rules.length - 1 →
      grundy rules (n + p) = grundy rules n) :
    ∀ n, n₀ ≤ n → grundy rules (n + p) = grundy rules n := by
  apply guy_smith_periodicity_general rules hp
  intro n h1 h2
  rw [max_eq_left hn₀] at h2
  exact hwin n h1 h2

/-! ### 4. Fast Verified Dynamic Programming & Concrete Octal Game Evaluations -/

/-- Fast `O(n)` step collecting all move options from reversed prefix `[g(n-1), …, g(0)]`. -/
def collectOptsList : List (Fin 8) → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | d :: ds, g_rem :: rest =>
    let o0 := if hasBit d 0 && rest.isEmpty then [0] else []
    let o1 := if hasBit d 1 && !rest.isEmpty then [g_rem] else []
    let o2 := if hasBit d 2 && !rest.isEmpty then
                List.zipWith (· ^^^ ·) ((rest.reverse.drop 1).take (rest.length / 2)) rest
              else []
    o0 ++ o1 ++ o2 ++ collectOptsList ds rest

def memNat (k : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => cond (Nat.beq k x) true (memNat k xs)

lemma memNat_eq_true_iff (k : ℕ) : ∀ l : List ℕ, memNat k l = true ↔ k ∈ l
  | [] => by simp [memNat]
  | x :: xs => by
    simp only [memNat, List.mem_cons]
    cases h : Nat.beq k x
    · simp [Nat.ne_of_beq_eq_false h, memNat_eq_true_iff k xs]
    · simp [Nat.eq_of_beq_eq_true h]

def mexFromList (opts : List ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 => if memNat k opts then mexFromList opts (k + 1) fuel else k

def mexList (opts : List ℕ) : ℕ :=
  mexFromList opts 0 (opts.length + 1)

/-- Computes `[g(N - 1), g(N - 2), …, g(0)]` in `O(N²)` kernel steps. -/
def grundyRev (rules : List (Fin 8)) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let rev := grundyRev rules n
    mexList (collectOptsList rules rev) :: rev

lemma grundyRev_length (rules : List (Fin 8)) : ∀ N, (grundyRev rules N).length = N
  | 0 => rfl
  | n + 1 => by simp [grundyRev, grundyRev_length rules n]

lemma mexFromList_eq_mexFrom (opts : List ℕ) :
    ∀ k fuel, mexFromList opts k fuel = mexFrom opts.toFinset k fuel
  | k, 0 => rfl
  | k, fuel + 1 => by
    simp only [mexFromList, mexFrom]
    by_cases hk : k ∈ opts
    · have hm : memNat k opts = true := (memNat_eq_true_iff k opts).mpr hk
      rw [if_pos hm, if_pos (List.mem_toFinset.mpr hk), mexFromList_eq_mexFrom opts (k + 1) fuel]
    · have hm : memNat k opts ≠ true := fun h => hk ((memNat_eq_true_iff k opts).mp h)
      rw [if_neg hm, if_neg (fun h => hk (List.mem_toFinset.mp h))]

lemma mexList_eq_mexFinset (opts : List ℕ) :
    mexList opts = mexFinset opts.toFinset := by
  symm
  apply mexFinset_unique
  · have hlt : (opts.toFinset.filter (0 ≤ ·)).card < opts.length + 1 := by
      have hsub : opts.toFinset.filter (0 ≤ ·) ⊆ opts.toFinset := Finset.filter_subset _ _
      calc (opts.toFinset.filter (0 ≤ ·)).card
          ≤ opts.toFinset.card := Finset.card_le_card hsub
        _ ≤ opts.length := List.toFinset_card_le opts
        _ < opts.length + 1 := Nat.lt_succ_self _
    have h := (mexFrom_spec opts.toFinset (opts.length + 1) 0 hlt).1
    simpa [mexList, mexFromList_eq_mexFrom] using h
  · intro y hy
    have hlt : (opts.toFinset.filter (0 ≤ ·)).card < opts.length + 1 := by
      have hsub : opts.toFinset.filter (0 ≤ ·) ⊆ opts.toFinset := Finset.filter_subset _ _
      calc (opts.toFinset.filter (0 ≤ ·)).card
          ≤ opts.toFinset.card := Finset.card_le_card hsub
        _ ≤ opts.length := List.toFinset_card_le opts
        _ < opts.length + 1 := Nat.lt_succ_self _
    have h := (mexFrom_spec opts.toFinset (opts.length + 1) 0 hlt).2.1 y (Nat.zero_le y)
    unfold mexList at hy
    rw [mexFromList_eq_mexFrom] at hy
    exact h hy

lemma mem_zipWith_reverse_drop_iff {g : ℕ → ℕ} :
    ∀ (rest : List ℕ), (∀ j (h : j < rest.length), rest[j] = g (rest.length - 1 - j)) →
    ∀ x, x ∈ List.zipWith (· ^^^ ·) ((rest.reverse.drop 1).take (rest.length / 2)) rest ↔
      ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b = rest.length ∧ g a ^^^ g b = x := by
  intro rest hrest x
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    simp only [List.length_zipWith, List.length_take, List.length_drop, List.length_reverse] at hidx
    have hidx1 : idx < ((rest.reverse.drop 1).take (rest.length / 2)).length := by
      simp only [List.length_take, List.length_drop, List.length_reverse]; omega
    have hidx2 : idx < rest.length := by omega
    rw [List.getElem_zipWith]
    simp only [List.getElem_take, List.getElem_drop, List.getElem_reverse]
    have hA : rest[rest.length - 1 - (1 + idx)] = g (1 + idx) := by
      rw [hrest (rest.length - 1 - (1 + idx)) (by omega)]
      congr 1; omega
    have hB : rest[idx] = g (rest.length - 1 - idx) := hrest idx hidx2
    refine ⟨1 + idx, rest.length - 1 - idx, by omega, by omega, by omega, ?_⟩
    rw [hA, hB]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    by_cases hhalf : a ≤ rest.length / 2
    · have hlen : a - 1 < (List.zipWith (· ^^^ ·) ((rest.reverse.drop 1).take (rest.length / 2)) rest).length := by
        simp only [List.length_zipWith, List.length_take, List.length_drop, List.length_reverse]; omega
      refine ⟨a - 1, hlen, ?_⟩
      rw [List.getElem_zipWith]
      simp only [List.getElem_take, List.getElem_drop, List.getElem_reverse]
      have hA : rest[rest.length - 1 - (1 + (a - 1))] = g a := by
        rw [hrest _ (by omega)]; congr 1; omega
      have hB : rest[a - 1] = g b := by
        rw [hrest (a - 1) (by omega)]; congr 1; omega
      rw [hA, hB]
    · have hb_half : b ≤ rest.length / 2 := by omega
      have hlen : b - 1 < (List.zipWith (· ^^^ ·) ((rest.reverse.drop 1).take (rest.length / 2)) rest).length := by
        simp only [List.length_zipWith, List.length_take, List.length_drop, List.length_reverse]; omega
      refine ⟨b - 1, hlen, ?_⟩
      rw [List.getElem_zipWith]
      simp only [List.getElem_take, List.getElem_drop, List.getElem_reverse]
      have hA : rest[rest.length - 1 - (1 + (b - 1))] = g b := by
        rw [hrest _ (by omega)]; congr 1; omega
      have hB : rest[b - 1] = g a := by
        rw [hrest (b - 1) (by omega)]; congr 1; omega
      rw [hA, hB, Nat.xor_comm]

lemma mem_collectOptsList_iff_aux {g : ℕ → ℕ} :
    ∀ (start : ℕ) (ds : List (Fin 8)) (rev : List ℕ),
    1 ≤ start →
    (∀ j (h : j < rev.length), rev[j] = g (rev.length - 1 - j)) →
    ∀ x, x ∈ collectOptsList ds rev ↔
      x ∈ octalOptionsAux g (start + rev.length - 1) start ds := by
  intro start ds
  induction ds generalizing start with
  | nil =>
    intro rev _ _ x
    simp [collectOptsList, octalOptionsAux]
  | cons d ds ih =>
    intro rev hstart hrev x
    cases rev with
    | nil =>
      simp only [collectOptsList, List.not_mem_nil, false_iff, List.length_nil, add_zero]
      intro hmem
      rw [mem_octalOptionsAux_iff] at hmem
      rcases hmem with ⟨idx, _, hdig⟩
      rw [mem_digitOptions_iff] at hdig
      rcases hdig with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega
    | cons g_rem rest =>
      have hrest : ∀ j (h : j < rest.length), rest[j] = g (rest.length - 1 - j) := by
        intro j hj
        have h' := hrev (j + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ, List.length_cons] at h'
        rw [h']; congr 1; omega
      have hg_rem : g_rem = g rest.length := by
        have h' := hrev 0 (by simp)
        simpa using h'
      have hlen_eq : start + (g_rem :: rest).length - 1 = start + rest.length := by
        simp only [List.length_cons]; omega
      simp only [collectOptsList, List.mem_append, octalOptionsAux, Finset.mem_union]
      have htail := ih (start + 1) rest (by omega) hrest x
      rw [show start + 1 + rest.length - 1 = start + rest.length by omega] at htail
      rw [hlen_eq, htail]
      have hhead :
          (x ∈ (if hasBit d 0 && rest.isEmpty then [0] else []) ∨
           x ∈ (if hasBit d 1 && !rest.isEmpty then [g_rem] else []) ∨
           x ∈ (if hasBit d 2 && !rest.isEmpty then
              List.zipWith (· ^^^ ·) ((rest.reverse.drop 1).take (rest.length / 2)) rest else [])) ↔
          x ∈ digitOptions g (start + rest.length) start d := by
        rw [mem_digitOptions_iff]
        have hemp_iff : rest.isEmpty = true ↔ rest.length = 0 := by cases rest <;> simp
        have hne_iff : (!rest.isEmpty) = true ↔ 0 < rest.length := by cases rest <;> simp
        constructor
        · rintro (h0 | h1 | h2)
          · split_ifs at h0 with hc
            · simp only [Bool.and_eq_true, hemp_iff] at hc
              simp only [List.mem_singleton] at h0
              exact Or.inl ⟨hc.1, by omega, h0⟩
            · simp at h0
          · split_ifs at h1 with hc
            · simp only [Bool.and_eq_true, hne_iff] at hc
              simp only [List.mem_singleton] at h1
              refine Or.inr (Or.inl ⟨hc.1, by omega, ?_⟩)
              rw [h1, hg_rem]; congr 1; omega
            · simp at h1
          · split_ifs at h2 with hc
            · simp only [Bool.and_eq_true, hne_iff] at hc
              rw [mem_zipWith_reverse_drop_iff rest hrest] at h2
              rcases h2 with ⟨a, b, ha, hb, hab, hx⟩
              exact Or.inr (Or.inr ⟨hc.1, by omega, a, b, ha, hb, by omega, hx⟩)
            · simp at h2
        · rintro (⟨hb, hn, rfl⟩ | ⟨hb, hn, hx⟩ | ⟨hb, hn, a, b, ha, hb', hab, hx⟩)
          · have h0 : rest.isEmpty = true := hemp_iff.mpr (by omega)
            left; rw [if_pos (by simp [hb, h0])]; simp
          · have h1 : (!rest.isEmpty) = true := hne_iff.mpr (by omega)
            right; left; rw [if_pos (by simp [hb, h1])]
            simp only [List.mem_singleton]
            rw [hg_rem, ← hx]; congr 1; omega
          · have h2 : (!rest.isEmpty) = true := hne_iff.mpr (by omega)
            right; right; rw [if_pos (by simp [hb, h2])]
            rw [mem_zipWith_reverse_drop_iff rest hrest]
            exact ⟨a, b, ha, hb', by omega, hx⟩
      tauto

lemma grundyRev_spec (rules : List (Fin 8)) :
    ∀ N j (hj : j < N), (grundyRev rules N)[j]'(by rw [grundyRev_length]; exact hj) =
      grundy rules (N - 1 - j)
  | 0, j, hj => by omega
  | n + 1, j, hj => by
    have ih : ∀ i (hi : i < (grundyRev rules n).length),
        (grundyRev rules n)[i] = grundy rules ((grundyRev rules n).length - 1 - i) := by
      intro i hi
      rw [grundyRev_length] at hi ⊢
      exact grundyRev_spec rules n i hi
    have hhead : mexList (collectOptsList rules (grundyRev rules n)) = grundy rules n := by
      rw [mexList_eq_mexFinset, grundy_eq]
      congr 1
      ext x
      rw [List.mem_toFinset, mem_collectOptsList_iff_aux 1 rules (grundyRev rules n) le_rfl ih]
      rw [grundyRev_length]
      simp [octalOptions]
    cases j with
    | zero =>
      simp only [grundyRev, List.getElem_cons_zero, Nat.sub_zero, Nat.add_sub_cancel]
      exact hhead
    | succ j' =>
      simp only [grundyRev, List.getElem_cons_succ]
      rw [grundyRev_spec rules n j' (Nat.lt_of_succ_lt_succ hj)]
      congr 1; omega

/-- Fast verified evaluator `grundyEval rules N n` matching `grundy rules n` for `n < N`. -/
def grundyEval (rules : List (Fin 8)) (N n : ℕ) : ℕ :=
  (grundyRev rules N).getD (N - 1 - n) 0

lemma grundyEval_eq {rules : List (Fin 8)} {N n : ℕ} (hn : n < N) :
    grundyEval rules N n = grundy rules n := by
  unfold grundyEval
  have hlen : N - 1 - n < (grundyRev rules N).length := by
    rw [grundyRev_length]; omega
  rw [List.getD_eq_getElem _ _ hlen, grundyRev_spec rules N (N - 1 - n) (by omega)]
  congr 1; omega

/-- Window predicate checkable by `decide` in Lean's kernel, certifying eventual periodicity
via `guy_smith_periodicity`. -/
def checkPeriodicWindow (rules : List (Fin 8)) (n₀ p : ℕ) : Bool :=
  let M := 2 * n₀ + p + rules.length - 1
  let rev := grundyRev rules (M + p)
  rev.take (M - n₀) == (rev.drop p).take (M - n₀)

theorem periodic_of_checkPeriodicWindow {rules : List (Fin 8)} {n₀ p : ℕ}
    (hn₀ : 1 ≤ n₀) (hp : 1 ≤ p)
    (hchk : checkPeriodicWindow rules n₀ p = true) :
    ∀ n, n₀ ≤ n → grundy rules (n + p) = grundy rules n := by
  apply guy_smith_periodicity rules hn₀ hp
  intro n h1 h2
  set M := 2 * n₀ + p + rules.length - 1
  unfold checkPeriodicWindow at hchk
  rw [beq_iff_eq] at hchk
  have ht : M - 1 - n < M - n₀ := by omega
  have ht1 : M - 1 - n < ((grundyRev rules (M + p)).take (M - n₀)).length := by
    rw [List.length_take, grundyRev_length]; omega
  have ht2 : M - 1 - n < (((grundyRev rules (M + p)).drop p).take (M - n₀)).length := by
    rw [List.length_take, List.length_drop, grundyRev_length]; omega
  have heq := congrArg (fun l => l[M - 1 - n]?) hchk
  rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2, Option.some.injEq] at heq
  rw [List.getElem_take, List.getElem_take, List.getElem_drop,
      grundyRev_spec rules (M + p) _ (by omega),
      grundyRev_spec rules (M + p) _ (by omega)] at heq
  rw [show M + p - 1 - (M - 1 - n) = n + p by omega,
      show M + p - 1 - (p + (M - 1 - n)) = n by omega] at heq
  exact heq

/-- Linear-time kernel checker for a precomputed reversed Grundy certificate `[g(N-1), …, g(0)]`. -/
def verifyRevCert (rules : List (Fin 8)) : List ℕ → Bool
  | [] => true
  | g :: rev => if g == mexList (collectOptsList rules rev) then verifyRevCert rules rev else false

lemma grundyRev_eq_of_verifyRevCert (rules : List (Fin 8)) :
    ∀ cert : List ℕ, verifyRevCert rules cert = true → grundyRev rules cert.length = cert
  | [], _ => rfl
  | g :: rev, h => by
    unfold verifyRevCert at h
    split_ifs at h with hhead
    · rw [beq_iff_eq] at hhead
      simp only [List.length_cons, grundyRev]
      rw [grundyRev_eq_of_verifyRevCert rules rev h, hhead]

def verifyRevRange (rules : List (Fin 8)) : List ℕ → ℕ → Bool
  | _, 0 => true
  | [], _ => true
  | g :: rev, k + 1 => if g == mexList (collectOptsList rules rev) then verifyRevRange rules rev k else false

lemma verifyRevCert_of_drop (rules : List (Fin 8)) :
    ∀ (k : ℕ) (cert : List ℕ),
    verifyRevRange rules cert k = true →
    verifyRevCert rules (cert.drop k) = true →
    verifyRevCert rules cert = true
  | 0, _, _, h2 => by simpa using h2
  | _ + 1, [], _, _ => rfl
  | k + 1, _ :: rev, h1, h2 => by
    unfold verifyRevRange at h1
    split_ifs at h1 with hhead
    unfold verifyRevCert
    rw [if_pos hhead]
    exact verifyRevCert_of_drop rules k rev h1 (by simpa using h2)

theorem periodic_of_revCert {rules : List (Fin 8)} {n₀ p : ℕ} (cert : List ℕ)
    (hn₀ : 1 ≤ n₀) (hp : 1 ≤ p)
    (hlen : cert.length = 2 * n₀ + p + rules.length - 1 + p)
    (hwin : cert.take (2 * n₀ + p + rules.length - 1 - n₀) =
      (cert.drop p).take (2 * n₀ + p + rules.length - 1 - n₀))
    (hchk : verifyRevCert rules cert = true) :
    ∀ n, n₀ ≤ n → grundy rules (n + p) = grundy rules n := by
  have hrev : grundyRev rules (2 * n₀ + p + rules.length - 1 + p) = cert := by
    rw [← hlen]
    exact grundyRev_eq_of_verifyRevCert rules cert hchk
  apply periodic_of_checkPeriodicWindow hn₀ hp
  unfold checkPeriodicWindow
  dsimp only
  rw [hrev, beq_iff_eq]
  exact hwin

/-- **Sharpness / Boundary Counterexample (`0.4`, `n₀ = 0, p = 1, k = 1`):**
Shows that requiring `n₀ ≥ 1` (or threshold `2 * max n₀ 1 + p + k - 1 = p + k + 1`) in
`guy_smith_periodicity` is tight: for `0.4`, `g(n + 1) = g(n)` holds on `0 ≤ n < 2 * 0 + 1 + 1`,
yet fails at `n = 2` (`g 3 = 1 ≠ 0 = g 2`). -/
theorem threshold_counterexample_04 :
    (∀ n, 0 ≤ n → n < 2 * 0 + 1 + [4].length → grundy [4] (n + 1) = grundy [4] n) ∧
    grundy [4] 3 ≠ grundy [4] 2 := by
  have hev : ∀ n, n < 4 → grundy [4] n = grundyEval [4] 4 n :=
    fun n hn => (grundyEval_eq hn).symm
  constructor
  · intro n _ hn
    have hn4 : n < 2 := by simpa using hn
    interval_cases n
    · rw [hev 1 (by omega), hev 0 (by omega)]; decide
    · rw [hev 2 (by omega), hev 1 (by omega)]; decide
  · rw [hev 3 (by omega), hev 2 (by omega)]; decide

/-! ### 5. Exact Equivalence with Pair-XOR Periodicity -/

/-- **Exact Pair-XOR Equivalence:**
A finite octal game `rules` is eventually periodic if and only if `grundy rules` is bounded
AND its 2-heap pair-XOR option sequence `m ↦ pairXorFinset (grundy rules) m` is eventually
periodic. -/
theorem eventuallyPeriodic_iff_bounded_and_pairXorPeriodic (rules : List (Fin 8)) :
    EventuallyPeriodic (grundy rules) ↔
      (∃ B, ∀ n, grundy rules n < B) ∧ EventuallyPeriodic (pairXorFinset (grundy rules)) := by
  constructor
  · rintro ⟨n₀, p, hp, hper⟩
    constructor
    · refine ⟨(Finset.range (n₀ + p)).sup (grundy rules) + 1, ?_⟩
      intro n
      have hred : ∃ r, r < n₀ + p ∧ grundy rules n = grundy rules r := by
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases hn : n < n₀ + p
          · exact ⟨n, hn, rfl⟩
          · have hge : n₀ ≤ n - p := by omega
            have hlt : n - p < n := by omega
            obtain ⟨r, hr, heq⟩ := ih (n - p) hlt
            have hp_eq := hper (n - p) hge
            rw [show n - p + p = n by omega] at hp_eq
            exact ⟨r, hr, hp_eq.trans heq⟩
      rcases hred with ⟨r, hr, heq⟩
      rw [heq]
      exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hr))
    · refine ⟨2 * max n₀ 1 + p - 1, p, hp, ?_⟩
      intro m hm
      ext x
      simp only [mem_pairXorFinset_iff]
      constructor
      · rintro ⟨a', b', ha', hb', hab, rfl⟩
        have hsum : 2 * max n₀ 1 + 2 * p - 1 ≤ a' + b' := by omega
        rcases show max n₀ 1 + p ≤ a' ∨ max n₀ 1 + p ≤ b' by omega with ha_big | hb_big
        · refine ⟨a' - p, b', by omega, hb', by omega, ?_⟩
          have heq := hper (a' - p) (by omega)
          rw [show a' - p + p = a' by omega] at heq
          rw [heq]
        · refine ⟨a', b' - p, ha', by omega, by omega, ?_⟩
          have heq := hper (b' - p) (by omega)
          rw [show b' - p + p = b' by omega] at heq
          rw [heq]
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        have hsum : 2 * max n₀ 1 - 1 ≤ a + b := by omega
        rcases show max n₀ 1 ≤ a ∨ max n₀ 1 ≤ b by omega with ha_big | hb_big
        · refine ⟨a + p, b, by omega, hb, by omega, ?_⟩
          rw [hper a (by omega)]
        · refine ⟨a, b + p, ha, by omega, by omega, ?_⟩
          rw [hper b (by omega)]
  · rintro ⟨⟨B, hB⟩, ⟨m₀, q, hq, hP⟩⟩
    set k := rules.length
    set start := max (k + 1) (m₀ + k + 1)
    let state : ℕ → (Fin k → Fin B) × Fin q := fun t =>
      (fun j => ⟨grundy rules (start + t + j.val), hB _⟩,
       ⟨(start + t + k) % q, Nat.mod_lt _ hq⟩)
    have hcard : Fintype.card ((Fin k → Fin B) × Fin q) <
        Fintype.card (Fin (B ^ k * q + 1)) := by
      simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
    obtain ⟨a, b, hab, hst⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (B ^ k * q + 1) => state t.val) hcard
    have hsplit : ∃ u v : Fin (B ^ k * q + 1), u.val < v.val ∧ state u.val = state v.val := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ⟨a, b, hlt, hst⟩
      · exact ⟨b, a, hgt, hst.symm⟩
    rcases hsplit with ⟨u, v, huv, heq⟩
    set n₀ := start + u.val
    set p := v.val - u.val
    have hp_pos : 1 ≤ p := by omega
    have hmod : (start + v.val + k) % q = (start + u.val + k) % q := by
      have := congrArg (fun s : (Fin k → Fin B) × Fin q => s.2.val) heq
      exact this.symm
    have hq_div_p : q ∣ p := by
      have hsub := Nat.modEq_iff_dvd.mp (show (start + u.val + k) ≡ (start + v.val + k) [MOD q] from hmod.symm)
      have hp_eq : ((start + v.val + k : ℕ) : ℤ) - ((start + u.val + k : ℕ) : ℤ) = (p : ℤ) := by
        omega
      rw [hp_eq] at hsub
      exact Int.natCast_dvd_natCast.mp hsub
    have hstep_det : ∀ n m : ℕ, start + k ≤ n → start + k ≤ m →
        (∀ j : Fin k, grundy rules (n - (j.val + 1)) = grundy rules (m - (j.val + 1))) →
        n % q = m % q →
        grundy rules n = grundy rules m := by
      intro n m hn hm hwin hnm_mod
      have hP_eq : ∀ idx (h : idx < k),
          pairXorFinset (grundy rules) (n - (idx + 1)) =
          pairXorFinset (grundy rules) (m - (idx + 1)) := by
        intro idx hidx
        have h_diff_dvd : q ∣ (max n m - min n m) := by
          have hmod_eq : (min n m) % q = (max n m) % q := by
            rcases le_total n m with hle | hle
            · simp [min_eq_left hle, max_eq_right hle, hnm_mod]
            · simp [min_eq_right hle, max_eq_left hle, hnm_mod.symm]
          have hdv := Nat.modEq_iff_dvd.mp hmod_eq
          have hcast : ((max n m : ℕ) : ℤ) - ((min n m : ℕ) : ℤ) = ((max n m - min n m : ℕ) : ℤ) := by
            omega
          rw [hcast] at hdv
          exact Int.natCast_dvd_natCast.mp hdv
        rcases h_diff_dvd with ⟨c, hc⟩
        have hper_shift : ∀ r t : ℕ, m₀ ≤ r →
            pairXorFinset (grundy rules) (r + q * t) = pairXorFinset (grundy rules) r := by
          intro r t hr
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Nat.mul_succ, ← Nat.add_assoc, hP _ (by omega), iht]
        have hm0_n : m₀ ≤ n - (idx + 1) := by omega
        have hm0_m : m₀ ≤ m - (idx + 1) := by omega
        rcases le_total n m with hle | hle
        · have hmn : m - (idx + 1) = (n - (idx + 1)) + q * c := by
            have : max n m = m := max_eq_right hle
            have : min n m = n := min_eq_left hle
            omega
          rw [hmn, hper_shift _ c hm0_n]
        · have hnm : n - (idx + 1) = (m - (idx + 1)) + q * c := by
            have : max n m = n := max_eq_left hle
            have : min n m = m := min_eq_right hle
            omega
          rw [hnm, hper_shift _ c hm0_m]
      rw [grundy_eq, grundy_eq]
      congr 1
      ext x
      simp only [mem_octalOptions_iff]
      constructor <;> rintro ⟨idx, hidx, hdig⟩ <;> refine ⟨idx, hidx, ?_⟩
      · rw [mem_digitOptions_iff] at hdig ⊢
        rcases hdig with ⟨_, hni, _⟩ | ⟨hb, _, rfl⟩ | ⟨hb, _, a', b', ha', hb', hab, rfl⟩
        · omega
        · refine Or.inr (Or.inl ⟨hb, by omega, (hwin ⟨idx, hidx⟩).symm⟩)
        · have hx_in : grundy rules a' ^^^ grundy rules b' ∈
              pairXorFinset (grundy rules) (n - (idx + 1)) :=
            mem_pairXorFinset_iff.mpr ⟨a', b', ha', hb', hab, rfl⟩
          rw [hP_eq idx hidx] at hx_in
          exact Or.inr (Or.inr ⟨hb, by omega, mem_pairXorFinset_iff.mp hx_in⟩)
      · rw [mem_digitOptions_iff] at hdig ⊢
        rcases hdig with ⟨_, hmi, _⟩ | ⟨hb, _, rfl⟩ | ⟨hb, _, a', b', ha', hb', hab, rfl⟩
        · omega
        · refine Or.inr (Or.inl ⟨hb, by omega, hwin ⟨idx, hidx⟩⟩)
        · have hx_in : grundy rules a' ^^^ grundy rules b' ∈
              pairXorFinset (grundy rules) (m - (idx + 1)) :=
            mem_pairXorFinset_iff.mpr ⟨a', b', ha', hb', hab, rfl⟩
          rw [← hP_eq idx hidx] at hx_in
          exact Or.inr (Or.inr ⟨hb, by omega, mem_pairXorFinset_iff.mp hx_in⟩)
    have hbase : ∀ j : Fin k, grundy rules (n₀ + p + j.val) = grundy rules (n₀ + j.val) := by
      intro j
      have hcon := congrFun (congrArg Prod.fst heq) j
      simp only [Fin.ext_iff] at hcon
      rw [show n₀ + p + j.val = start + v.val + j.val by omega,
          show n₀ + j.val = start + u.val + j.val by omega]
      exact hcon.symm
    refine ⟨n₀, p, hp_pos, ?_⟩
    have hall : ∀ d : ℕ, grundy rules (n₀ + d + p) = grundy rules (n₀ + d) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        by_cases hdk : d < k
        · rw [show n₀ + d + p = n₀ + p + d by omega]
          exact hbase ⟨d, hdk⟩
        · have hge : k ≤ d := le_of_not_gt hdk
          have hmod_np : (n₀ + d + p) % q = (n₀ + d) % q := by
            rcases hq_div_p with ⟨c, hpc⟩
            rw [hpc, Nat.add_mul_mod_self_left]
          apply hstep_det (n₀ + d + p) (n₀ + d) (by omega) (by omega)
          · intro j
            rw [show n₀ + d + p - (j.val + 1) = n₀ + (d - (j.val + 1)) + p by omega,
                show n₀ + d - (j.val + 1) = n₀ + (d - (j.val + 1)) by omega]
            exact ih (d - (j.val + 1)) (by omega)
          · exact hmod_np
    intro n hn
    have h := hall (n - n₀)
    rw [show n₀ + (n - n₀) = n by omega] at h
    exact h

/-! ### 6. Exact Cousin Shift Equivalences (`0.4` ↔ `0.07` and `0.6` ↔ `0.37`) -/

/-- Value of `grundy [4] 1 = 0`. -/
lemma grundy_04_one : grundy [4] 1 = 0 := by
  have := grundyEval_eq (rules := [4]) (N := 2) (n := 1) (by omega)
  rw [← this]; decide

/-- **Exact Cousin Shift Equivalence (`0.4` ↔ Dawson's Kayles `0.07`):**
For every `n : ℕ`, `grundy [4] (n + 1) = grundy [0, 7] n`. -/
theorem grundy_04_eq_shift_007 : ∀ n : ℕ, grundy [4] (n + 1) = grundy [0, 7] n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [grundy_eq, grundy_eq]
    congr 1
    ext x
    simp only [mem_octalOptions_iff]
    constructor
    · rintro ⟨idx, hidx, hdig⟩
      have hidx0 : idx = 0 := by simpa using hidx
      subst hidx0
      rw [mem_digitOptions_iff] at hdig
      rcases hdig with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, hlt, a, b, ha, hb', hab, rfl⟩
      · simp [hasBit] at hb
      · simp [hasBit] at hb
      · -- `a + b = n`, `a, b ≥ 1`, so `n ≥ 2`
        refine ⟨1, by simp, ?_⟩
        rw [mem_digitOptions_iff]
        by_cases ha1 : a = 1
        · subst ha1
          rw [grundy_04_one, Nat.zero_xor]
          by_cases hb1 : b = 1
          · subst hb1
            rw [grundy_04_one]
            exact Or.inl ⟨by simp [hasBit], by omega, rfl⟩
          · refine Or.inr (Or.inl ⟨by simp [hasBit], by omega, ?_⟩)
            have : n - 2 = b - 1 := by omega
            rw [this, ← ih (b - 1) (by omega), show b - 1 + 1 = b by omega]
        · by_cases hb1 : b = 1
          · subst hb1
            rw [grundy_04_one, Nat.xor_zero]
            refine Or.inr (Or.inl ⟨by simp [hasBit], by omega, ?_⟩)
            have : n - 2 = a - 1 := by omega
            rw [this, ← ih (a - 1) (by omega), show a - 1 + 1 = a by omega]
          · refine Or.inr (Or.inr ⟨by simp [hasBit], by omega, a - 1, b - 1,
              by omega, by omega, by omega, ?_⟩)
            rw [← ih (a - 1) (by omega), ← ih (b - 1) (by omega),
                show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
    · rintro ⟨idx, hidx, hdig⟩
      simp only [List.length_cons, List.length_nil] at hidx
      have hidx_cases : idx = 0 ∨ idx = 1 := by omega
      rcases hidx_cases with rfl | rfl
      · rw [mem_digitOptions_iff] at hdig
        rcases hdig with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ <;> simp [hasBit] at hb
      · rw [mem_digitOptions_iff] at hdig
        refine ⟨0, by simp, ?_⟩
        rw [mem_digitOptions_iff]
        rcases hdig with ⟨_, hn2, rfl⟩ | ⟨_, h2n, rfl⟩ | ⟨_, h3n, a, b, ha, hb, hab, rfl⟩
        · refine Or.inr (Or.inr ⟨by simp [hasBit], by omega, 1, 1, le_rfl, le_rfl, by omega, ?_⟩)
          rw [grundy_04_one, Nat.xor_self]
        · refine Or.inr (Or.inr ⟨by simp [hasBit], by omega, 1, n - 1, le_rfl, by omega, by omega, ?_⟩)
          rw [grundy_04_one, Nat.zero_xor, show n - 1 = (n - 2) + 1 by omega,
              ih (n - 2) (by omega), show n - (1 + 1) = n - 2 by omega]
        · refine Or.inr (Or.inr ⟨by simp [hasBit], by omega, a + 1, b + 1, by omega, by omega, by omega, ?_⟩)
          rw [ih a (by omega), ih b (by omega)]

/-- Value of `grundy [6] 1 = 0`. -/
lemma grundy_06_one : grundy [6] 1 = 0 := by
  have := grundyEval_eq (rules := [6]) (N := 2) (n := 1) (by omega)
  rw [← this]; decide

/-- **Exact Cousin Shift Equivalence (`0.6` ↔ `0.37`):**
For every `n : ℕ`, `grundy [6] (n + 1) = grundy [3, 7] n`.
This formally reduces the open octal game `0.6` (`MATH-10110` benchmark) to `0.37`. -/
theorem grundy_06_eq_shift_037 : ∀ n : ℕ, grundy [6] (n + 1) = grundy [3, 7] n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [grundy_eq, grundy_eq]
    congr 1
    ext x
    simp only [mem_octalOptions_iff]
    constructor
    · rintro ⟨idx, hidx, hdig⟩
      have hidx0 : idx = 0 := by simpa using hidx
      subst hidx0
      rw [mem_digitOptions_iff] at hdig
      rcases hdig with ⟨hb, _⟩ | ⟨_, hlt1, rfl⟩ | ⟨_, hlt2, a, b, ha, hb, hab, rfl⟩
      · simp [hasBit] at hb
      · -- single heap move to `n`
        refine ⟨0, by simp, ?_⟩
        rw [mem_digitOptions_iff]
        by_cases hn1 : n = 1
        · subst hn1
          rw [grundy_06_one]
          exact Or.inl ⟨by simp [hasBit], rfl, rfl⟩
        · refine Or.inr (Or.inl ⟨by simp [hasBit], by omega, ?_⟩)
          rw [← ih (n - 1) (by omega), show n - 1 + 1 = n by omega]
          congr 1
      · -- split `n = a + b`, `a, b ≥ 1`
        refine ⟨1, by simp, ?_⟩
        rw [mem_digitOptions_iff]
        by_cases ha1 : a = 1
        · subst ha1
          rw [grundy_06_one, Nat.zero_xor]
          by_cases hb1 : b = 1
          · subst hb1
            rw [grundy_06_one]
            exact Or.inl ⟨by simp [hasBit], by omega, rfl⟩
          · refine Or.inr (Or.inl ⟨by simp [hasBit], by omega, ?_⟩)
            rw [show n - 2 = b - 1 by omega, ← ih (b - 1) (by omega), show b - 1 + 1 = b by omega]
        · by_cases hb1 : b = 1
          · subst hb1
            rw [grundy_06_one, Nat.xor_zero]
            refine Or.inr (Or.inl ⟨by simp [hasBit], by omega, ?_⟩)
            rw [show n - 2 = a - 1 by omega, ← ih (a - 1) (by omega), show a - 1 + 1 = a by omega]
          · refine Or.inr (Or.inr ⟨by simp [hasBit], by omega, a - 1, b - 1,
              by omega, by omega, by omega, ?_⟩)
            rw [← ih (a - 1) (by omega), ← ih (b - 1) (by omega),
                show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
    · rintro ⟨idx, hidx, hdig⟩
      simp only [List.length_cons, List.length_nil] at hidx
      have hidx_cases : idx = 0 ∨ idx = 1 := by omega
      rcases hidx_cases with rfl | rfl
      · refine ⟨0, by simp, ?_⟩
        rw [mem_digitOptions_iff] at hdig ⊢
        rcases hdig with ⟨_, rfl, rfl⟩ | ⟨_, h1n, rfl⟩ | ⟨hb2, _⟩
        · refine Or.inr (Or.inl ⟨by simp [hasBit], by omega, ?_⟩)
          simpa using grundy_06_one
        · refine Or.inr (Or.inl ⟨by simp [hasBit], by omega, ?_⟩)
          rw [show n + 1 - (0 + 1) = (n - 1) + 1 by omega,
              show n - (0 + 1) = n - 1 by omega, ih (n - 1) (by omega)]
        · simp [hasBit] at hb2
      · refine ⟨0, by simp, ?_⟩
        rw [mem_digitOptions_iff] at hdig ⊢
        rcases hdig with ⟨_, hn2, rfl⟩ | ⟨_, h2n, rfl⟩ | ⟨_, h3n, a, b, ha, hb, hab, rfl⟩
        · refine Or.inr (Or.inr ⟨by simp [hasBit], by omega, 1, 1, le_rfl, le_rfl, by omega, ?_⟩)
          rw [grundy_06_one, Nat.xor_self]
        · refine Or.inr (Or.inr ⟨by simp [hasBit], by omega, 1, n - 1, le_rfl, by omega, by omega, ?_⟩)
          rw [grundy_06_one, Nat.zero_xor, show n - 1 = (n - 2) + 1 by omega,
              show n - (1 + 1) = n - 2 by omega, ih (n - 2) (by omega)]
        · refine Or.inr (Or.inr ⟨by simp [hasBit], by omega, a + 1, b + 1, by omega, by omega, by omega, ?_⟩)
          rw [ih a (by omega), ih b (by omega)]

/-! ### 7. Verified Periodicity Certificates for Benchmark Splitting Octal Games -/

/-- Octal game `0.35` is eventually periodic with preperiod `n₀ = 1` and period `p = 6`. -/
theorem periodic_035 : ∀ n, 1 ≤ n → grundy [3, 5] (n + 6) = grundy [3, 5] n :=
  periodic_of_checkPeriodicWindow (by omega) (by omega) (by decide)

private def cert007 : List ℕ := [
  2, 1, 1, 8, 4, 7, 3, 5, 4, 0, 1, 1, 2, 0, 3, 1, 1, 0, 3, 3, 9, 5, 5, 4, 4, 2, 2, 3, 3, 0,
  1, 1, 3, 0, 2, 1, 1, 8, 4, 7, 3, 5, 4, 0, 1, 1, 2, 0, 3, 1, 1, 0, 3, 3, 9, 5, 5, 4, 4, 2,
  2, 3, 3, 0, 1, 1, 3, 0, 2, 1, 1, 8, 4, 7, 3, 5, 4, 0, 1, 1, 2, 0, 3, 1, 1, 0, 3, 3, 9, 5,
  5, 4, 4, 2, 2, 3, 3, 0, 1, 1, 3, 0, 2, 1, 1, 8, 4, 7, 3, 5, 4, 0, 1, 1, 2, 0, 3, 1, 1, 0,
  3, 3, 2, 5, 5, 4, 4, 2, 2, 3, 3, 0, 1, 1, 3, 0, 2, 1, 1, 0, 4, 7, 2, 5, 4, 0, 1, 1, 2, 0,
  3, 1, 1, 0, 3, 3, 2, 2, 5, 0, 4, 2, 2, 3, 3, 0, 1, 1, 3, 0, 2, 1, 1, 0, 0
]

set_option maxRecDepth 2048 in
/-- Dawson's Kayles (`0.07`) is eventually periodic with preperiod `n₀ = 53` and period `p = 34`. -/
theorem periodic_007 : ∀ n, 53 ≤ n → grundy [0, 7] (n + 34) = grundy [0, 7] n := by
  have hc0 : verifyRevCert [0, 7] (cert007.drop 160) = true := by decide
  have hc1 := verifyRevCert_of_drop [0, 7] 20 (cert007.drop 140) (by decide) (by simpa using hc0)
  have hc2 := verifyRevCert_of_drop [0, 7] 20 (cert007.drop 120) (by decide) (by simpa using hc1)
  have hc3 := verifyRevCert_of_drop [0, 7] 20 (cert007.drop 100) (by decide) (by simpa using hc2)
  have hc4 := verifyRevCert_of_drop [0, 7] 20 (cert007.drop 80) (by decide) (by simpa using hc3)
  have hc5 := verifyRevCert_of_drop [0, 7] 20 (cert007.drop 60) (by decide) (by simpa using hc4)
  have hc6 := verifyRevCert_of_drop [0, 7] 20 (cert007.drop 40) (by decide) (by simpa using hc5)
  have hc7 := verifyRevCert_of_drop [0, 7] 20 (cert007.drop 20) (by decide) (by simpa using hc6)
  have hc8 := verifyRevCert_of_drop [0, 7] 20 cert007 (by decide) (by simpa using hc7)
  exact periodic_of_revCert cert007 (by omega) (by omega) (by decide) (by decide) hc8

/-- Octal game `0.4` is eventually periodic with preperiod `n₀ = 54` and period `p = 34`
(proved directly via the cousin shift `grundy_04_eq_shift_007` and `periodic_007`). -/
theorem periodic_04 : ∀ n, 54 ≤ n → grundy [4] (n + 34) = grundy [4] n := by
  intro n hn
  rw [show n + 34 = (n - 1 + 34) + 1 by omega, show n = (n - 1) + 1 by omega,
      grundy_04_eq_shift_007, grundy_04_eq_shift_007]
  exact periodic_007 (n - 1) (by omega)

private def cert077 : List ℕ := [
  2, 8, 1, 2, 7, 4, 1, 8, 2, 1, 4, 7, 2, 8, 1, 2, 7, 4, 1, 8, 2, 1, 4, 7, 2, 8, 1, 2, 7, 4,
  1, 8, 2, 1, 4, 7, 2, 8, 1, 2, 7, 4, 1, 8, 2, 1, 4, 7, 2, 8, 1, 2, 7, 4, 1, 8, 2, 1, 4, 7,
  2, 8, 1, 2, 7, 4, 1, 8, 2, 1, 4, 7, 2, 8, 1, 2, 7, 4, 1, 8, 2, 1, 4, 7, 2, 8, 1, 2, 7, 4,
  1, 8, 2, 1, 4, 7, 6, 8, 1, 2, 7, 4, 1, 8, 2, 1, 4, 7, 2, 4, 1, 2, 7, 4, 1, 8, 2, 1, 4, 7,
  2, 8, 1, 2, 7, 4, 1, 3, 2, 1, 4, 7, 6, 8, 1, 2, 7, 4, 5, 8, 2, 1, 4, 7, 6, 4, 1, 2, 3, 4,
  1, 7, 2, 1, 4, 6, 2, 4, 1, 2, 3, 4, 1, 3, 2, 1, 0
]

set_option maxRecDepth 2048 in
/-- Kayles (`0.77`) is eventually periodic with preperiod `n₀ = 71` and period `p = 12`. -/
theorem periodic_077 : ∀ n, 71 ≤ n → grundy [7, 7] (n + 12) = grundy [7, 7] n := by
  have hc0 : verifyRevCert [7, 7] (cert077.drop 160) = true := by decide
  have hc1 := verifyRevCert_of_drop [7, 7] 20 (cert077.drop 140) (by decide) (by simpa using hc0)
  have hc2 := verifyRevCert_of_drop [7, 7] 20 (cert077.drop 120) (by decide) (by simpa using hc1)
  have hc3 := verifyRevCert_of_drop [7, 7] 20 (cert077.drop 100) (by decide) (by simpa using hc2)
  have hc4 := verifyRevCert_of_drop [7, 7] 20 (cert077.drop 80) (by decide) (by simpa using hc3)
  have hc5 := verifyRevCert_of_drop [7, 7] 20 (cert077.drop 60) (by decide) (by simpa using hc4)
  have hc6 := verifyRevCert_of_drop [7, 7] 20 (cert077.drop 40) (by decide) (by simpa using hc5)
  have hc7 := verifyRevCert_of_drop [7, 7] 20 (cert077.drop 20) (by decide) (by simpa using hc6)
  have hc8 := verifyRevCert_of_drop [7, 7] 20 cert077 (by decide) (by simpa using hc7)
  exact periodic_of_revCert cert077 (by omega) (by omega) (by decide) (by decide) hc8

end OctalGames
