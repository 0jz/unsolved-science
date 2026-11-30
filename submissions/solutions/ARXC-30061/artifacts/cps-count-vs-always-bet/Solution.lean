import Mathlib

/-!
# A separation of count thresholds and the Always-Bet game

Tirmazi, arXiv:2501.15751v4, Problem 10. We compare immutable approximate
membership with one representation, point queries, and no auxiliary oracle.
-/

namespace BloomThresholds

/-- An adversary that can stop early or choose its next query based on the answer. -/
inductive Strategy (U : Type) : ℕ → Type
  | stop {q : ℕ} : Strategy U q
  | query {q : ℕ} (x : U) (next : Bool → Strategy U q) : Strategy U (q + 1)

variable {U : Type} [DecidableEq U]

/-- The representation always accepts a true member. -/
def lookup (members extra : Finset U) (x : U) : Bool :=
  decide (x ∈ members ∨ x ∈ extra)

/-- Distinct false positives discovered by a strategy. -/
def found (members extra : Finset U) {q : ℕ} : Strategy U q → Finset U
  | .stop => ∅
  | .query x next =>
    let later := found members extra (next (lookup members extra x))
    if x ∈ extra ∧ x ∉ members then insert x later else later

private theorem found_subset (members extra : Finset U) {q : ℕ} (A : Strategy U q) :
    found members extra A ⊆ extra := by
  induction A with
  | stop => simp [found]
  | query x next ih =>
    by_cases hx : x ∈ extra ∧ x ∉ members
    · simp only [found, ite_eq_left hx, Finset.insert_subset_iff]
      exact ⟨hx.1, ih _⟩
    · simpa [found, hx] using ih (lookup members extra x)

private theorem found_card_le_budget (members extra : Finset U) {q : ℕ}
    (A : Strategy U q) : (found members extra A).card ≤ q := by
  induction A with
  | stop => simp [found]
  | query x next ih =>
    by_cases hx : x ∈ extra ∧ x ∉ members
    · simp only [found, ite_eq_left hx]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))
    · simpa [found, hx] using (ih (lookup members extra x)).trans (Nat.le_succ _)

/-- Upper tail at threshold r for q independent Bernoulli trials. -/
def binomialTail (ε : ℚ) : ℕ → ℕ → ℚ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | q + 1, r + 1 => ε * binomialTail ε q r + (1 - ε) * binomialTail ε q (r + 1)

private theorem binomialTail_nonneg {ε : ℚ} (hε : 0 ≤ ε) (h₁ : ε ≤ 1)
    (q r : ℕ) : 0 ≤ binomialTail ε q r := by
  induction q generalizing r with
  | zero => cases r <;> norm_num [binomialTail]
  | succ q ih =>
    cases r with
    | zero => norm_num [binomialTail]
    | succ r =>
      rw [binomialTail]
      exact add_nonneg (mul_nonneg hε (ih r)) (mul_nonneg (sub_nonneg.mpr h₁) (ih (r + 1)))

private theorem binomialTail_mono {ε : ℚ} (hε : 0 ≤ ε) (h₁ : ε ≤ 1) (r : ℕ) :
    Monotone (fun q => binomialTail ε q r) := by
  have step (q r : ℕ) : binomialTail ε q r ≤ binomialTail ε (q + 1) r := by
    induction q generalizing r with
    | zero =>
      cases r with
      | zero => rfl
      | succ r => simpa only [binomialTail] using binomialTail_nonneg hε h₁ 1 (r + 1)
    | succ q ih =>
      cases r with
      | zero => rfl
      | succ r =>
        simp only [binomialTail] at ⊢
        have hleft := mul_le_mul_of_nonneg_left (ih r) hε
        have hright := mul_le_mul_of_nonneg_left (ih (r + 1)) (sub_nonneg.mpr h₁)
        simpa only [binomialTail] using add_le_add hleft hright
  exact monotone_nat_of_le_succ fun q => step q r

/-- Exact event mass on a finite probability space with rational weights. -/
noncomputable def mass {Ω : Type} [Fintype Ω] (w : Ω → ℚ) (P : Ω → Prop) : ℚ := by
  classical
  exact ∑ ω, if P ω then w ω else 0

private theorem mass_mono {Ω : Type} [Fintype Ω] {w : Ω → ℚ} (hw : ∀ ω, 0 ≤ w ω)
    {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : mass w P ≤ mass w Q := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro ω _
  by_cases hp : P ω
  · rw [ite_eq_left hp, ite_eq_left (h ω hp)]
  · rw [ite_eq_right hp]
    split_ifs with hq
    · exact hw ω
    · rfl

/-- The success predicate when the challenge is chosen after one probe. -/
def abWin (members extra : Finset U) (probe onYes onNo : U) : Prop :=
  let challenge := if lookup members extra probe then onYes else onNo
  challenge ≠ probe ∧ challenge ∉ members ∧ challenge ∈ extra

/-- The two CPS bounds at budgets 1 and 2 imply a sharp one-probe AB upper bound. -/
theorem ab_at_most_add_sq {Ω : Type} [Fintype Ω] (w : Ω → ℚ) (hw : ∀ ω, 0 ≤ w ω)
    (members : Finset U) (extra : Ω → Finset U) (ε : ℚ)
    (hOne : ∀ A : Strategy U 1, mass w (fun ω => 1 ≤ (found members (extra ω) A).card) ≤ ε)
    (hTwo : ∀ A : Strategy U 2, mass w (fun ω => 2 ≤ (found members (extra ω) A).card) ≤ ε ^ 2)
    (probe onYes onNo : U) (hp : probe ∉ members) :
    mass w (fun ω => abWin members (extra ω) probe onYes onNo) ≤ ε + ε ^ 2 := by
  classical
  let noProbe : Strategy U 1 := .query onNo fun _ => .stop
  let twoProbes : Strategy U 2 := .query probe fun _ => .query onYes fun _ => .stop
  have hpoint (ω : Ω) :
      (if abWin members (extra ω) probe onYes onNo then w ω else 0) ≤
        (if 1 ≤ (found members (extra ω) noProbe).card then w ω else 0) +
        (if 2 ≤ (found members (extra ω) twoProbes).card then w ω else 0) := by
    by_cases hwin : abWin members (extra ω) probe onYes onNo
    · rw [ite_eq_left hwin]
      cases hanswer : lookup members (extra ω) probe with
      | false =>
        have h : onNo ≠ probe ∧ onNo ∉ members ∧ onNo ∈ extra ω := by
          simpa [abWin, hanswer] using hwin
        have hcount : 1 ≤ (found members (extra ω) noProbe).card := by
          simp [noProbe, found, h.2.1, h.2.2]
        rw [ite_eq_left hcount]
        split_ifs <;> linarith [hw ω]
      | true =>
        have h : onYes ≠ probe ∧ onYes ∉ members ∧ onYes ∈ extra ω := by
          simpa [abWin, hanswer] using hwin
        have hprobe : probe ∈ extra ω := by
          simpa [lookup, hp] using hanswer
        have hcount : 2 ≤ (found members (extra ω) twoProbes).card := by
          simp [twoProbes, found, hp, hprobe, h.2.1, h.2.2, Ne.symm h.1]
        rw [ite_eq_left hcount]
        split_ifs <;> linarith [hw ω]
    · rw [ite_eq_right hwin]
      split_ifs <;> linarith [hw ω]
  calc
    _ ≤ mass w (fun ω => 1 ≤ (found members (extra ω) noProbe).card) +
          mass w (fun ω => 2 ≤ (found members (extra ω) twoProbes).card) := by
        unfold mass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro ω _
        convert hpoint ω using 1
        split_ifs <;> rfl
    _ ≤ _ := add_le_add (hOne noProbe) (hTwo twoProbes)

/-- The three setup modes: no error, the correlated pair, or the singleton. -/
def extraPoints (a b c : U) (ω : Fin 3) : Finset U :=
  if ω = 0 then ∅ else if ω = 1 then {a, b} else {c}

def weights (ε : ℚ) (ω : Fin 3) : ℚ :=
  if ω = 0 then 1 - ε - ε ^ 2 else if ω = 1 then ε ^ 2 else ε

private theorem weights_nonneg {ε : ℚ} (hε : 0 ≤ ε) (hHalf : ε ≤ 1 / 2) (ω : Fin 3) :
    0 ≤ weights ε ω := by
  unfold weights
  split_ifs
  · have hsq := mul_nonneg hε (sub_nonneg.mpr hHalf)
    nlinarith
  · exact sq_nonneg ε
  · exact hε

theorem weights_sum (ε : ℚ) : ∑ ω, weights ε ω = 1 := by
  simp only [Fin.sum_univ_three]
  norm_num [weights]

theorem no_false_negatives (members : Finset U) (a b c x : U) (ω : Fin 3)
    (hx : x ∈ members) : lookup members (extraPoints a b c ω) x = true := by
  simp [lookup, hx]

private theorem one_query_extra {ε : ℚ} (hε : 0 ≤ ε) (hHalf : ε ≤ 1 / 2)
    (a b c x : U) (hac : a ≠ c) (hbc : b ≠ c) :
    mass (weights ε) (fun ω => x ∈ extraPoints a b c ω) ≤ ε := by
  classical
  have hsq : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε (sub_nonneg.mpr hHalf)]
  rw [mass, Fin.sum_univ_three]
  norm_num [extraPoints, weights]
  by_cases hx : x = c
  · subst x
    simp [Ne.symm hac, Ne.symm hbc]
  · simp [hx]
    split_ifs <;> assumption

/-- The construction meets all single-representation immutable CPS count thresholds,
    even for adaptive strategies, repeated queries, and early stopping. -/
theorem count_thresholds {ε : ℚ} (hε : 0 ≤ ε) (hHalf : ε ≤ 1 / 2)
    (members : Finset U) (a b c : U) (hac : a ≠ c) (hbc : b ≠ c)
    (q r : ℕ) (A : Strategy U q) :
    mass (weights ε) (fun ω => r ≤ (found members (extraPoints a b c ω) A).card) ≤
      binomialTail ε q r := by
  classical
  have hw := weights_nonneg hε hHalf
  have h₁ : ε ≤ 1 := by linarith
  have hsize (ω : Fin 3) := Finset.card_le_card (found_subset members (extraPoints a b c ω) A)
  rcases r with _ | r
  · simp [mass, weights_sum, binomialTail]
  rcases q with _ | q
  · have empty ω : ¬r + 1 ≤ (found members (extraPoints a b c ω) A).card := by
      have := found_card_le_budget members (extraPoints a b c ω) A
      omega
    simp [mass, empty, binomialTail]
  rcases q with _ | q
  · rcases r with _ | r
    · cases A with
      | stop => simpa [mass, found, binomialTail] using hε
      | query x next =>
        calc
          _ ≤ mass (weights ε) (fun ω => x ∈ extraPoints a b c ω) := by
            apply mass_mono hw
            intro ω h
            by_cases hx : x ∈ extraPoints a b c ω ∧ x ∉ members
            · exact hx.1
            · have htail := found_card_le_budget members (extraPoints a b c ω)
                  (next (lookup members (extraPoints a b c ω) x))
              simp only [found, ite_eq_right hx] at h
              omega
          _ ≤ _ := by simpa [binomialTail] using one_query_extra hε hHalf a b c x hac hbc
    · have empty ω : ¬r + 1 + 1 ≤ (found members (extraPoints a b c ω) A).card := by
        have := found_card_le_budget members (extraPoints a b c ω) A
        omega
      simpa [mass, empty] using binomialTail_nonneg hε h₁ 1 (r + 1 + 1)
  rcases r with _ | r
  · calc
      _ ≤ mass (weights ε) (fun ω => ω ≠ 0) := by
        apply mass_mono hw
        intro ω h he
        subst ω
        have bound := hsize 0
        have cap : (extraPoints a b c (0 : Fin 3)).card = 0 := by simp [extraPoints]
        rw [cap] at bound
        exact (by decide : ¬ 1 ≤ 0) (h.trans bound)
      _ ≤ binomialTail ε 2 1 := by
        rw [mass, Fin.sum_univ_three]
        norm_num [weights, binomialTail]
        nlinarith [mul_nonneg hε (sub_nonneg.mpr hHalf)]
      _ ≤ _ := binomialTail_mono hε h₁ 1 (by omega)
  rcases r with _ | r
  · calc
      _ ≤ mass (weights ε) (fun ω => ω = 1) := by
        apply mass_mono hw
        intro ω h
        by_contra ho
        have cap : (extraPoints a b c ω).card ≤ 1 := by
          unfold extraPoints
          split_ifs <;> simp
        exact (by decide : ¬ 2 ≤ 1) (h.trans ((hsize ω).trans cap))
      _ = binomialTail ε 2 2 := by
        rw [mass, Fin.sum_univ_three]
        norm_num [weights, binomialTail, pow_two]
      _ ≤ _ := binomialTail_mono hε h₁ 2 (by omega)
  · have empty ω : ¬r + 1 + 1 + 1 ≤ (found members (extraPoints a b c ω) A).card := by
      have hcap : (extraPoints a b c ω).card ≤ 2 := by
        unfold extraPoints
        split_ifs
        · simp
        · exact (Finset.card_insert_le a {b}).trans (by simp)
        · simp
      have := hsize ω
      omega
    simpa [mass, empty] using binomialTail_nonneg hε h₁ (q + 1 + 1) (r + 1 + 1 + 1)

/-- A single adaptive choice of a fresh challenge attains the upper bound. -/
theorem always_bet_exact (ε : ℚ) (members : Finset U) (a b c : U)
    (ha : a ∉ members) (hb : b ∉ members) (hc : c ∉ members)
    (hab : a ≠ b) (hac : a ≠ c) :
    mass (weights ε) (fun ω => abWin members (extraPoints a b c ω) a b c) = ε + ε ^ 2 := by
  classical
  rw [mass, Fin.sum_univ_three]
  norm_num [abWin, lookup, extraPoints, weights, ha, hb, hc, hac, Ne.symm hab, Ne.symm hac]
  ring

/-- Every sized set in a universe with three spare elements admits the separation. -/
theorem separation (n : ℕ) (members : Finset (Fin (n + 3))) (hcard : members.card = n)
    (ε : ℚ) (hε : 0 < ε) (hHalf : ε ≤ 1 / 2) :
    ∃ a b c : Fin (n + 3),
      a ∉ members ∧ b ∉ members ∧ c ∉ members ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ q r (A : Strategy (Fin (n + 3)) q),
        mass (weights ε) (fun ω => r ≤ (found members (extraPoints a b c ω) A).card) ≤
          binomialTail ε q r) ∧
      ε < mass (weights ε) (fun ω => abWin members (extraPoints a b c ω) a b c) := by
  have h : 2 < membersᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  simp only [Finset.mem_compl] at ha hb hc
  refine ⟨a, b, c, ha, hb, hc, hab, hac, hbc, ?_, ?_⟩
  · exact fun q r A => count_thresholds hε.le hHalf members a b c hac hbc q r A
  · rw [always_bet_exact ε members a b c ha hb hc hab hac]
    nlinarith [sq_pos_of_pos hε]

end BloomThresholds
