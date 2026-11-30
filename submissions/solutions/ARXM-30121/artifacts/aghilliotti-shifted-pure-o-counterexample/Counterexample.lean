import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace ShiftedPureO

abbrev M3 := ℕ × ℕ × ℕ
abbrev M4 := ℕ × ℕ × ℕ × ℕ

def degree (m : M3) : ℕ := m.1 + m.2.1 + m.2.2

def rank (d : ℕ) : Finset M3 :=
  (Finset.range (d+1)).biUnion fun a =>
    (Finset.range (d-a+1)).image fun b => (a,b,d-a-b)

theorem mem_rank (d : ℕ) (m : M3) : m ∈ rank d ↔ degree m = d := by
  rcases m with ⟨a,b,c⟩
  simp only [rank, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, j, hj, heq⟩
    cases heq
    unfold degree
    change a+b+(d-a-b)=d
    omega
  · intro h
    have hc : a+b+c=d := h
    refine ⟨a, by omega, b, by omega, ?_⟩
    have heq : d-a-b=c := by omega
    rw [heq]

def divides (m t : M3) : Bool := m.1 ≤ t.1 && m.2.1 ≤ t.2.1 && m.2.2 ≤ t.2.2

def covered (tops : Finset M3) (d : ℕ) : Finset M3 :=
  (rank d).filter fun m => ∃ t ∈ tops, divides m t = true

def allowed (m : M3) : Finset M3 := (rank 5).filter fun t => divides m t = false


/-- Weight table for the three shapes of a missing cubic. Each allowed quintic has weight at most 10. -/
def baseWeight (m q : M3) : Nat := match m,q with
  | (3, 0, 0), (0, 0, 4) => 6
  | (3, 0, 0), (0, 1, 3) => 4
  | (3, 0, 0), (0, 2, 2) => 6
  | (3, 0, 0), (0, 3, 1) => 4
  | (3, 0, 0), (0, 4, 0) => 6
  | (3, 0, 0), (1, 0, 3) => 4
  | (3, 0, 0), (1, 1, 2) => 2
  | (3, 0, 0), (1, 2, 1) => 2
  | (3, 0, 0), (1, 3, 0) => 4
  | (3, 0, 0), (2, 0, 2) => 6
  | (3, 0, 0), (2, 1, 1) => 2
  | (3, 0, 0), (2, 2, 0) => 6
  | (2, 1, 0), (0, 0, 4) => 10
  | (2, 1, 0), (0, 3, 1) => 5
  | (2, 1, 0), (0, 4, 0) => 5
  | (2, 1, 0), (1, 1, 2) => 10
  | (2, 1, 0), (1, 3, 0) => 5
  | (2, 1, 0), (2, 0, 2) => 10
  | (2, 1, 0), (4, 0, 0) => 10
  | (1, 1, 1), (0, 0, 4) => 10
  | (1, 1, 1), (0, 2, 2) => 10
  | (1, 1, 1), (0, 4, 0) => 10
  | (1, 1, 1), (2, 0, 2) => 10
  | (1, 1, 1), (2, 2, 0) => 10
  | (1, 1, 1), (4, 0, 0) => 10
  | _,_ => 0

/-- Rename variables to put the missing cubic into one of the three shapes. -/
def weight (m q : M3) : Nat := match m with
  | (0, 0, 3) => baseWeight (3, 0, 0) (q.2.2, q.1, q.2.1)
  | (0, 1, 2) => baseWeight (2, 1, 0) (q.2.2, q.2.1, q.1)
  | (0, 2, 1) => baseWeight (2, 1, 0) (q.2.1, q.2.2, q.1)
  | (0, 3, 0) => baseWeight (3, 0, 0) (q.2.1, q.1, q.2.2)
  | (1, 0, 2) => baseWeight (2, 1, 0) (q.2.2, q.1, q.2.1)
  | (1, 1, 1) => baseWeight (1, 1, 1) (q.1, q.2.1, q.2.2)
  | (1, 2, 0) => baseWeight (2, 1, 0) (q.2.1, q.1, q.2.2)
  | (2, 0, 1) => baseWeight (2, 1, 0) (q.1, q.2.2, q.2.1)
  | (2, 1, 0) => baseWeight (2, 1, 0) (q.1, q.2.1, q.2.2)
  | (3, 0, 0) => baseWeight (3, 0, 0) (q.1, q.2.1, q.2.2)
  | _ => 0

def required (m : M3) : Finset M3 := (rank 4).filter fun q => divides m q = false

theorem divides_trans {a b c : M3} (hab : divides a b = true) (hbc : divides b c = true) :
    divides a c = true := by
  simp only [divides, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨⟨Nat.le_trans hab.1.1 hbc.1.1, Nat.le_trans hab.1.2 hbc.1.2⟩,
    Nat.le_trans hab.2 hbc.2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ m ∈ rank 3,
    (required m).card = 12 ∧
    50 < ∑ q ∈ required m, weight m q ∧
    ∀ t ∈ allowed m, (∑ q ∈ required m, if divides q t then weight m q else 0) ≤ 10 := by
  decide

theorem covered_subset (tops : Finset M3) (d : Nat) : covered tops d ⊆ rank d :=
  Finset.filter_subset _ _

theorem full_top_rank (tops : Finset M3) (d : Nat) (same : ∀ t ∈ tops, degree t = d) :
    covered tops d = tops := by
  ext m
  simp only [covered, Finset.mem_filter, mem_rank]
  constructor
  · rintro ⟨hm, t, tmem, hdiv⟩
    have ht := same t tmem
    simp only [divides, Bool.and_eq_true, decide_eq_true_eq] at hdiv
    rcases m with ⟨a,b,c⟩
    rcases t with ⟨a',b',c'⟩
    rcases hdiv with ⟨⟨ha,hb⟩,hc⟩
    change a ≤ a' at ha
    change b ≤ b' at hb
    change c ≤ c' at hc
    change a+b+c=d at hm
    change a'+b'+c'=d at ht
    have eqa : a = a' := by omega
    have eqb : b = b' := by omega
    have eqc : c = c' := by omega
    simpa only [eqa,eqb,eqc] using tmem
  · intro hm
    exact ⟨same m hm, m, hm, by simp [divides]⟩

def IsPure3 (d : Nat) (counts : List Nat) : Prop :=
  ∃ tops : Finset M3, (∀ m ∈ tops, degree m = d) ∧
    ∀ i < counts.length, (covered tops i).card = counts[i]?.getD 0

theorem impossible : ¬ IsPure3 5 [1,3,6,9,12,5] := by
  rintro ⟨tops, degree_tops, counts⟩
  have h3 : (covered tops 3).card = 9 := counts 3 (by decide)
  have h4 : (covered tops 4).card = 12 := counts 4 (by decide)
  have h5 : (covered tops 5).card = 5 := counts 5 (by decide)
  rw [full_top_rank tops 5 degree_tops] at h5
  have large : (rank 3).card = 10 := by decide
  have card_difference := Finset.card_sdiff_add_card_eq_card (covered_subset tops 3)
  have positive : 0 < (rank 3 \ covered tops 3).card := by omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp positive
  have hm' := Finset.mem_sdiff.mp hm
  obtain ⟨hreq, htotal, htop⟩ := certificate m hm'.1
  have topsOK : tops ⊆ allowed m := by
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨(mem_rank 5 t).mpr (degree_tops t ht), ?_⟩
    cases eq : divides m t
    · rfl
    · exfalso
      exact hm'.2 (Finset.mem_filter.mpr ⟨hm'.1, t, ht, eq⟩)
  have incl : covered tops 4 ⊆ required m := by
    intro q hq
    obtain ⟨hq', t, ht, hdiv⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_filter.mpr
    refine ⟨hq', ?_⟩
    cases eq : divides m q
    · rfl
    · exfalso
      exact hm'.2 (Finset.mem_filter.mpr ⟨hm'.1, t, ht, divides_trans eq hdiv⟩)
  have eq : covered tops 4 = required m := Finset.eq_of_subset_of_card_le incl (by omega)
  have hsum : (∑ q ∈ required m, weight m q) ≤ 50 := by
    calc
      _ ≤ ∑ q ∈ required m, ∑ t ∈ tops, if divides q t then weight m q else 0 := by
        apply Finset.sum_le_sum
        intro q hq
        have cover : q ∈ covered tops 4 := eq ▸ hq
        obtain ⟨_, t, ht, hdiv⟩ := Finset.mem_filter.mp cover
        have hterm := Finset.single_le_sum (f := fun t => if divides q t then weight m q else 0)
          (fun _ _ => Nat.zero_le _) ht
        simpa only [hdiv, Bool.true_eq, ite_true] using hterm
      _ = ∑ t ∈ tops, ∑ q ∈ required m, if divides q t then weight m q else 0 := Finset.sum_comm
      _ ≤ ∑ _t ∈ tops, 10 := Finset.sum_le_sum fun t ht => htop t (topsOK ht)
      _ = 50 := by simp [h5]
  omega

def rank4 (d : Nat) : Finset M4 :=
  (Finset.range (d+1)).biUnion (fun x =>
    (rank (d-x)).image fun m => (x,m))

def divides4 (m t : M4) : Bool := m.1 ≤ t.1 && divides m.2 t.2

def covered4 (tops : Finset M4) (d : Nat) : Finset M4 :=
  (rank4 d).filter fun m => ∃ t ∈ tops, divides4 m t = true

def degree4 (m : M4) : Nat := m.1 + degree m.2

def profile3 (tops : Finset M3) (d : Nat) : List Nat :=
  (List.range (d+1)).map (fun i => (covered tops i).card)

def profile4 (tops : Finset M4) (d : Nat) : List Nat :=
  (List.range (d+1)).map (fun i => (covered4 tops i).card)

def leftTops : Finset M3 := {(4,1,0)}
def rightTops : Finset M4 := {(0,0,1,3),(0,2,1,1),(1,1,0,2),(1,3,0,0)}
def diffTops : Finset M3 := {(4,0,0),(3,1,0),(2,2,0)}

def shiftedSum (h h' : List Nat) : List Nat := 1 :: h.tail.zipWith (· + ·) h'

def firstDifference (h : List Nat) : List Nat := 1 :: h.zipWith (fun a b => b-a) h.tail

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem actual_inputs :
    (∀ m ∈ leftTops, degree m = 5) ∧
    (∀ m ∈ rightTops, degree4 m = 4) ∧
    profile3 leftTops 5 = [1,2,2,2,2,1] ∧
    profile4 rightTops 4 = [1,4,7,10,4] ∧
    shiftedSum (profile3 leftTops 5) (profile4 rightTops 4) = [1,3,6,9,12,5] ∧
    firstDifference ([1,3,6,9,12,5].take 5) = profile3 diffTops 4 ∧
    profile3 diffTops 4 = [1,2,3,3,3] := by
  decide


theorem differentiable_range :
    ([1,3,6,9,12] : List Nat).Pairwise (· < ·) ∧ 5 < 12 ∧
    ∀ m ∈ diffTops, degree m = 4 := by
  decide

theorem shifted_sum_is_not_pure :
    ¬ IsPure3 5 (shiftedSum (profile3 leftTops 5) (profile4 rightTops 4)) := by
  rw [actual_inputs.2.2.2.2.1]
  exact impossible

end ShiftedPureO
