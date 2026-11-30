import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Dedup

namespace NonpurePermutationInterval

abbrev Word := List Nat

/-- Replace each entry of a word with distinct entries by its one-based rank. -/
def standardize (word : Word) : Word :=
  word.map fun x => 1 + word.countP (· < x)

/-- Distinct, nonempty, proper patterns. A permutation can occur more than once,
but it contributes only once to the Möbius recurrence. -/
def properPatterns (word : Word) : List Word :=
  ((word.sublists.filter fun s => !s.isEmpty && s.length < word.length)
    |>.map standardize).dedup

def PatternLT (p q : Word) : Prop := p ∈ properPatterns q

theorem patternLT_iff (p q : Word) :
    PatternLT p q ↔
      ∃ s : Word, s.Sublist q ∧ s ≠ [] ∧ s.length < q.length ∧ standardize s = p := by
  simp [PatternLT, properPatterns, List.mem_sublists, and_assoc]

theorem patternLT_length {p q : Word} (h : PatternLT p q) : p.length < q.length := by
  obtain ⟨s, _, _, hs, rfl⟩ := (patternLT_iff p q).mp h
  simpa [standardize] using hs

theorem properPatterns_nodup (p : Word) : (properPatterns p).Nodup :=
  List.nodup_dedup _

instance (p q : Word) : Decidable (PatternLT p q) :=
  inferInstanceAs (Decidable (p ∈ properPatterns q))

def Comparable (p q : Word) : Prop := p = q ∨ PatternLT p q ∨ PatternLT q p

instance (p q : Word) : Decidable (Comparable p q) :=
  inferInstanceAs (Decidable (p = q ∨ PatternLT p q ∨ PatternLT q p))

private def mobiusAt : Nat → Word → Int
  | 0, _ => 0
  | fuel + 1, p =>
    if p = [1] then 1 else -((properPatterns p).map (mobiusAt fuel)).sum

private theorem mobiusAt_congr (fuel other : Nat) (p : Word)
    (hp : p.length ≤ fuel) (ho : p.length ≤ other) :
    mobiusAt fuel p = mobiusAt other p := by
  induction fuel generalizing other p with
  | zero =>
    have hnil : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
    subst p
    cases other <;> rfl
  | succ fuel ih =>
    cases other with
    | zero =>
      have hnil : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ho)
      subst p
      rfl
    | succ other =>
      by_cases h : p = [1]
      · simp [mobiusAt, h]
      · simp only [mobiusAt, ite_eq_right h]
        congr 2
        apply List.map_congr_left
        intro q hq
        have hlt := patternLT_length hq
        exact ih other q (by omega) (by omega)

/-- Principal Möbius function, evaluated with only as much recursion as the
permutation's length can require. -/
def mobius (p : Word) : Int := mobiusAt p.length p

theorem mobius_one : mobius [1] = 1 := by decide

theorem mobius_recursion (p : Word) (h : p ≠ [1]) :
    mobius p = -((properPatterns p).map mobius).sum := by
  unfold mobius at ⊢
  cases hlen : p.length with
  | zero =>
    have hnil : p = [] := List.length_eq_zero_iff.mp hlen
    subst p
    rfl
  | succ len =>
    simp only [mobiusAt, ite_eq_right h]
    congr 2
    apply List.map_congr_left
    intro q hq
    have hlt := patternLT_length hq
    exact mobiusAt_congr len q.length q (by omega) (Nat.le_refl _)

/-- Select vertices of the open principal interval (1, p) by Möbius value. -/
def vertices (p : Word) (keep : Int → Bool) : List Word :=
  (properPatterns p).filter fun q => decide (PatternLT [1] q) && keep (mobius q)

theorem mem_vertices_iff {p q : Word} {keep : Int → Bool} :
    q ∈ vertices p keep ↔ PatternLT [1] q ∧ PatternLT q p ∧ keep (mobius q) = true := by
  simp only [vertices, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  change (_ ∧ _ ∧ _) ↔ _
  exact and_left_comm

/-- A facet of the order complex is a chain that admits no new vertex. -/
def Facet (nodes chain : List Word) : Prop :=
  chain.Pairwise PatternLT ∧
  (∀ q ∈ chain, q ∈ nodes) ∧
  (∀ q ∈ nodes, (∀ v ∈ chain, Comparable q v) → q ∈ chain)

def top : Word := [2, 3, 5, 1, 6, 7, 4]

def shortChain : List Word :=
  [[1, 2], [1, 3, 2], [1, 3, 4, 2], [2, 3, 1, 5, 6, 4]]

def longChain : List Word :=
  [[1, 2], [1, 3, 2], [1, 3, 4, 2], [3, 1, 4, 5, 2], [2, 4, 1, 5, 6, 3]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem nonpure_2351674 :
    Facet (vertices top (· != 0)) shortChain ∧ Facet (vertices top (· != 0)) longChain ∧
      shortChain.length ≠ longChain.length := by
  unfold Facet
  decide

theorem top_is_permutation : top ≠ [] ∧ top.Nodup ∧ standardize top = top := by decide

theorem principal_nonzero_complex_need_not_be_pure :
    ∃ p : Word, (p ≠ [] ∧ p.Nodup ∧ standardize p = p) ∧
      ∃ c d : List Word, Facet (vertices p (· != 0)) c ∧ Facet (vertices p (· != 0)) d ∧
        c.length ≠ d.length :=
  ⟨top, top_is_permutation, shortChain, longChain, nonpure_2351674⟩

def zeroShortChain : List Word :=
  [[1, 2, 3], [1, 2, 4, 3], [2, 3, 1, 5, 4]]

def zeroLongChain : List Word :=
  [[1, 2, 3], [1, 2, 3, 4], [1, 2, 3, 4, 5], [1, 2, 4, 5, 6, 3]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The literal zero-value version in the earlier preprint also fails. -/
theorem zero_complex_also_nonpure_2351674 :
    Facet (vertices top (· == 0)) zeroShortChain ∧
      Facet (vertices top (· == 0)) zeroLongChain ∧
      zeroShortChain.length ≠ zeroLongChain.length := by
  unfold Facet
  decide

end NonpurePermutationInterval
