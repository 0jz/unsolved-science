import Std

namespace ARXC30036

abbrev Letter := Fin 3

/-- Leech's 13-uniform ternary morphism, expressed at each position. -/
def block (a : Letter) (r : Nat) : Letter :=
  ⟨((([0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0] : List Nat)[r]?.getD 0) + a.val) % 3,
    Nat.mod_lt _ (by decide)⟩

def pair (a b : Letter) (r : Nat) : Letter :=
  if r < 13 then block a r else block b (r - 13)

theorem block_first : ∀ a : Letter, block a 0 = a := by decide

theorem block_last : ∀ a : Letter, block a 12 = a := by decide

theorem block_adjacent :
    ∀ (a : Letter) (r : Fin 12), block a r.val ≠ block a (r.val + 1) := by decide

/-- Every possible square of period 1 through 7 fits in two blocks. -/
theorem short_pair :
    ∀ (a b : Letter) (r : Fin 13) (d : Fin 7), a ≠ b →
      ∃ j : Fin 7, j.val < d.val + 1 ∧
        pair a b (r.val + j.val) ≠ pair a b (r.val + d.val + 1 + j.val) := by
  decide

/-- Encode the seven cyclic increments of an eight-letter factor. -/
def phaseKey (f : Fin 8 → Letter) : Nat :=
  (List.ofFn fun j : Fin 7 =>
    if ((f ⟨j.val, by omega⟩).val + 1) % 3 = (f ⟨j.val + 1, by omega⟩).val
    then 1 else 0).foldl (fun key bit => 2 * key + bit) 0

def phaseOf (f : Fin 8 → Letter) : Option Nat :=
  let keys : List (List Nat) :=
    [[97], [67], [7], [15], [30], [60], [120, 121], [113, 115],
     [99, 103], [70, 78], [28, 12], [56, 24], [112, 48]]
  keys.findIdx? (fun k => k.contains (phaseKey f))

theorem phase_lookup : ∀ (a b : Letter) (r : Fin 13), a ≠ b →
    phaseOf (fun j => pair a b (r.val + j.val)) = some r.val := by
  decide

/-- A length-eight factor determines its offset modulo 13. -/
theorem phase_pair (a b c e : Letter) (r s : Fin 13) (ab : a ≠ b) (ce : c ≠ e)
    (same : ∀ j : Fin 8, pair a b (r.val + j.val) = pair c e (s.val + j.val)) :
    r = s := by
  have h := congrArg phaseOf (funext same)
  rw [phase_lookup a b r ab, phase_lookup c e s ce] at h
  exact Fin.ext (Option.some.inj h)

/-- The letters of the fixed point, indexed from zero. -/
def word (n : Nat) : Letter :=
  match n with
  | 0 => 0
  | m + 1 => block (word ((m + 1) / 13)) ((m + 1) % 13)
termination_by n
decreasing_by omega

theorem word_decompose (n : Nat) :
    word n = block (word (n / 13)) (n % 13) := by
  cases n with
  | zero => simp only [Nat.zero_div, Nat.zero_mod, block_first]
  | succ m => rw [word]

theorem word_at (i r : Nat) (hr : r < 13) :
    word (13 * i + r) = block (word i) r := by
  rw [word_decompose]
  congr 2 <;> omega

theorem adjacent (n : Nat) : word n ≠ word (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % 13 < 12
    · have hn' : n + 1 = 13 * (n / 13) + (n % 13 + 1) := by omega
      have right := word_at (n / 13) (n % 13 + 1) (by omega)
      rw [← hn'] at right
      rw [word_decompose n, right]
      exact block_adjacent (word (n / 13)) ⟨n % 13, h⟩
    · have hr : n % 13 = 12 := by omega
      have hn' : n + 1 = 13 * (n / 13 + 1) + 0 := by omega
      rw [word_decompose n, hr, block_last, hn', word_at _ _ (by omega), block_first]
      exact ih (n / 13) (by omega)

theorem word_pair (n j : Nat) (hj : n % 13 + j < 26) :
    word (n + j) =
      pair (word (n / 13)) (word (n / 13 + 1)) (n % 13 + j) := by
  unfold pair
  split
  · rename_i h
    have hh : n + j = 13 * (n / 13) + (n % 13 + j) := by omega
    rw [hh, word_at _ _ h]
  · rename_i h
    have hh : n + j = 13 * (n / 13 + 1) + (n % 13 + j - 13) := by omega
    rw [hh, word_at _ _ (by omega)]

def SquareAt (i d : Nat) : Prop :=
  ∀ j : Nat, j < d → word (i + j) = word (i + d + j)

theorem no_square (d : Nat) (positive : 0 < d) (i : Nat) : ¬ SquareAt i d := by
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro square
    let r : Fin 13 := ⟨i % 13, by omega⟩
    by_cases small : d < 8
    · let p : Fin 7 := ⟨d - 1, by omega⟩
      obtain ⟨j, hj, distinct⟩ :=
        short_pair (word (i / 13)) (word (i / 13 + 1)) r p (adjacent (i / 13))
      have hp : p.val + 1 = d := by dsimp [p]; omega
      have hj' : j.val < d := by omega
      -- Use the same two blocks to read both halves of a short square.
      have hh : i + d + j.val = i + (d + j.val) := by omega
      have second := word_pair i (d + j.val) (by omega)
      rw [← hh] at second
      have first := word_pair i j.val (by omega)
      have he := (first.symm.trans (square j.val hj')).trans second
      apply distinct
      change pair _ _ (i % 13 + j.val) = pair _ _ (i % 13 + p.val + 1 + j.val)
      simpa only [Nat.add_assoc, ← hp] using he
    · let s : Fin 13 := ⟨(i + d) % 13, by omega⟩
      have offsets := phase_pair
        (word (i / 13)) (word (i / 13 + 1))
        (word ((i + d) / 13)) (word ((i + d) / 13 + 1))
        r s (adjacent _) (adjacent _) (by
          intro j
          exact (word_pair i j.val (by omega)).symm.trans
            ((square j.val (by omega)).trans (word_pair (i + d) j.val (by omega))))
      have hoff := congrArg Fin.val offsets
      change i % 13 = (i + d) % 13 at hoff
      let k := d / 13
      have hd : d = 13 * k := by dsimp [k]; omega
      have hk : 0 < k := by omega
      apply ih k (by omega) hk (i / 13)
      intro j hj
      let offset := 13 * j + 12 - i % 13
      have hleft : i + offset = 13 * (i / 13 + j) + 12 := by dsimp [offset]; omega
      have hright : i + d + offset = 13 * (i / 13 + k + j) + 12 := by omega
      have equality := square offset (by dsimp [offset]; omega)
      rw [hleft, hright, word_at _ _ (by omega), word_at _ _ (by omega),
          block_last, block_last] at equality
      exact equality

def Reads (w : Nat → Letter) (i : Nat) (letters : List Letter) : Prop :=
  ∀ j : Nat, ∀ hj : j < letters.length, w (i + j) = letters[j]

def patternImage (a b c : List Letter) : List Letter :=
  (a ++ a) ++ (b ++ a ++ a ++ c ++ b ++ a ++ a ++ b)

/-- No non-erasing image of the pattern in Question 1.1.03.4 occurs. -/
theorem avoids_aabaacbaab (i : Nat) (a b c : List Letter)
    (ha : a ≠ []) : ¬ Reads word i (patternImage a b c) := by
  intro occurrence
  have hp : 0 < a.length := List.length_pos_iff.mpr ha
  apply no_square a.length hp i
  intro j hj
  have h₁ : j < (patternImage a b c).length := by simp [patternImage]; omega
  have h₂ : a.length + j < (patternImage a b c).length := by
    simp [patternImage]; omega
  have first := occurrence j h₁
  have second := occurrence (a.length + j) h₂
  have h₃ : j < (a ++ a).length := by simp; omega
  have h₄ : a.length + j < (a ++ a).length := by simp; omega
  simp only [patternImage, List.getElem_append_left h₃,
    List.getElem_append_left hj] at first
  simp only [patternImage, List.getElem_append_left h₄,
    List.getElem_append_right (show a.length ≤ a.length + j by omega),
    Nat.add_sub_cancel_left] at second
  simpa [Nat.add_assoc] using first.trans second.symm

/-- An explicit prolongable ternary morphism and its infinite avoiding fixed point. -/
theorem question_1_1_03_4 :
    ∃ (g : Letter → Fin 13 → Letter) (w : Nat → Letter),
      w 0 = 0 ∧ g 0 0 = 0 ∧
      (∀ (n : Nat) (r : Fin 13), w (13 * n + r.val) = g (w n) r) ∧
      (∀ (i : Nat) (a b c : List Letter), a ≠ [] → b ≠ [] → c ≠ [] →
        ¬ Reads w i (patternImage a b c)) := by
  refine ⟨fun a r => block a r.val, word, ?_, block_first 0, ?_, ?_⟩
  · rw [word]
  · intro n r
    exact word_at n r.val r.isLt
  · intro i a b c ha _ _
    exact avoids_aabaacbaab i a b c ha

namespace Factorization

variable {A I Q : Type}

def run (step : Q → I → Q) (q : Q) (indices : List I) : Q :=
  indices.foldl step q

abbrev Piece (I A : Type) := I × List A

def spelling : List (Piece I A) → List A
  | [] => []
  | (_, p) :: ps => p ++ spelling ps

/-- A graph vertex consists of the remaining suffix and controller state.
    A label records both its index and the prefix consumed by its edge. -/
def labelledWalk (step : Q → I → Q) (permitted : Piece I A → Prop) :
    List A × Q → List (Piece I A) → List A × Q → Prop
  | v, [], dest => v = dest
  | (suffix, q), p :: ps, dest =>
      ∃ rest, suffix = p.2 ++ rest ∧ permitted p ∧
        labelledWalk step permitted (rest, step q p.1) ps dest

/-- The label sequence of a walk is exactly a compatible factorization
    of the consumed part. Its length equals the number of edges. -/
theorem labelled_walk_iff (step : Q → I → Q) (permitted : Piece I A → Prop)
    (ps : List (Piece I A)) (source tail : List A) (q finish : Q) :
    labelledWalk step permitted (source, q) ps (tail, finish) ↔
      source = spelling ps ++ tail ∧
      (∀ p ∈ ps, permitted p) ∧
      run step q (ps.map Prod.fst) = finish := by
  induction ps generalizing source q with
  | nil => simp [labelledWalk, spelling, run]
  | cons p ps ih =>
    constructor
    · rintro ⟨rest, hsource, hpiece, hwalk⟩
      obtain ⟨hrest, hpieces, hfinish⟩ := (ih rest (step q p.1)).mp hwalk
      refine ⟨?_, ?_, hfinish⟩
      · simp [spelling, hsource, hrest, List.append_assoc]
      · simpa [List.forall_mem_cons] using And.intro hpiece hpieces
    · rintro ⟨hsource, hpieces, hfinish⟩
      refine ⟨spelling ps ++ tail, ?_, hpieces p (by simp), ?_⟩
      · simpa [spelling, List.append_assoc] using hsource
      · exact (ih _ _).mpr ⟨rfl, fun p hp => hpieces p (by simp [hp]), hfinish⟩

/-- Reachability by exactly a given number of edges, for a finite vertex list. -/
def layer {V : Type} (vertices : List V) (edge : V → V → Bool)
    (accept : V → Bool) : Nat → List V
  | 0 => vertices.filter accept
  | n + 1 =>
      let previous := layer vertices edge accept n
      vertices.filter fun v => previous.any (edge v)

def walkLength {V : Type} (vertices : List V) (edge : V → V → Bool)
    (accept : V → Bool) : Nat → V → Prop
  | 0, v => accept v = true
  | n + 1, v =>
      ∃ u ∈ vertices, edge v u = true ∧ walkLength vertices edge accept n u

theorem layer_iff {V : Type} (vertices : List V) (edge : V → V → Bool)
    (accept : V → Bool) (n : Nat) (v : V) :
    v ∈ layer vertices edge accept n ↔
      v ∈ vertices ∧ walkLength vertices edge accept n v := by
  induction n generalizing v with
  | zero => simp [layer, walkLength]
  | succ n ih =>
    simp only [layer, walkLength, List.mem_filter, List.any_eq_true, ih]
    constructor
    · rintro ⟨hv, u, ⟨hu, path⟩, step⟩
      exact ⟨hv, u, hu, step, path⟩
    · rintro ⟨hv, u, hu, step, path⟩
      exact ⟨hv, u, ⟨hu, path⟩, step⟩

end Factorization
end ARXC30036
