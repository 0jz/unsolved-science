import Init

namespace ARXM30143

def Step (s t : Fin 4) : Prop :=
  (s = 0 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 2)

/-- Every admissible bounded state path has an internal mark. -/
theorem marked_position (s : Nat → Fin 4) (n : Nat)
    (start : s 0 = 0) (finish : s (n + 1) = 2)
    (steps : ∀ j < n + 1, Step (s j) (s (j + 1))) :
    ∃ j, 0 < j ∧ j ≤ n ∧ s j = 1 := by
  classical
  by_cases mark : ∃ j, 0 < j ∧ j ≤ n ∧ s j = 1
  · exact mark
  · have all_zero : ∀ j ≤ n + 1, s j = 0 := by
      intro j
      induction j with
      | zero => intro _; exact start
      | succ j ih =>
        intro hj
        have hzero := ih (by omega)
        have step := steps j (by omega)
        have noMark : s (j + 1) ≠ 1 := by
          by_cases h : j + 1 ≤ n
          · exact fun hmark => mark ⟨j + 1, by omega, h, hmark⟩
          · have eq : j + 1 = n + 1 := by omega
            rw [eq, finish]
            decide
        cases step with
        | inl h => exact h.2
        | inr rest =>
          cases rest with
          | inl h => exact False.elim (noMark h.2)
          | inr rest =>
            cases rest with
            | inl h =>
              have eq : (0 : Fin 4) = 1 := hzero.symm.trans h.1
              exact False.elim ((by decide : (0 : Fin 4) ≠ 1) eq)
            | inr h =>
              have eq : (0 : Fin 4) = 2 := hzero.symm.trans h.1
              exact False.elim ((by decide : (0 : Fin 4) ≠ 2) eq)
    have eq := all_zero (n + 1) (Nat.le_refl _)
    rw [finish] at eq
    exact False.elim ((by decide : (2 : Fin 4) ≠ 0) eq)

private theorem fin_injective_le (r p : Nat) (f : Fin r → Fin p)
    (inj : ∀ ⦃i j⦄, f i = f j → i = j) : r ≤ p := by
  induction r generalizing p with
  | zero => omega
  | succ r ih =>
    cases p with
    | zero =>
      have h := (f ⟨0, Nat.zero_lt_succ r⟩).isLt
      omega
    | succ p =>
      let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
      let pivot := (f last).val
      let lift (i : Fin r) : Fin (r + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have avoid (i : Fin r) : (f (lift i)).val ≠ pivot := by
        intro eq
        have e := inj (Fin.ext eq)
        have ev := congrArg Fin.val e
        have hi := i.isLt
        change i.val = r at ev
        omega
      let compress (i : Fin r) : Fin p :=
        let v := (f (lift i)).val
        ⟨if v < pivot then v else v - 1, by
          have hv := (f (lift i)).isLt
          have hp := (f last).isLt
          change pivot < p + 1 at hp
          have hn := avoid i
          change v ≠ pivot at hn
          change v < p + 1 at hv
          split <;> omega⟩
      have compressed_inj : ∀ ⦃i j⦄, compress i = compress j → i = j := by
        intro i j h
        have eq := congrArg Fin.val h
        have hi := avoid i
        have hj := avoid j
        change (if (f (lift i)).val < pivot then (f (lift i)).val
            else (f (lift i)).val - 1) =
          (if (f (lift j)).val < pivot then (f (lift j)).val
            else (f (lift j)).val - 1) at eq
        have same : (f (lift i)).val = (f (lift j)).val := by
          split at eq <;> split at eq <;> omega
        have e := inj (Fin.ext same)
        exact Fin.ext (congrArg (fun k : Fin (r + 1) => k.val) e)
      exact Nat.succ_le_succ (ih p compress compressed_inj)

/-- Guarded clique collisions cannot fit more vertices than there are marks. -/
theorem clique_capacity (r p : Nat) (trail : Fin r → Nat → Fin 4)
    (start : ∀ v, trail v 0 = 0)
    (finish : ∀ v, trail v (p + 1) = 2)
    (steps : ∀ v j, j < p + 1 → Step (trail v j) (trail v (j + 1)))
    (no_collision : ∀ u v, u ≠ v → ∀ j, 0 < j → j ≤ p →
      trail u j = 1 → trail v j = 1 → False) : r ≤ p := by
  classical
  have marked (v) := marked_position (trail v) p (start v) (finish v) (steps v)
  let position (v) := Classical.choose (marked v)
  have spec (v) : 0 < position v ∧ position v ≤ p ∧ trail v (position v) = 1 :=
    Classical.choose_spec (marked v)
  let mark (v : Fin r) : Fin p := ⟨position v - 1, by have h := spec v; omega⟩
  apply fin_injective_le r p mark
  intro u v h
  by_cases equal : u = v
  · exact equal
  · exfalso
    have d := congrArg Fin.val h
    change position u - 1 = position v - 1 at d
    have hu := spec u
    have hv := spec v
    have same : position v = position u := by omega
    exact no_collision u v equal (position u) hu.1 hu.2.1 hu.2.2 (same ▸ hv.2.2)

/-- The explicit marked trail obeys all state transitions. -/
theorem prescribed_trail_legal (m j : Nat) :
    Step (if j < m then 0 else if j = m then 1 else 2)
      (if j + 1 < m then 0 else if j + 1 = m then 1 else 2) := by
  by_cases before : j < m
  · by_cases next_before : j + 1 < m
    · rw [ite_eq_left before, ite_eq_left next_before]
      exact Or.inl ⟨rfl, rfl⟩
    · have next_at : j + 1 = m := by omega
      rw [ite_eq_left before, ite_eq_right next_before, ite_eq_left next_at]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · have next_before : ¬ j + 1 < m := by omega
    have next_at : j + 1 ≠ m := by omega
    by_cases at_mark : j = m
    · rw [ite_eq_right before, ite_eq_left at_mark, ite_eq_right next_before, ite_eq_right next_at]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rw [ite_eq_right before, ite_eq_right at_mark, ite_eq_right next_before, ite_eq_right next_at]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- The finite capacity pairs are an antichain in the coordinatewise order. -/
theorem capacities_antichain {q : Nat} (i j : Fin (q + 1))
    (le₁ : i.val + 1 ≤ j.val + 1) (le₂ : q + 1 - i.val ≤ q + 1 - j.val) :
    i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- A complete guard configuration in a free union lies within a single side. -/
theorem clique_lies_in_one_side
    {α : Type} {n : Nat} (left right : α → Prop) (linked : α → α → Prop)
    (t : Fin n → α)
    (covered : ∀ i, left (t i) ∨ right (t i))
    (all_linked : ∀ i j, i ≠ j → linked (t i) (t j))
    (cross : ∀ a b, left a → ¬ right a → right b → ¬ left b → ¬ linked a b) :
    (∀ i, left (t i)) ∨ (∀ i, right (t i)) := by
  classical
  by_cases all_left : ∀ i, left (t i)
  · exact Or.inl all_left
  · apply Or.inr
    obtain ⟨j, hj⟩ := Classical.not_forall.mp all_left
    have right_j : right (t j) := (covered j).resolve_left hj
    intro i
    by_cases right_i : right (t i)
    · exact right_i
    · exfalso
      have left_i := (covered i).resolve_right right_i
      have diff : i ≠ j := fun eq => right_i (eq.symm ▸ right_j)
      exact cross (t i) (t j) left_i right_i right_j hj (all_linked i j diff)

private theorem least_nat_witness (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  classical
  have below : ∀ n, p n → ∃ k, p k ∧ ∀ m, p m → k ≤ m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases smaller : ∃ m, m < n ∧ p m
      · obtain ⟨m, lt, hm⟩ := smaller
        exact ih m lt hm
      · refine ⟨n, hn, ?_⟩
        intro m hm
        have hnlt : ¬ m < n := fun hlt => smaller ⟨m, hlt, hm⟩
        omega
  obtain ⟨n, hn⟩ := h
  exact below n hn

/-- Abstract persistence theorem. Each capacity has an induced witness in a
bounded-ranked realization set of every self-copy. A witness cannot lie in a
realization set of a different capacity. -/
theorem persistent_of_boundary_witness
    {q : Nat} {Boundary : Type}
    (realizes : Fin (q + 1) → Boundary → Nat → Prop)
    (eligible : Nat → Prop) (copies : (Nat → Nat) → Prop)
    (W : Fin (q + 1) → Type) (w0 : ∀ i, W i)
    (witness : ∀ i, (W i → Nat) → Prop)
    (rank : Boundary → Nat) (rank_inj : ∀ {B C}, rank B = rank C → B = C)
    (eligible_of_realizes : ∀ i B x, realizes i B x → eligible x)
    (parts : ∀ f, copies f → ∀ i,
      ∃ B, ∀ m : Nat, ∀ col : Nat → Fin (q + 1) × Fin (m + 1),
        ∃ e : W i → Nat, witness i e ∧
          (∀ v, ∃ x, f x = e v) ∧
          (∀ v, realizes i B (e v)) ∧ (∀ v, col (e v) = col (e (w0 i))))
    (excluded : ∀ i j, i ≠ j → ∀ B e, witness i e →
        (∀ v, realizes j B (e v)) → False) :
    ∃ color : Nat → Fin (q + 1),
      ∀ f, copies f → ∀ i, ∃ x, eligible (f x) ∧ color (f x) = i := by
  classical
  let candidate (x n : Nat) : Prop := ∃ i B, realizes i B x ∧ rank B = n
  let minimum (x : Nat) : Nat :=
    if h : ∃ n, candidate x n then
      Classical.choose (least_nat_witness (candidate x) h)
    else 0
  have minimum_spec (x) (hx : ∃ n, candidate x n) :
      candidate x (minimum x) ∧ ∀ n, candidate x n → minimum x ≤ n := by
    simp only [minimum, dite_eq_left hx]
    exact Classical.choose_spec (least_nat_witness (candidate x) hx)
  let color (x : Nat) : Fin (q + 1) :=
    if hx : ∃ n, candidate x n then
      Classical.choose (minimum_spec x hx).1
    else 0
  have color_spec (x) (hx : ∃ n, candidate x n) :
      ∃ B, realizes (color x) B x ∧ rank B = minimum x := by
    simp only [color, dite_eq_left hx]
    exact Classical.choose_spec (minimum_spec x hx).1
  refine ⟨color, ?_⟩
  intro f hf i
  obtain ⟨B, hB⟩ := parts f hf i
  let paired (x : Nat) : Fin (q + 1) × Fin (rank B + 1) :=
    (color x, ⟨min (minimum x) (rank B),
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  obtain ⟨e, he, in_copy, in_boundary, mono⟩ := hB (rank B) paired
  let base := e (w0 i)
  have has_cand (v) : ∃ n, candidate (e v) n := ⟨_, i, B, in_boundary v, rfl⟩
  have small (v) : minimum (e v) ≤ rank B :=
    (minimum_spec _ (has_cand v)).2 _ ⟨i, B, in_boundary v, rfl⟩
  have same_rank (v) : minimum (e v) = minimum base := by
    have h := congrArg (fun p : Fin (q + 1) × Fin (rank B + 1) => p.2.val) (mono v)
    change min (minimum (e v)) (rank B) = min (minimum base) (rank B) at h
    rwa [Nat.min_eq_left (small v), Nat.min_eq_left (small (w0 i))] at h
  obtain ⟨D, _, hD⟩ := color_spec base (has_cand (w0 i))
  have all_realize (v) : realizes (color base) D (e v) := by
    obtain ⟨C, hc, hC⟩ := color_spec (e v) (has_cand v)
    have same_boundary : C = D := rank_inj (hC.trans ((same_rank v).trans hD.symm))
    have same_color : color (e v) = color base := congrArg Prod.fst (mono v)
    rw [same_boundary, same_color] at hc
    exact hc
  have equal : color base = i := by
    by_cases h : i = color base
    · exact h.symm
    · exact False.elim (excluded i (color base) h D e he all_realize)
  obtain ⟨x, hx⟩ := in_copy (w0 i)
  refine ⟨x, ?_, ?_⟩
  · rw [hx]
    exact eligible_of_realizes i B base (in_boundary (w0 i))
  · rw [hx]
    exact equal

end ARXM30143

#print axioms ARXM30143.marked_position
#print axioms ARXM30143.capacities_antichain
#print axioms ARXM30143.persistent_of_boundary_witness
#print axioms ARXM30143.clique_capacity
#print axioms ARXM30143.prescribed_trail_legal
#print axioms ARXM30143.clique_lies_in_one_side
