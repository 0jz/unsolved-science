import Mathlib

/-!
# Weight-6 (2,4) lifted-product CSS codes over an arbitrary finite group

PHYS-0001 asks for CSS codes with check weight `≤ 6` and rate `k/n ≥ 0.15`.
This file proves, for **every** finite group `G` and **every** pair of `2 × 4` base matrices
`A B : Fin 2 → Fin 4 → G`, that the lifted-product construction below

* is a valid CSS code: `H_X * H_Zᵀ = 0` over `GF(2)` (`commute`);
* has every X check and every Z check of weight exactly `6` (`hx_row_weight`, `hz_row_weight`);
* has `n = 20 |G|` qubits (`card_qubits`) and
  `k = n - rank H_X - rank H_Z ≥ 4 |G|`, i.e. rate `k / n ≥ 1/5 > 0.15` (`four_card_le_k`,
  `rate_ge`).

Qubits: block 1 is `(i, j, x)` with `i j : Fin 4`, block 2 is `(r, s, x)` with `r s : Fin 2`,
`x : G`.

* X check `(r, j, g)` = block-1 qubits `(i, j, A r i * g)` for all `i`,
  plus block-2 qubits `(r, s, g * (B s j)⁻¹)` for all `s`.
* Z check `(i, s, h)` = block-1 qubits `(i, j, h * B s j)` for all `j`,
  plus block-2 qubits `(r, s, (A r i)⁻¹ * h)` for all `r`.

This is the family used in the PHYS-0001 dead end
`swordtm-lp24-small-group-d6-ceiling` (`lp24_small_group_sweep.py` uses the same index
conventions).
-/

open Matrix

namespace LPFamily

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]


/-- Physical qubits. -/
abbrev Qubit (G : Type*) := (Fin 4 × Fin 4 × G) ⊕ (Fin 2 × Fin 2 × G)
/-- X-check labels `(r, j, g)`. -/
abbrev XCheck (G : Type*) := Fin 2 × Fin 4 × G
/-- Z-check labels `(i, s, h)`. -/
abbrev ZCheck (G : Type*) := Fin 4 × Fin 2 × G

/-- X parity-check matrix. -/
def HX (A B : Fin 2 → Fin 4 → G) : Matrix (XCheck G) (Qubit G) (ZMod 2) :=
  fun c q =>
    match c, q with
    | (r, j, g), Sum.inl (i, j', x) => if j' = j ∧ x = A r i * g then 1 else 0
    | (r, j, g), Sum.inr (r', s, x) => if r' = r ∧ x = g * (B s j)⁻¹ then 1 else 0

/-- Z parity-check matrix. -/
def HZ (A B : Fin 2 → Fin 4 → G) : Matrix (ZCheck G) (Qubit G) (ZMod 2) :=
  fun c q =>
    match c, q with
    | (i, s, h), Sum.inl (i', j, x) => if i' = i ∧ x = h * B s j then 1 else 0
    | (i, s, h), Sum.inr (r, s', x) => if s' = s ∧ x = (A r i)⁻¹ * h then 1 else 0

omit [Fintype G] in
@[simp] lemma HX_inl (A B : Fin 2 → Fin 4 → G) (r : Fin 2) (j : Fin 4) (g : G) (i j' : Fin 4) (x : G) :
    HX A B (r, j, g) (Sum.inl (i, j', x)) = if j' = j ∧ x = A r i * g then 1 else 0 := rfl
omit [Fintype G] in
@[simp] lemma HX_inr (A B : Fin 2 → Fin 4 → G) (r : Fin 2) (j : Fin 4) (g : G) (r' s : Fin 2) (x : G) :
    HX A B (r, j, g) (Sum.inr (r', s, x)) = if r' = r ∧ x = g * (B s j)⁻¹ then 1 else 0 := rfl
omit [Fintype G] in
@[simp] lemma HZ_inl (A B : Fin 2 → Fin 4 → G) (i : Fin 4) (s : Fin 2) (h : G) (i' j : Fin 4) (x : G) :
    HZ A B (i, s, h) (Sum.inl (i', j, x)) = if i' = i ∧ x = h * B s j then 1 else 0 := rfl
omit [Fintype G] in
@[simp] lemma HZ_inr (A B : Fin 2 → Fin 4 → G) (i : Fin 4) (s : Fin 2) (h : G) (r s' : Fin 2) (x : G) :
    HZ A B (i, s, h) (Sum.inr (r, s', x)) = if s' = s ∧ x = (A r i)⁻¹ * h then 1 else 0 := rfl

omit [Fintype G] [DecidableEq G] in
/-- The key group identity: the block-1 and block-2 overlap conditions coincide. -/
lemma overlap_iff (a b g h : G) : g * b⁻¹ = a⁻¹ * h ↔ a * g = h * b := by
  constructor
  · intro e
    calc a * g = a * (g * b⁻¹) * b := by group
      _ = a * (a⁻¹ * h) * b := by rw [e]
      _ = h * b := by group
  · intro e
    calc g * b⁻¹ = a⁻¹ * (a * g) * b⁻¹ := by group
      _ = a⁻¹ * (h * b) * b⁻¹ := by rw [e]
      _ = a⁻¹ * h := by group

/-- Overlap of X check `(r,j,g)` and Z check `(i,s,h)` on block 1. -/
lemma block1_sum (A B : Fin 2 → Fin 4 → G) (r : Fin 2) (j : Fin 4) (g : G)
    (i : Fin 4) (s : Fin 2) (h : G) :
    (∑ p : Fin 4 × Fin 4 × G,
      HX A B (r, j, g) (Sum.inl p) * HZ A B (i, s, h) (Sum.inl p))
      = if A r i * g = h * B s j then 1 else 0 := by
  rw [Finset.sum_eq_single (i, j, A r i * g)]
  · by_cases e : A r i * g = h * B s j <;> simp [HX, HZ, e]
  · rintro ⟨i', j', x⟩ _ hne
    simp only [HX, HZ]
    by_cases h1 : j' = j ∧ x = A r i' * g
    · by_cases h2 : i' = i ∧ x = h * B s j'
      · exfalso; apply hne
        obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, _⟩ := h2; rfl
      · simp [h2]
    · simp [h1]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Overlap of X check `(r,j,g)` and Z check `(i,s,h)` on block 2. -/
lemma block2_sum (A B : Fin 2 → Fin 4 → G) (r : Fin 2) (j : Fin 4) (g : G)
    (i : Fin 4) (s : Fin 2) (h : G) :
    (∑ p : Fin 2 × Fin 2 × G,
      HX A B (r, j, g) (Sum.inr p) * HZ A B (i, s, h) (Sum.inr p))
      = if A r i * g = h * B s j then 1 else 0 := by
  rw [Finset.sum_eq_single (r, s, g * (B s j)⁻¹)]
  · by_cases e : A r i * g = h * B s j
    · have e' := (overlap_iff (A r i) (B s j) g h).mpr e
      simp [HX, HZ, e, e']
    · have e' : ¬ g * (B s j)⁻¹ = (A r i)⁻¹ * h := fun x => e ((overlap_iff _ _ _ _).mp x)
      simp [HX, HZ, e, e']
  · rintro ⟨r', s', x⟩ _ hne
    simp only [HX, HZ]
    by_cases h1 : r' = r ∧ x = g * (B s' j)⁻¹
    · by_cases h2 : s' = s ∧ x = (A r' i)⁻¹ * h
      · exfalso; apply hne
        obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, _⟩ := h2; rfl
      · simp [h2]
    · simp [h1]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **CSS condition.** Every X check commutes with every Z check: `H_X * H_Zᵀ = 0` over GF(2). -/
theorem commute (A B : Fin 2 → Fin 4 → G) : HX A B * (HZ A B)ᵀ = 0 := by
  ext ⟨r, j, g⟩ ⟨i, s, h⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply]
  rw [block1_sum, block2_sum, Matrix.zero_apply]
  split_ifs <;> decide

/-- Weight of a row of a GF(2) matrix: number of nonzero entries. -/
def rowWeight {m n : Type*} [Fintype n] (H : Matrix m n (ZMod 2)) (c : m) : ℕ :=
  (Finset.univ.filter fun q => H c q ≠ 0).card

/-- Every X check has weight exactly 6. -/
theorem hx_row_weight (A B : Fin 2 → Fin 4 → G) (c : XCheck G) : rowWeight (HX A B) c = 6 := by
  obtain ⟨r, j, g⟩ := c
  have hset : (Finset.univ.filter fun q => HX A B (r, j, g) q ≠ 0)
      = (Finset.univ.image fun i : Fin 4 => (Sum.inl (i, j, A r i * g) : Qubit G)) ∪
        (Finset.univ.image fun s : Fin 2 => (Sum.inr (r, s, g * (B s j)⁻¹) : Qubit G)) := by
    ext q
    rcases q with ⟨i, j', x⟩ | ⟨r', s, x⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, HX_inl]; aesop
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, HX_inr]; aesop
  unfold rowWeight
  rw [hset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp
    · intro a b e; simp at e; exact e.1
    · intro a b e; simp at e; exact e.1
  · rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, h⟩ := h2; cases h

/-- Every Z check has weight exactly 6. -/
theorem hz_row_weight (A B : Fin 2 → Fin 4 → G) (c : ZCheck G) : rowWeight (HZ A B) c = 6 := by
  obtain ⟨i, s, h⟩ := c
  have hset : (Finset.univ.filter fun q => HZ A B (i, s, h) q ≠ 0)
      = (Finset.univ.image fun j : Fin 4 => (Sum.inl (i, j, h * B s j) : Qubit G)) ∪
        (Finset.univ.image fun r : Fin 2 => (Sum.inr (r, s, (A r i)⁻¹ * h) : Qubit G)) := by
    ext q
    rcases q with ⟨i', j, x⟩ | ⟨r, s', x⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, HZ_inl]; aesop
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, HZ_inr]; aesop
  unfold rowWeight
  rw [hset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp
    · intro a b e; simp at e; exact e.1
    · intro a b e; simp at e; exact e.1
  · rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, h⟩ := h2; cases h

omit [Group G] [DecidableEq G] in
/-- Number of physical qubits: `n = 20 |G|`. -/
theorem card_qubits : Fintype.card (Qubit G) = 20 * Fintype.card G := by
  simp [Fintype.card_sum, Fintype.card_prod]; ring

/-- Number of logical qubits of the CSS code, `k = n - rank H_X - rank H_Z`. -/
noncomputable def k (A B : Fin 2 → Fin 4 → G) : ℕ :=
  Fintype.card (Qubit G) - (HX A B).rank - (HZ A B).rank

/-- **Rate bound.** `rank H_X + rank H_Z + 4|G| ≤ n`, hence `k ≥ 4 |G|`. -/
theorem four_card_le_k (A B : Fin 2 → Fin 4 → G) : 4 * Fintype.card G ≤ k A B := by
  have hx : (HX A B).rank ≤ 8 * Fintype.card G := by
    have := Matrix.rank_le_card_height (HX A B)
    simp [Fintype.card_prod] at this; linarith
  have hz : (HZ A B).rank ≤ 8 * Fintype.card G := by
    have := Matrix.rank_le_card_height (HZ A B)
    simp [Fintype.card_prod] at this; linarith
  unfold k; rw [card_qubits]; omega

/-- **Rate.** `k / n ≥ 1/5`, which exceeds the PHYS-0001 floor of `0.15`. -/
theorem rate_ge (A B : Fin 2 → Fin 4 → G) :
    (1 : ℚ) / 5 ≤ (k A B : ℚ) / (Fintype.card (Qubit G) : ℚ) := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have h := four_card_le_k A B
  rw [card_qubits, le_div_iff₀ (by positivity)]
  push_cast
  have : (4 * Fintype.card G : ℚ) ≤ k A B := by exact_mod_cast h
  linarith

end LPFamily
