import Mathlib

/-!
# Real matrices as linear combinations of orthogonal matrices (Zhan, Question 22)

X. Zhan, *Open problems in matrix theory*, ICCM 2007, Section 17: Li and Poon proved that every square real
matrix is a linear combination of 4 orthogonal matrices and asked

> Question 22. Is the number 4 of the terms in the above expression least possible?

The answer is **no**: three terms always suffice (`three_suffice`), and three is least possible for every
order `n ≥ 3` (`two_not_enough`); `question_22` combines both.  Both facts are in the literature: Pang, Linear
Algebra Appl. 753 (2027) 198-209, doi:10.1016/j.laa.2026.08.029 (three terms), and Li, Zhang and Li, Oper.
Matrices 16 (2022), doi:10.7153/oam-2022-16-55 (two terms).  This file is an independent, self-contained
formal proof, filed as the witness of a spec audit and not as a new solution.

Proof.  By the singular value decomposition take `A = diag d`, `d₀ ≥ d₁ ≥ … ≥ 0`.  Rotations in the planes
`(0,1), (2,3), …` give `diag d = W diag v W - r Q` with `v = r + u`, where `u` closes the gaps of `d` between
these planes: `u₁ = u₂, u₃ = u₄, …`.  So `v` consists of equal pairs `(1,2), (3,4), …`, together with its
maximum and possibly its minimum, and rotations in those planes give `diag v = r₁ Q₁ + r₂ Q₂`.
-/

open Finset Matrix

namespace ThreeOrthogonal

/-! ### Matrices supported on the diagonal and on an involution -/

section Rot

variable {n : ℕ} {f : Fin n → Fin n}

/-- Diagonal `c`, and entry `s i` at position `(i, f i)`. -/
def rot (f : Fin n → Fin n) (c s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => (if i = j then c i else 0) + (if f i = j then s i else 0)

theorem rot_zero (v : Fin n → ℝ) : rot f v (fun _ => 0) = diagonal v := by
  ext i j
  simp [rot, diagonal_apply]

theorem rot_sum (c s F : Fin n → ℝ) (i : Fin n) :
    ∑ k, rot f c s i k * F k = c i * F i + s i * F (f i) := by
  simp [rot, add_mul, sum_add_distrib]

theorem rot_mul (hf : Function.Involutive f) (c s c' s' : Fin n → ℝ) :
    rot f c s * rot f c' s'
      = rot f (fun i => c i * c' i + s i * s' (f i)) (fun i => c i * s' i + s i * c' (f i)) := by
  ext i j
  rw [Matrix.mul_apply, rot_sum]
  simp only [rot, of_apply, hf i]
  split_ifs <;> ring

theorem rot_add (c s c' s' : Fin n → ℝ) :
    rot f c s + rot f c' s' = rot f (fun i => c i + c' i) (fun i => s i + s' i) := by
  ext i j
  simp only [rot, Matrix.add_apply, of_apply]
  split_ifs <;> ring

theorem rot_smul (r : ℝ) (c s : Fin n → ℝ) :
    r • rot f c s = rot f (fun i => r * c i) (fun i => r * s i) := by
  ext i j
  simp only [rot, Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs <;> ring

theorem rot_transpose (hf : Function.Involutive f) (c s : Fin n → ℝ) :
    (rot f c s)ᵀ = rot f c (fun i => s (f i)) := by
  ext i j
  simp only [rot, transpose_apply, of_apply]
  congr 1
  · by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · by_cases h : f j = i
    · rw [ite_eq_left h, ← h, hf j, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [← h', hf i])]

theorem rot_mem (hf : Function.Involutive f) {c s : Fin n → ℝ} (hc : ∀ i, c (f i) = c i)
    (hs : ∀ i, s (f i) = -s i) (h : ∀ i, c i ^ 2 + s i ^ 2 = 1) :
    rot f c s ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, rot_transpose hf, rot_mul hf]
  have h1 : (fun i => c i * c i + s i * s (f (f i))) = fun _ => (1 : ℝ) := by
    funext i; rw [hf i]; linarith [h i]
  have h2 : (fun i => c i * s (f i) + s i * c (f i)) = fun _ => (0 : ℝ) := by
    funext i; rw [hc, hs]; ring
  rw [h1, h2, rot_zero, diagonal_one]

end Rot

/-! ### The diagonal case -/

/-- Pair `i` with `i + 1` when `i ≡ b (mod 2)`. -/
def sw (n b : ℕ) (i : Fin n) : Fin n :=
  if i.1 % 2 = b then (if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else i)
  else ⟨i.1 - 1, by omega⟩

theorem sw_inv {n b : ℕ} (hb : b = 0 ∨ b = 1) : Function.Involutive (sw n b) := by
  intro i
  apply Fin.ext
  have hi := i.2
  rcases hb with rfl | rfl <;> simp only [sw] <;> split_ifs <;> simp_all <;> omega

/-- The second step: `diag v` with equal pairs, its maximum `r + t` and its minimum `r`. -/
theorem step_two {n : ℕ} {τ : Fin n → Fin n} (hτ : Function.Involutive τ) {v : Fin n → ℝ} {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (hv : ∀ i, r ≤ v i ∧ v i ≤ r + t) (hvτ : ∀ i, v (τ i) = v i)
    (sg : Fin n → ℝ) (hsg : ∀ i, sg i ^ 2 = 1) (hsgτ : ∀ i, τ i ≠ i → sg (τ i) = -sg i)
    (hfix : ∀ i, τ i = i → v i = r + t ∨ v i = r) :
    ∃ Q₁ ∈ orthogonalGroup (Fin n) ℝ, ∃ Q₂ ∈ orthogonalGroup (Fin n) ℝ,
      diagonal v = (r + t / 2) • Q₁ + (t / 2) • Q₂ := by
  rcases ht.eq_or_lt with h0 | ht
  · refine ⟨1, one_mem _, 1, one_mem _, ?_⟩
    rw [← h0, zero_div, zero_smul, add_zero, add_zero, smul_one_eq_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have := hv i
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = r + t / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = t / 2 := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hv0 : ∀ i, 0 < v i := fun i => hr.trans_le (hv i).1
  let c : Fin n → ℝ := fun i => (v i ^ 2 + a ^ 2 - b ^ 2) / (2 * v i * a)
  let s : Fin n → ℝ := fun i => sg i * √(1 - c i ^ 2)
  have hcv : ∀ i, c i * (2 * v i * a) = v i ^ 2 + a ^ 2 - b ^ 2 := fun i =>
    div_mul_cancel₀ _ (by have := hv0 i; positivity)
  have hc1 : ∀ i, c i ^ 2 ≤ 1 := by
    intro i
    have h2 : 0 < 2 * v i * a := by have := hv0 i; positivity
    have h3 : c i ≤ 1 := by
      rw [div_le_one h2]
      have e1 := mul_nonneg (sub_nonneg.2 (hv i).1) (sub_nonneg.2 (hv i).2)
      have e2 : 2 * v i * a - (v i ^ 2 + a ^ 2 - b ^ 2) = (v i - r) * (r + t - v i) := by
        rw [ha, hb]; ring
      linarith
    have h4 : -1 ≤ c i := by
      rw [le_div_iff₀ h2]
      have e1 : v i ^ 2 + a ^ 2 - b ^ 2 + 2 * v i * a = (v i + r) * (v i + r + t) := by
        rw [ha, hb]; ring
      have e2 : 0 ≤ (v i + r) * (v i + r + t) := by have := hv0 i; positivity
      linarith
    nlinarith
  have hs2 : ∀ i, s i ^ 2 = 1 - c i ^ 2 := fun i => by
    simp only [s]
    rw [mul_pow, hsg, one_mul, Real.sq_sqrt (by linarith [hc1 i])]
  have hcτ : ∀ i, c (τ i) = c i := fun i => by simp only [c, hvτ]
  have hsτ : ∀ i, s (τ i) = -s i := by
    intro i
    by_cases h : τ i = i
    · have hc : c i = 1 := by
        have h2 : 0 < 2 * v i * a := by have := hv0 i; positivity
        rw [div_eq_one_iff_eq h2.ne']
        rcases hfix i h with h' | h' <;> rw [h', ha, hb] <;> ring
      have : s i = 0 := by simp only [s]; rw [hc]; simp
      rw [h, this, neg_zero]
    · simp only [s]
      rw [hcτ, hsgτ i h, neg_mul]
  refine ⟨rot τ c s, rot_mem hτ hcτ hsτ fun i => by rw [hs2]; ring,
    rot τ (fun i => (v i - a * c i) / b) (fun i => -(a * s i) / b),
    rot_mem hτ (fun i => by rw [hvτ, hcτ]) (fun i => by rw [hsτ]; ring) (fun i => ?_), ?_⟩
  · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
    linear_combination a ^ 2 * hs2 i - hcv i
  · rw [rot_smul, rot_smul, rot_add, ← rot_zero]
    congr 1
    · funext i; field_simp; ring
    · funext i; field_simp; ring

/-- The first step: rotations that shift and regroup the diagonal. -/
theorem step_one {n : ℕ} {σ : Fin n → Fin n} (hσ : Function.Involutive σ) {d v : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) (hd : ∀ i, 0 ≤ d i) (hdr : ∀ i, d i ≤ r) (hv : ∀ i, r ≤ v i)
    (hsum : ∀ i, v i + v (σ i) ≤ 2 * r + d i + d (σ i))
    (hdiff : ∀ i, v i - v (σ i) = d i - d (σ i))
    (sg : Fin n → ℝ) (hsg : ∀ i, sg i ^ 2 = 1) (hsgσ : ∀ i, σ i ≠ i → sg (σ i) = -sg i)
    (hfix : ∀ i, σ i = i → v i = r + d i) :
    ∃ W ∈ orthogonalGroup (Fin n) ℝ, ∃ Q ∈ orthogonalGroup (Fin n) ℝ,
      diagonal d = W * diagonal v * W + (-r) • Q := by
  let x : Fin n → ℝ := fun i => (v i + v (σ i)) / 2
  let α : Fin n → ℝ := fun i => (d i + d (σ i)) / 2
  let C : Fin n → ℝ := fun i =>
    if α i = 0 then 1 else (x i ^ 2 + α i ^ 2 - r ^ 2) / (2 * x i * α i)
  have hxσ : ∀ i, x (σ i) = x i := fun i => by simp only [x]; rw [hσ i, add_comm]
  have hασ : ∀ i, α (σ i) = α i := fun i => by simp only [α]; rw [hσ i, add_comm]
  have hCσ : ∀ i, C (σ i) = C i := fun i => by simp only [C]; rw [hxσ, hασ]
  have hα0 : ∀ i, 0 ≤ α i := fun i => by
    have h1 := hd i; have h2 := hd (σ i); simp only [α]; linarith
  have hαr : ∀ i, α i ≤ r := fun i => by
    have h1 := hdr i; have h2 := hdr (σ i); simp only [α]; linarith
  have hxr : ∀ i, r ≤ x i := fun i => by
    have h1 := hv i; have h2 := hv (σ i); simp only [x]; linarith
  have hxα : ∀ i, x i ≤ r + α i := fun i => by
    have h1 := hsum i; simp only [x, α]; linarith
  have hC : ∀ i, x i ^ 2 - 2 * x i * α i * C i + α i ^ 2 = r ^ 2 := by
    intro i
    by_cases h : α i = 0
    · have : x i = r := le_antisymm (by linarith [hxα i]) (hxr i)
      rw [h, this]; ring
    · have hx : x i ≠ 0 := (hr.trans_le (hxr i)).ne'
      simp only [C, ite_eq_right h]
      field_simp
      ring
  have hC1 : ∀ i, -1 ≤ C i ∧ C i ≤ 1 := by
    intro i
    by_cases h : α i = 0
    · simp only [C, ite_eq_left h]; norm_num
    · have hα : 0 < α i := lt_of_le_of_ne (hα0 i) (Ne.symm h)
      have hx : 0 < x i := hr.trans_le (hxr i)
      have h2 : 0 < 2 * x i * α i := by positivity
      have e1 := hxr i
      have e2 := hxα i
      have e3 := hαr i
      simp only [C, ite_eq_right h]
      constructor
      · rw [le_div_iff₀ h2]; nlinarith
      · rw [div_le_one h2]
        nlinarith [mul_nonneg (by linarith : 0 ≤ r - (x i - α i)) (by linarith : 0 ≤ r + (x i - α i))]
  let c : Fin n → ℝ := fun i => √((1 + C i) / 2)
  let s : Fin n → ℝ := fun i => sg i * √((1 - C i) / 2)
  have hc2 : ∀ i, c i ^ 2 = (1 + C i) / 2 := fun i =>
    Real.sq_sqrt (by linarith [(hC1 i).1])
  have hs2 : ∀ i, s i ^ 2 = (1 - C i) / 2 := fun i => by
    simp only [s]
    rw [mul_pow, hsg, one_mul, Real.sq_sqrt (by linarith [(hC1 i).2])]
  have hcσ : ∀ i, c (σ i) = c i := fun i => by simp only [c, hCσ]
  have hsσ : ∀ i, s (σ i) = -s i := by
    intro i
    by_cases h : σ i = i
    · have hCi : C i = 1 := by
        by_cases h0 : α i = 0
        · simp only [C, ite_eq_left h0]
        · have hx : 0 < x i := hr.trans_le (hxr i)
          have hα : 0 < α i := lt_of_le_of_ne (hα0 i) (Ne.symm h0)
          simp only [C, ite_eq_right h0]
          rw [div_eq_one_iff_eq (by positivity)]
          have e1 : x i = r + α i := by
            simp only [x, α]; rw [h, hfix i h]; ring
          rw [e1]; ring
      have : s i = 0 := by simp only [s]; rw [hCi]; simp
      rw [h, this, neg_zero]
    · simp only [s]
      rw [hCσ, hsgσ i h, neg_mul]
  let g : Fin n → ℝ := fun i => c i ^ 2 * v i - s i ^ 2 * v (σ i) - d i
  let e : Fin n → ℝ := fun i => c i * s i * (v i + v (σ i))
  have hg : ∀ i, g i = x i * C i - α i := fun i => by
    have h1 := hdiff i
    simp only [g, x, α]
    rw [hc2, hs2]
    linear_combination h1 / 2
  have he : ∀ i, e i = 2 * (c i * s i) * x i := fun i => by simp only [e, x]; ring
  refine ⟨rot σ c s, rot_mem hσ hcσ hsσ fun i => by rw [hc2, hs2]; ring,
    rot σ (fun i => g i / r) (fun i => e i / r),
    rot_mem hσ (fun i => by rw [hg, hg, hxσ, hασ, hCσ])
      (fun i => by rw [he, he, hxσ, hcσ, hsσ]; ring) (fun i => ?_), ?_⟩
  · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), hg, he, mul_pow, mul_pow,
      mul_pow, hc2, hs2]
    linear_combination hC i
  · have h1 : diagonal v = rot σ v (fun _ => 0) := (rot_zero v).symm
    have h2 : diagonal d = rot σ d (fun _ => 0) := (rot_zero d).symm
    rw [h1, h2, rot_mul hσ, rot_mul hσ, rot_smul, rot_add]
    congr 1
    · funext i
      simp only [hsσ, g]
      field_simp
      ring
    · funext i
      simp only [hcσ, e]
      field_simp
      ring

/-- Sign by parity. -/
noncomputable def sgn {n : ℕ} (i : Fin n) : ℝ := if i.1 % 2 = 0 then 1 else -1

theorem sgn_sq {n : ℕ} (i : Fin n) : sgn i ^ 2 = 1 := by
  rw [sgn]; split_ifs <;> norm_num

theorem sgn_sw {n b : ℕ} (hb : b = 0 ∨ b = 1) (i : Fin n) (h : sw n b i ≠ i) :
    sgn (sw n b i) = -sgn i := by
  have hp : (sw n b i).1 % 2 ≠ i.1 % 2 := by
    have h' : (sw n b i).1 ≠ i.1 := fun h' => h (Fin.ext h')
    revert h'
    rcases hb with rfl | rfl <;> simp only [sw] <;> split_ifs <;> simp <;> omega
  rw [sgn, sgn]
  rcases Nat.mod_two_eq_zero_or_one i.1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (sw n b i).1 with h2 | h2 <;> simp_all

theorem diagonal_three {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d) (h0 : ∀ i, 0 ≤ d i) :
    ∃ r : Fin 3 → ℝ, ∃ Q : Fin 3 → Matrix (Fin n) (Fin n) ℝ,
      (∀ k, Q k ∈ orthogonalGroup (Fin n) ℝ) ∧ diagonal d = ∑ k, r k • Q k := by
  let e : ℕ → ℝ := fun k => if h : k < n then d ⟨k, h⟩ else 0
  have he0 : ∀ k, 0 ≤ e k := fun k => by
    simp only [e]; split_ifs
    · exact h0 _
    · exact le_rfl
  have hed : ∀ i : Fin n, e i.1 = d i := fun i => by simp only [e, i.2, dite_true]
  have hen : ∀ k, n ≤ k → e k = 0 := fun k hk => by
    simp only [e, not_lt.2 hk, dite_false]
  have he1 : ∀ k, e (k + 1) ≤ e k := by
    intro k
    by_cases h : k + 1 < n
    · simp only [e, h, (Nat.lt_succ_self k).trans h, dite_true]
      exact hd (Fin.mk_le_mk.2 (Nat.le_succ k))
    · rw [hen (k + 1) (not_lt.1 h)]
      exact he0 k
  have hanti : Antitone e := antitone_nat_of_succ_le he1
  let u : ℕ → ℝ := fun i => ∑ j ∈ Ico i n, if j % 2 = 0 then e j - e (j + 1) else 0
  have hun : ∀ k, n ≤ k → u k = 0 := fun k hk => by simp only [u, Ico_eq_empty_of_le hk, sum_empty]
  have hus : ∀ k, u k = (if k % 2 = 0 then e k - e (k + 1) else 0) + u (k + 1) := by
    intro k
    by_cases h : k < n
    · simp only [u]
      rw [sum_eq_sum_Ico_succ_bot h]
    · have h' := not_lt.1 h
      rw [hun k h', hun (k + 1) (h'.trans (Nat.le_succ k)), hen k h',
        hen (k + 1) (h'.trans (Nat.le_succ k))]
      simp
  have hu0 : ∀ k, 0 ≤ u k := fun k => sum_nonneg fun j _ => by
    split_ifs
    · linarith [he1 j]
    · exact le_rfl
  have hue : ∀ m k, n ≤ k + m → u k ≤ e k := by
    intro m
    induction m with
    | zero => intro k hk; rw [hun k hk]; exact he0 k
    | succ m ih =>
      intro k hk
      rw [hus]
      have h1 := ih (k + 1) (by omega)
      have h2 := he1 k
      split_ifs <;> linarith
  have hue' : ∀ k, u k ≤ e k := fun k => hue n k (by omega)
  have huanti : Antitone u := antitone_nat_of_succ_le fun k => by
    rw [hus k]
    have h2 := he1 k
    split_ifs <;> linarith
  have hodd : ∀ k, k % 2 = 1 → u k = u (k + 1) := fun k hk => by
    rw [hus k, ite_eq_right (by omega), zero_add]
  have heven : ∀ k, k % 2 = 0 → u k - u (k + 1) = e k - e (k + 1) := fun k hk => by
    rw [hus k, ite_eq_left hk]; ring
  set r : ℝ := e 0 + 1 with hr
  have hr0 : 0 < r := by linarith [he0 0]
  let v : Fin n → ℝ := fun i => r + u i.1
  have hvτ : ∀ i : Fin n, v (sw n 1 i) = v i := by
    intro i
    simp only [v, sw]
    split_ifs with h1 h2
    · simp only [hodd i.1 h1]
    · rfl
    · simp only
      rcases Nat.eq_zero_or_pos i.1 with h3 | h3
      · rw [h3]
      · have h4 := hodd (i.1 - 1) (by omega)
        rw [Nat.sub_add_cancel h3] at h4
        rw [h4]
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, h2⟩ := step_two (τ := sw n 1) (sw_inv (Or.inr rfl)) (v := v) (r := r)
    (t := u 0) hr0 (hu0 0)
    (fun i => ⟨by simp only [v]; linarith [hu0 i.1], by
      simp only [v]; linarith [huanti (Nat.zero_le i.1)]⟩)
    hvτ sgn sgn_sq (sgn_sw (Or.inr rfl)) (fun i hi => by
      have hi' := congrArg Fin.val hi
      simp only [sw] at hi'
      simp only [v]
      split_ifs at hi' with h1 h3
      · simp at hi'
      · right
        rw [hodd i.1 h1, hun _ (not_lt.1 h3), add_zero]
      · left
        have : i.1 = 0 := by simp at hi'; omega
        rw [this])
  have hfix : ∀ i : Fin n, sw n 0 i = i → v i = r + d i := by
    intro i hi
    have hi' := congrArg Fin.val hi
    simp only [sw] at hi'
    split_ifs at hi' with h1 h3
    · simp at hi'
    · have h4 := heven i.1 h1
      rw [hun _ (not_lt.1 h3), hen _ (not_lt.1 h3), hed] at h4
      simp only [v]
      linarith
    · simp at hi'; omega
  have hdiff : ∀ i : Fin n, v i - v (sw n 0 i) = d i - d (sw n 0 i) := by
    intro i
    simp only [v, ← hed, sw]
    split_ifs with h1 h3
    · simp only
      linarith [heven i.1 h1]
    · ring
    · simp only
      have h4 := heven (i.1 - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h4
      linarith
  obtain ⟨W, hW, Q, hQ, h1⟩ := step_one (σ := sw n 0) (sw_inv (Or.inl rfl)) (d := d) (v := v) (r := r)
    hr0 h0 (fun i => by rw [← hed, hr]; linarith [hanti (Nat.zero_le i.1)])
    (fun i => by simp only [v]; linarith [hu0 i.1])
    (fun i => by
      simp only [v, ← hed]
      linarith [hue' i.1, hue' (sw n 0 i).1])
    hdiff sgn sgn_sq (sgn_sw (Or.inl rfl)) hfix
  refine ⟨![r + u 0 / 2, u 0 / 2, -r], ![W * Q₁ * W, W * Q₂ * W, Q], fun k => ?_, ?_⟩
  · fin_cases k
    · exact mul_mem (mul_mem hW hQ₁) hW
    · exact mul_mem (mul_mem hW hQ₂) hW
    · exact hQ
  · rw [h1, h2, Fin.sum_univ_three]
    simp [Matrix.mul_add, Matrix.add_mul]

/-! ### Singular value decomposition -/

theorem exists_svd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ U ∈ orthogonalGroup (Fin n) ℝ, ∃ V ∈ orthogonalGroup (Fin n) ℝ, ∃ d : Fin n → ℝ,
      Antitone d ∧ (∀ i, 0 ≤ d i) ∧ A = U * diagonal d * Vᵀ := by
  -- orthonormal eigenvectors of `Aᵀ A`, sorted
  have hH : (Aᵀ * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  let V₀ : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  have hV₀ : V₀ᵀ * V₀ = 1 := (mem_orthogonalGroup_iff' _ _).1 hH.eigenvectorUnitary.2
  let π : Equiv.Perm (Fin n) := Tuple.sort fun i => -hH.eigenvalues i
  let l : Fin n → ℝ := fun i => hH.eigenvalues (π i)
  have hl : Antitone l := fun i j hij => by
    have := Tuple.monotone_sort (fun i => -hH.eigenvalues i) hij
    simp only [Function.comp_apply] at this
    simp only [l, π]
    linarith
  let V : Matrix (Fin n) (Fin n) ℝ := V₀.submatrix id π
  have hV : Vᵀ * V = 1 := by
    have : Vᵀ * V = (V₀ᵀ * V₀).submatrix π π := by
      ext i j; simp [V, Matrix.mul_apply, submatrix_apply]
    rw [this, hV₀, submatrix_one_equiv]
  have hcol : ∀ j, (Aᵀ * A) *ᵥ (fun i => V i j) = l j • fun i => V i j := fun j =>
    hH.mulVec_eigenvectorBasis (π j)
  have hB : (A * V)ᵀ * (A * V) = diagonal l := by
    have h1 : (Aᵀ * A) * V = V * diagonal l := by
      ext i j
      have := congrFun (hcol j) i
      rw [mul_diagonal, Matrix.mul_apply]
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [this, mul_comm]
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, h1, ← Matrix.mul_assoc, hV,
      Matrix.one_mul]
  -- the columns of `A V` are orthogonal
  let w : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 fun i => (A * V) i j
  have hw : ∀ i j, inner ℝ (w i) (w j) = if i = j then l i else 0 := by
    intro i j
    have := congrFun (congrFun hB i) j
    rw [Matrix.mul_apply, diagonal_apply] at this
    rw [← this]
    simp only [w, PiLp.inner_apply, transpose_apply, RCLike.inner_apply, conj_trivial]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hl0 : ∀ i, 0 ≤ l i := fun i => by
    have h1 := hw i i
    rw [ite_eq_left rfl] at h1
    exact h1 ▸ real_inner_self_nonneg
  let s : Set (Fin n) := {j | l j ≠ 0}
  have ho : Orthonormal ℝ (s.domRestrict fun j => (√(l j))⁻¹ • w j) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, inner_smul_left, inner_smul_right, hw, conj_trivial,
      Subtype.mk.injEq]
    by_cases h : i = j
    · subst h
      have h1 : √(l i) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hl0 i) (Ne.symm hi))).ne'
      have h2 := Real.mul_self_sqrt (hl0 i)
      simp only [ite_true]
      field_simp
      rw [sq, h2]
    · simp [h]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hwb : ∀ j, w j = √(l j) • b j := by
    intro j
    by_cases hj : l j = 0
    · have : w j = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), hw]; simp [hj]
      rw [this, hj, Real.sqrt_zero, zero_smul]
    · rw [hb j hj, smul_smul, mul_inv_cancel₀, one_smul]
      exact (Real.sqrt_pos.2 (lt_of_le_of_ne (hl0 j) (Ne.symm hj))).ne'
  let U : Matrix (Fin n) (Fin n) ℝ := of fun i j => b j i
  have hU : Uᵀ * U = 1 := by
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    simp only [U, transpose_apply, of_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hAV : A * V = U * diagonal fun j => √(l j) := by
    ext i j
    have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) (hwb j)
    simp only [w, PiLp.smul_apply, smul_eq_mul] at this
    rw [mul_diagonal]
    simp only [U, of_apply]
    rw [this, mul_comm]
  refine ⟨U, (mem_orthogonalGroup_iff' _ _).2 hU, V, (mem_orthogonalGroup_iff' _ _).2 hV,
    fun j => √(l j), fun i j hij => Real.sqrt_le_sqrt (hl hij), fun i => Real.sqrt_nonneg _, ?_⟩
  rw [← hAV, Matrix.mul_assoc, mul_eq_one_comm.1 hV, Matrix.mul_one]

/-! ### The answer to Question 22 -/

/-- **Three terms suffice**: every real square matrix is a linear combination of 3 orthogonal matrices. -/
theorem three_suffice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ r : Fin 3 → ℝ, ∃ Q : Fin 3 → Matrix (Fin n) (Fin n) ℝ,
      (∀ k, Q k ∈ orthogonalGroup (Fin n) ℝ) ∧ A = ∑ k, r k • Q k := by
  obtain ⟨U, hU, V, hV, d, hd, h0, rfl⟩ := exists_svd A
  obtain ⟨r, Q, hQ, h⟩ := diagonal_three hd h0
  have hV' : Vᵀ ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff']
    exact (mem_orthogonalGroup_iff _ _).1 hV
  refine ⟨r, fun k => U * Q k * Vᵀ, fun k => mul_mem (mul_mem hU (hQ k)) hV', ?_⟩
  rw [h, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Two terms do not suffice**: for every `n ≥ 3` the matrix `diag(0, 1, …, n-1)` is not a linear
combination of two orthogonal matrices. -/
theorem two_not_enough {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ a b : ℝ, ∃ P ∈ orthogonalGroup (Fin n) ℝ, ∃ Q ∈ orthogonalGroup (Fin n) ℝ,
      diagonal (fun i : Fin n => (i.1 : ℝ)) = a • P + b • Q := by
  rintro ⟨a, b, P, hP, Q, hQ, h⟩
  have hP1 : Pᵀ * P = 1 := (mem_orthogonalGroup_iff' _ _).1 hP
  have hQ1 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).1 hQ
  have hO1 : Pᵀ * Q * (Pᵀ * Q)ᵀ = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
      mul_eq_one_comm.1 hQ1, Matrix.one_mul, hP1]
  obtain ⟨O, hO⟩ : ∃ O, O = Pᵀ * Q := ⟨_, rfl⟩
  rw [← hO] at hO1
  have hOt : Qᵀ * P = Oᵀ := by rw [hO, transpose_mul, transpose_transpose]
  have hsq : diagonal (fun i : Fin n => (i.1 : ℝ) ^ 2)
      = (a ^ 2 + b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + (a * b) • (O + Oᵀ) := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => Mᵀ * M) h
    simp only [diagonal_transpose, diagonal_mul_diagonal, transpose_add, transpose_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hP1, hQ1, hOt, ← hO] at h1
    have h2 : (fun i : Fin n => (i.1 : ℝ) ^ 2) = fun i : Fin n => (i.1 : ℝ) * (i.1 : ℝ) := by
      funext i; ring
    rw [h2, h1]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hent : ∀ i j : Fin n, (if i = j then (i.1 : ℝ) ^ 2 else 0)
      = (a ^ 2 + b ^ 2) * (if i = j then 1 else 0) + a * b * (O i j + O j i) := by
    intro i j
    have := congrFun (congrFun hsq i) j
    simpa only [diagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, transpose_apply] using this
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have d0 := hent i0 i0
  have d1 := hent i1 i1
  have d2 := hent i2 i2
  simp only [ite_true, i0, i1, i2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at d0 d1 d2
  have hab : a * b ≠ 0 := by
    intro h0
    rw [h0] at d0 d1
    linarith
  -- `O` commutes with the diagonal matrix of distinct squares, so it is diagonal
  have hcomm : O * diagonal (fun i : Fin n => (i.1 : ℝ) ^ 2)
      = diagonal (fun i : Fin n => (i.1 : ℝ) ^ 2) * O := by
    rw [hsq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hO1, mul_eq_one_comm.1 hO1]
  have hoff : ∀ i j : Fin n, i ≠ j → O i j = 0 := by
    intro i j hij
    have := congrFun (congrFun hcomm i) j
    rw [mul_diagonal, diagonal_mul] at this
    have hne : ((j.1 : ℝ) ^ 2 - (i.1 : ℝ) ^ 2) ≠ 0 := by
      intro h0
      have h1 : (j.1 : ℝ) ^ 2 = (i.1 : ℝ) ^ 2 := sub_eq_zero.1 h0
      have h2 : j.1 = i.1 := by
        have h3 : j.1 ^ 2 = i.1 ^ 2 := by exact_mod_cast h1
        exact Nat.pow_left_injective two_ne_zero h3
      exact hij (Fin.ext h2.symm)
    have h4 : O i j * ((j.1 : ℝ) ^ 2 - (i.1 : ℝ) ^ 2) = 0 := by linear_combination this
    exact (mul_eq_zero.1 h4).resolve_right hne
  have hone : ∀ i : Fin n, O i i = 1 ∨ O i i = -1 := by
    intro i
    have := congrFun (congrFun hO1 i) i
    rw [Matrix.mul_apply, sum_eq_single i (fun k _ hk => by rw [hoff i k hk.symm, zero_mul])
      (fun h => absurd (mem_univ i) h), transpose_apply, Matrix.one_apply_eq] at this
    exact mul_self_eq_one_iff.1 this
  rcases hone i0 with e0 | e0 <;> rcases hone i1 with e1 | e1 <;> rcases hone i2 with e2 | e2 <;>
    simp only [i0, i1, i2] at e0 e1 e2 <;> rw [e0] at d0 <;> rw [e1] at d1 <;> rw [e2] at d2 <;>
    linarith

/-- **Question 22**: the number 4 is not least possible; the least number of terms is 3 for every
`n ≥ 3`. -/
theorem question_22 {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {m : ℕ | ∀ A : Matrix (Fin n) (Fin n) ℝ, ∃ r : Fin m → ℝ,
      ∃ Q : Fin m → Matrix (Fin n) (Fin n) ℝ,
        (∀ k, Q k ∈ orthogonalGroup (Fin n) ℝ) ∧ A = ∑ k, r k • Q k} 3 := by
  refine ⟨fun A => three_suffice A, fun m hm => ?_⟩
  by_contra hlt
  obtain ⟨r, Q, hQ, h⟩ := hm (diagonal fun i : Fin n => (i.1 : ℝ))
  -- pad with zero coefficients to two terms
  let r' : ℕ → ℝ := fun k => if hk : k < m then r ⟨k, hk⟩ else 0
  let Q' : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => if hk : k < m then Q ⟨k, hk⟩ else 1
  have hQ' : ∀ k, Q' k ∈ orthogonalGroup (Fin n) ℝ := fun k => by
    simp only [Q']; split_ifs
    · exact hQ _
    · exact one_mem _
  refine two_not_enough hn ⟨r' 0, r' 1, Q' 0, hQ' 0, Q' 1, hQ' 1, ?_⟩
  rw [h]
  have h1 : ∑ k, r k • Q k = ∑ k ∈ range m, r' k • Q' k := by
    rw [Finset.sum_range]
    exact sum_congr rfl fun k _ => by simp only [r', Q', k.2, dite_true]
  have h2 : ∑ k ∈ range m, r' k • Q' k = ∑ k ∈ range 2, r' k • Q' k := by
    refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    simp only [mem_range] at hk
    simp only [r', hk, dite_false, zero_smul]
  rw [h1, h2, sum_range_succ, sum_range_one]

end ThreeOrthogonal
