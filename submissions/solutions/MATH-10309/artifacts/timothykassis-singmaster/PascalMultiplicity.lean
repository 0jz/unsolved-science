import Mathlib

namespace PascalMultiplicity

/-- All positions, with the row and column both indexed from zero. -/
def positions (a : ℕ) : Set (ℕ × ℕ) := {p | p.2 ≤ p.1 ∧ p.1.choose p.2 = a}

noncomputable def N (a : ℕ) : ℕ∞ := (positions a).encard

private theorem left_mono {j k n : ℕ} (h : j ≤ k) (hk : k ≤ n / 2) :
    n.choose j ≤ n.choose k := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem row_bound {a n k : ℕ} (ha : 1 < a) (hp : (n,k) ∈ positions a) : n ≤ a := by
  obtain ⟨hk, he⟩ : k ≤ n ∧ n.choose k = a := hp
  have hi : k ≠ 0 := by rintro rfl; simp_all
  have hj : k ≠ n := by rintro rfl; simp_all
  rw [← he]
  calc
    n = n.choose 1 := (Nat.choose_one_right n).symm
    _ ≤ n.choose k := by
      by_cases h : k ≤ n / 2
      · exact left_mono (by omega) h
      · rw [← Nat.choose_symm hk]
        exact left_mono (by omega) (by omega)

theorem positions_finite {a : ℕ} (ha : 1 < a) : (positions a).Finite := by
  apply ((Set.finite_Iic a).prod (Set.finite_Iic a)).subset
  intro ⟨n,k⟩ hp
  have hn := row_bound ha hp
  exact ⟨hn, hp.1.trans hn⟩

theorem N_lt_top {a : ℕ} (ha : 1 < a) : N a < ⊤ := by
  exact lt_top_iff_ne_top.mpr fun h => (Set.encard_eq_top_iff.mp h) (positions_finite ha)

theorem N_one : N 1 = ⊤ := by
  apply Set.encard_eq_top_iff.mpr
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => ((n,0) : ℕ × ℕ))
    (fun _ _ h => congrArg Prod.fst h)).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨Nat.zero_le _, Nat.choose_zero_right _⟩

private theorem left_3003 {n k : ℕ} (hk : k ≤ n / 2) (he : n.choose k = 3003) :
    (n = 3003 ∧ k = 1) ∨ (n = 78 ∧ k = 2) ∨
    (n = 15 ∧ k = 5) ∨ (n = 14 ∧ k = 6) := by
  have hsmall : k < 7 := by
    by_contra! h
    have hm := (Nat.choose_le_choose 7 (show 14 ≤ n by omega)).trans (left_mono h hk)
    have hv : 3003 < (14 : ℕ).choose 7 := by decide
    omega
  interval_cases k
  · simp at he
  · simp_all
  · have lo : 78 ≤ n := by
      by_contra! h
      have hm := Nat.choose_le_choose 2 (show n ≤ 77 by omega)
      have hv : (77 : ℕ).choose 2 < 3003 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    have hi : n < 79 := by
      by_contra! h
      have hm := Nat.choose_le_choose 2 h
      have hv : 3003 < (79 : ℕ).choose 2 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    omega
  · have lo : 28 ≤ n := by
      by_contra! h
      have hm := Nat.choose_le_choose 3 (show n ≤ 27 by omega)
      have hv : (27 : ℕ).choose 3 < 3003 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    have hi : n < 28 := by
      by_contra! h
      have hm := Nat.choose_le_choose 3 h
      have hv : 3003 < (28 : ℕ).choose 3 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    omega
  · have lo : 18 ≤ n := by
      by_contra! h
      have hm := Nat.choose_le_choose 4 (show n ≤ 17 by omega)
      have hv : (17 : ℕ).choose 4 < 3003 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    have hi : n < 18 := by
      by_contra! h
      have hm := Nat.choose_le_choose 4 h
      have hv : 3003 < (18 : ℕ).choose 4 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    omega
  · have lo : 15 ≤ n := by
      by_contra! h
      have hm := Nat.choose_le_choose 5 (show n ≤ 14 by omega)
      have hv : (14 : ℕ).choose 5 < 3003 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    have hi : n < 16 := by
      by_contra! h
      have hm := Nat.choose_le_choose 5 h
      have hv : 3003 < (16 : ℕ).choose 5 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    omega
  · have lo : 14 ≤ n := by
      by_contra! h
      have hm := Nat.choose_le_choose 6 (show n ≤ 13 by omega)
      have hv : (13 : ℕ).choose 6 < 3003 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    have hi : n < 15 := by
      by_contra! h
      have hm := Nat.choose_le_choose 6 h
      have hv : 3003 < (15 : ℕ).choose 6 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      omega
    omega

def eightPositions : Finset (ℕ × ℕ) :=
  {(3003,1), (3003,3002), (78,2), (78,76), (15,5), (15,10), (14,6), (14,8)}

theorem positions_3003 : positions 3003 = (eightPositions : Set (ℕ × ℕ)) := by
  ext ⟨n,k⟩
  simp only [positions, Set.mem_ofPred_eq, eightPositions, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, he⟩
    by_cases h : k ≤ n / 2
    · rcases left_3003 h he with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
    · rcases left_3003 (show n-k ≤ n/2 by omega) ((Nat.choose_symm hk).trans he) with h|h|h|h <;>
        obtain ⟨rfl,hk'⟩ := h <;> omega
  · intro h
    rcases h with h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> refine ⟨by decide, ?_⟩
    · exact Nat.choose_one_right _
    · exact Nat.choose_succ_self_right 3002
    all_goals rw [Nat.choose_eq_descFactorial_div_factorial]; decide

theorem N_3003 : N 3003 = 8 := by
  rw [N, positions_3003, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (show eightPositions.card = 8 by decide)

/-- Clear the two adjacent-coefficient ratios before cancelling. -/
private theorem adjacent_collision (m k d : ℕ) (hm : m+1 = k+d+1)
    (he : (d+1)*d = (m+1)*(k+1)) : (m+1).choose k = m.choose (k+1) := by
  have h₁ := Nat.choose_mul_succ_eq m k
  have h₂ := Nat.choose_succ_right_eq m k
  rw [show m+1-k = d+1 by omega] at h₁
  rw [show m-k = d by omega] at h₂
  apply Nat.eq_of_mul_eq_mul_right (show 0 < ((d+1)*(k+1)) by positivity)
  calc
    (m+1).choose k * ((d+1)*(k+1)) = (m.choose k)*((m+1)*(k+1)) := by rw [← mul_assoc, ← h₁]; ring
    _ = m.choose k * ((d+1)*d) := by rw [he]
    _ = (m.choose (k+1))*((d+1)*(k+1)) := by
      calc
        _ = (m.choose k * d)*(d+1) := by ring
        _ = _ := by rw [← h₂]; ring

private theorem even_fib_invariant (i : ℕ) :
    (Nat.fib (2*i+1))^2 = (Nat.fib (2*i))^2 + Nat.fib (2*i)*Nat.fib (2*i+1) + 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 2*(i+1)+1 = (2*i+1)+2 by omega, Nat.fib_add_two,
      show 2*(i+1) = 2*i+2 by omega]
    change (Nat.fib (2*i+1) + Nat.fib (2*i+2))^2 = _
    rw [Nat.fib_add_two (n := 2*i)]
    nlinarith only [ih]

theorem fibonacci_collision (i : ℕ) :
    let n := Nat.fib (2*i+2) * Nat.fib (2*i+3)
    let k := Nat.fib (2*i) * Nat.fib (2*i+3)
    n.choose k = (n-1).choose (k+1) := by
  let u := Nat.fib (2*i)
  let v := Nat.fib (2*i+1)
  let s := u + 2*v
  have hv : 0 < v := Nat.fib_pos.mpr (by omega)
  have hs : 0 < s := by dsimp [s]; omega
  have h₂ : Nat.fib (2*i+2) = u+v := Nat.fib_add_two
  have h₃ : Nat.fib (2*i+3) = s := by
    rw [show 2*i+3 = (2*i+1)+2 by omega, Nat.fib_add_two]
    change v + Nat.fib (2*i+2) = s
    rw [h₂]; dsimp [s]; omega
  dsimp only
  rw [h₂, h₃]
  let n := (u+v)*s
  let k := u*s
  let d := v*s-1
  have hd : d+1 = v*s := Nat.sub_add_cancel (Nat.mul_pos hv hs)
  have hn : n = k + (v*s) := Nat.add_mul _ _ _
  have hm : n-1+1 = n := Nat.sub_add_cancel (by omega)
  have hinv := even_fib_invariant i
  change v^2 = u^2+u*v+1 at hinv
  have he : (d+1)*d = n*(k+1) := by
    have hx : v^2*s = (u^2+u*v+1)*s := by rw [hinv]
    have hy := congrArg (· * s) hx
    have hz := congrArg (· * (v*s)) hd
    rw [hd]
    dsimp [n,k,s] at hy hz ⊢
    nlinarith only [hy, hz, hd]
  simpa only [hm] using adjacent_collision (n-1) k d (by omega) (by rwa [hm])


private theorem six_of_collision {n k : ℕ} (hk : 2 ≤ k) (hn : 2*k+3 < n)
    (he : n.choose k = (n-1).choose (k+1)) :
    n < n.choose k ∧ 6 ≤ N (n.choose k) := by
  let a := n.choose k
  have h₂ := left_mono (j := 2) hk (show k ≤ n/2 by omega)
  have hmul := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at hmul
  change n.choose 2 * 2 = n * (n-1) at hmul
  have ht : 2 < n-1 := by omega
  have ha : n < a := by
    have := Nat.mul_lt_mul_of_pos_left ht (show 0 < n by omega)
    dsimp [a]; omega
  refine ⟨ha, ?_⟩
  let t : Finset (ℕ × ℕ) := {(n,k), (n,n-k), (n-1,k+1), (n-1,n-1-(k+1)), (a,1), (a,a-1)}
  have hc : t.card = 6 := by
    simp [t, Finset.card_insert_of_notMem, Prod.ext_iff,
      show n ≠ a by omega, show n-1 ≠ a by omega, show n ≠ n-1 by omega,
      show k ≠ n-k by omega, show k+1 ≠ n-1-(k+1) by omega, show 1 ≠ a-1 by omega]
  have hsub : (t : Set (ℕ × ℕ)) ⊆ positions a := by
    intro p hp
    simp only [t, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, Nat.choose_symm (by omega)⟩
    · exact ⟨by omega, he.symm⟩
    · exact ⟨by omega, (Nat.choose_symm (by omega)).trans he.symm⟩
    · exact ⟨by omega, Nat.choose_one_right _⟩
    · exact ⟨by omega, (Nat.choose_symm (by omega)).trans (Nat.choose_one_right _)⟩
  simpa only [N, Set.encard_coe_eq_coe_finsetCard, hc, Nat.cast_ofNat] using
    Set.encard_le_encard hsub

def familyValue (i : ℕ) : ℕ :=
  (Nat.fib (2*i+2)*Nat.fib (2*i+3)).choose (Nat.fib (2*i)*Nat.fib (2*i+3))

theorem family_six {i : ℕ} (hi : 1 ≤ i) :
    i < familyValue i ∧ 6 ≤ N (familyValue i) := by
  let s := Nat.fib (2*i+3)
  have hs : 5 ≤ s := Nat.fib_mono (show 5 ≤ 2*i+3 by omega)
  have hu : 0 < Nat.fib (2*i) := Nat.fib_pos.mpr (by omega)
  have hv : Nat.fib (2*i) < Nat.fib (2*i+1) := by
    have h := Nat.fib_add_two_strictMono (show 2*i-2 < 2*i-1 by omega)
    simpa only [show 2*i-2+2 = 2*i by omega, show 2*i-1+2 = 2*i+1 by omega] using h
  have hgap := Nat.mul_le_mul_right s (show Nat.fib (2*i)+1 ≤ Nat.fib (2*i+1) by omega)
  have hk : 2 ≤ Nat.fib (2*i)*s := by nlinarith only [Nat.mul_le_mul_right s hu, hs]
  have hn : 2*(Nat.fib (2*i)*s)+3 < Nat.fib (2*i+2)*s := by
    rw [Nat.fib_add_two]
    nlinarith only [hgap, hs]
  have h := six_of_collision hk hn (fibonacci_collision i)
  have hi' : 2*i ≤ Nat.fib (2*i+2) := Nat.fib_add_two_strictMono.id_le (2*i)
  have hb := Nat.le_mul_of_pos_right (Nat.fib (2*i+2)) (show 0 < s by omega)
  exact ⟨lt_of_le_of_lt (by change i ≤ Nat.fib (2*i+2)*s; omega) h.1, h.2⟩

theorem infinitely_many_six : {a : ℕ | 1 < a ∧ 6 ≤ N a}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  have h := family_six (i := b+1) (by omega)
  exact ⟨familyValue (b+1), ⟨by omega, h.2⟩, by omega⟩

end PascalMultiplicity
