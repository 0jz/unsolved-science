import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# FORM-20148: J. Geelen, "Some open problems on excluding a uniform matroid" (2008), Lemma 7.2

"Lemma 7.2. For any positive integer `k` there is an integer `n` such that if `M` is an elementary
projection of `U_{n,2n}`, then `M` has a `U_{k,2k}`-minor.  I do not have a nice proof of Lemma
7.2 [...].  It would be nice to know how large `n` needs to be as a function of `k`."

Let `n(k)` (`threshold k`) be the least such `n`.  Main results:

* `forces`, `hasUniformMinor_of_isElemProj`: every `n ≥ C(2k-1, k) + k - 1` works (greedy proof);
* `not_forces`: no `n` with `16 n³ (k⁴ + 1) ≤ C(2k, k)` works (probabilistic construction);
* `threshold_bounds`: `2^{k/2} < n(k) ≤ C(2k-1, k) + k - 1 < 4^k` for `k ≥ 72`;
* `threshold_one`, `threshold_two`: `n(1) = 2` and `n(2) = 4`.
-/

open Finset

namespace ElemProj

section greedy

variable {α : Type*} [DecidableEq α]

lemma aux_arith {n k j c : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (hc : c + k - 1 ≤ n)
    (hj : k - 1 + (j + 1) ≤ 2 * k) : c < 2 * n - (n - 1 - k + (k - 1 + j)) := by omega

/-- The greedy step.  `Ind` is a hereditary family of finite subsets of `E` such that every member
of size at most `n - 2` has at most one bad extension.  If `n` is large, there are disjoint `X` and
`S` with `|X| = n - 1 - k`, `|S| = 2k` such that `X ∪ T` is a member for all `T ⊆ S` of size at
most `k`. -/
lemma greedy {n k : ℕ} (E : Finset α) (Ind : Finset α → Prop)
    (hmono : ∀ I J, I ⊆ J → Ind J → Ind I) (hempty : Ind ∅)
    (hP : ∀ W ⊆ E, Ind W → W.card + 2 ≤ n → ∀ x ∈ E, ∀ y ∈ E, x ∉ W → y ∉ W → x ≠ y →
      Ind (insert x W) ∨ Ind (insert y W))
    (hE : E.card = 2 * n) (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (hn : (2 * k - 1).choose k + k - 1 ≤ n) :
    ∃ X ⊆ E, ∃ S ⊆ E, Disjoint X S ∧ X.card + k + 1 = n ∧ S.card = 2 * k ∧
      ∀ T ⊆ S, T.card ≤ k → Ind (X ∪ T) := by
  classical
  -- members of every size up to `n - 1`
  have step1 : ∀ j, j + 1 ≤ n → ∃ W ⊆ E, Ind W ∧ W.card = j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, empty_subset _, hempty, card_empty⟩
    | succ j ih =>
      intro hj
      obtain ⟨W, hWE, hW, hc⟩ := ih (by omega)
      have hcard : 1 < (E \ W).card := by
        rw [card_sdiff_of_subset hWE]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hcard
      rw [mem_sdiff] at hx hy
      rcases hP W hWE hW (by omega) x hx.1 y hy.1 hx.2 hy.2 hxy with h | h
      · exact ⟨insert x W, insert_subset hx.1 hWE, h, by rw [card_insert_of_notMem hx.2, hc]⟩
      · exact ⟨insert y W, insert_subset hy.1 hWE, h, by rw [card_insert_of_notMem hy.2, hc]⟩
  obtain ⟨W, hWE, hW, hWc⟩ := step1 (n - 2) (by omega)
  obtain ⟨X, hXW, hXc⟩ := exists_subset_card_eq (s := W) (n := n - 1 - k) (by omega)
  have hXE : X ⊆ E := hXW.trans hWE
  have step2 : ∀ j, k - 1 + j ≤ 2 * k → ∃ S ⊆ E, Disjoint X S ∧ S.card = k - 1 + j ∧
      ∀ T ⊆ S, T.card ≤ k → Ind (X ∪ T) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨W \ X, sdiff_subset.trans hWE, disjoint_sdiff, ?_, ?_⟩
      · rw [card_sdiff_of_subset hXW]; omega
      · intro T hT _
        exact hmono _ W (union_subset hXW (hT.trans sdiff_subset)) hW
    | succ j ih =>
      intro hj
      obtain ⟨S, hSE, hXS, hSc, hS⟩ := ih (by omega)
      let B : Finset α → Finset α := fun T =>
        (E \ (X ∪ S)).filter fun x => ¬ Ind (insert x (X ∪ T))
      have hB : ∀ T ∈ S.powersetCard (k - 1), (B T).card ≤ 1 := by
        intro T hT
        rw [mem_powersetCard] at hT
        rw [card_le_one]
        intro x hx y hy
        by_contra hxy
        simp only [B, mem_filter, mem_sdiff] at hx hy
        have hsub : X ∪ T ⊆ X ∪ S := union_subset_union_right hT.1
        have hcard : (X ∪ T).card + 2 ≤ n := by
          have := card_union_le X T
          omega
        rcases hP (X ∪ T) (union_subset hXE (hT.1.trans hSE)) (hS T hT.1 (by omega)) hcard
          x hx.1.1 y hy.1.1 (fun h => hx.1.2 (hsub h)) (fun h => hy.1.2 (hsub h)) hxy with h | h
        · exact hx.2 h
        · exact hy.2 h
      have hBad : ((S.powersetCard (k - 1)).biUnion B).card ≤ (2 * k - 1).choose k := by
        have h1 := card_biUnion_le_card_mul (S.powersetCard (k - 1)) B 1 hB
        rw [mul_one, card_powersetCard] at h1
        have h2 : S.card.choose (k - 1) ≤ (2 * k - 1).choose (k - 1) :=
          Nat.choose_le_choose _ (by omega)
        have h3 : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
          rw [← Nat.choose_symm_of_eq_add (n := 2 * k - 1) (a := k - 1) (b := k) (by omega)]
        omega
      have hAv : (E \ (X ∪ S)).card = 2 * n - (n - 1 - k + (k - 1 + j)) := by
        rw [card_sdiff_of_subset (union_subset hXE hSE), card_union_of_disjoint hXS, hE, hXc, hSc]
      have hlt : ((S.powersetCard (k - 1)).biUnion B).card < (E \ (X ∪ S)).card := by
        rw [hAv]
        exact hBad.trans_lt (aux_arith hk hkn hn hj)
      obtain ⟨x, hx, hxB⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hx' := mem_sdiff.mp hx
      have hxX : x ∉ X := fun h => hx'.2 (mem_union_left _ h)
      have hxS : x ∉ S := fun h => hx'.2 (mem_union_right _ h)
      refine ⟨insert x S, insert_subset hx'.1 hSE, ?_, ?_, ?_⟩
      · rw [disjoint_insert_right]; exact ⟨hxX, hXS⟩
      · rw [card_insert_of_notMem hxS, hSc]; omega
      · intro T hT hTc
        by_cases hxT : x ∈ T
        · have hsub : T.erase x ⊆ S := by
            intro y hy
            rw [mem_erase] at hy
            exact (mem_insert.mp (hT hy.2)).resolve_left hy.1
          have hcc : (T.erase x).card ≤ k - 1 := by
            rw [card_erase_of_mem hxT]; omega
          have hle : k - 1 ≤ S.card := by rw [hSc]; exact Nat.le_add_right _ _
          have hex : ∃ T₁, T.erase x ⊆ T₁ ∧ T₁ ⊆ S ∧ T₁.card = k - 1 :=
            exists_subsuperset_card_eq hsub hcc hle
          clear hlt hAv hBad hB
          obtain ⟨T₁, h1, h2, h3⟩ := hex
          have hgood : Ind (insert x (X ∪ T₁)) := by
            by_contra hcon
            apply hxB
            rw [mem_biUnion]
            exact ⟨T₁, mem_powersetCard.mpr ⟨h2, h3⟩, mem_filter.mpr ⟨hx, hcon⟩⟩
          refine hmono _ _ ?_ hgood
          intro y hy
          rcases mem_union.mp hy with hy | hy
          · exact mem_insert_of_mem (mem_union_left _ hy)
          · rcases eq_or_ne y x with rfl | hne
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_right _ (h1 (mem_erase.mpr ⟨hne, hy⟩)))
        · refine hS T ?_ hTc
          intro y hy
          rcases mem_insert.mp (hT hy) with rfl | h
          · exact absurd hy hxT
          · exact h
  obtain ⟨S, hSE, hXS, hSc, hS⟩ := step2 (k + 1) (by omega)
  exact ⟨X, hXE, S, hSE, hXS, by omega, by omega, hS⟩

end greedy

section counting

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]

open Classical in
/-- Events depending on disjoint sets of coordinates are independent. -/
lemma indep_count (S : Finset V) (A P : (V → K) → Prop)
    (hA : ∀ f g : V → K, (∀ v ∈ S, f v = g v) → A f → A g)
    (hP : ∀ f g : V → K, (∀ v, v ∉ S → f v = g v) → P f → P g) :
    (univ.filter A).card * (univ.filter P).card =
      (univ.filter fun f => A f ∧ P f).card * Fintype.card (V → K) := by
  let mix : (V → K) → (V → K) → (V → K) := fun f g v => if v ∈ S then f v else g v
  rw [← card_univ, ← card_product, ← card_product]
  apply card_nbij' (fun p => (mix p.1 p.2, mix p.2 p.1)) (fun p => (mix p.1 p.2, mix p.2 p.1))
  · rintro ⟨f, g⟩ h
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq] at h
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, and_true]
    exact ⟨hA f _ (fun v hv => by simp [mix, hv]) h.1, hP g _ (fun v hv => by simp [mix, hv]) h.2⟩
  · rintro ⟨f, g⟩ h
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, and_true] at h
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨hA f _ (fun v hv => by simp [mix, hv]) h.1, hP f _ (fun v hv => by simp [mix, hv]) h.2⟩
  · rintro ⟨f, g⟩ _
    ext v <;> simp only [mix] <;> split_ifs <;> rfl
  · rintro ⟨f, g⟩ _
    ext v <;> simp only [mix] <;> split_ifs <;> rfl

open Classical in
lemma card_eq_at (v : V) (c : K) :
    (univ.filter fun f : V → K => f v = c).card * Fintype.card K = Fintype.card (V → K) := by
  have h : ∀ d : K, (univ.filter fun f : V → K => f v = d).card =
      (univ.filter fun f : V → K => f v = c).card := by
    intro d
    apply card_nbij' (fun f => Function.update f v c) (fun f => Function.update f v d)
    · intro f _; simp
    · intro f _; simp
    · intro f hf
      have : f v = d := by simpa using hf
      simp [← this]
    · intro f hf
      have : f v = c := by simpa using hf
      simp [← this]
  have h2 := card_eq_sum_card_fiberwise (s := (univ : Finset (V → K))) (t := (univ : Finset K))
    (f := fun f => f v) (fun _ _ => by simp)
  rw [sum_congr rfl (fun d _ => h d), sum_const, smul_eq_mul, card_univ, card_univ] at h2
  rw [h2, mul_comm]

variable [Zero K] (nb : V → Finset V)

/-- `v` is selected by the colouring `f`: it has colour `0` and no neighbour has colour `0`. -/
def Sel (f : V → K) (v : V) : Prop := f v = 0 ∧ ∀ w ∈ nb v, f w ≠ 0

open Classical in
lemma card_sel {n : ℕ} (hn : 1 ≤ n) (hK : Fintype.card K = 2 * n ^ 2) (v : V) (hv : v ∉ nb v)
    (hnb : (nb v).card ≤ n ^ 2) :
    Fintype.card (V → K) ≤ (univ.filter fun f : V → K => Sel nb f v).card * (4 * n ^ 2) := by
  set Ω := Fintype.card (V → K)
  set N := Fintype.card K
  set A := univ.filter fun f : V → K => f v = 0
  have hA : A.card * N = Ω := card_eq_at v 0
  let P : V → Finset (V → K) := fun w => univ.filter fun f : V → K => f v = 0 ∧ f w = 0
  have hPc : ∀ w ∈ nb v, (P w).card * N ^ 2 = Ω := by
    intro w hw
    have hwv : w ≠ v := fun h => hv (h ▸ hw)
    have h1 := indep_count (V := V) (K := K) {v} (fun f => f v = 0) (fun f => f w = 0)
      (fun f g h hf => by rw [← h v (by simp)]; exact hf)
      (fun f g h hf => by rw [← h w (by simpa using hwv)]; exact hf)
    have h2 := card_eq_at (V := V) (K := K) w 0
    have hΩ : 0 < Ω := Fintype.card_pos
    have : (P w).card * N ^ 2 * Ω = Ω * Ω := by
      calc (P w).card * N ^ 2 * Ω = ((P w).card * Ω) * N * N := by ring
        _ = (A.card * (univ.filter fun f : V → K => f w = 0).card) * N * N := by
            have h1' : (P w).card * Ω = A.card *
                (univ.filter fun f : V → K => f w = 0).card := by
              symm; convert h1
            rw [h1']
        _ = (A.card * N) * ((univ.filter fun f : V → K => f w = 0).card * N) := by ring
        _ = Ω * Ω := by rw [hA, h2]
    exact Nat.eq_of_mul_eq_mul_right hΩ this
  have hcov : A ⊆ (univ.filter fun f : V → K => Sel nb f v) ∪ (nb v).biUnion P := by
    intro f hf
    have hf0 : f v = 0 := by simpa [A] using hf
    by_cases hs : Sel nb f v
    · exact mem_union_left _ (by simpa using hs)
    · apply mem_union_right
      have : ∃ w ∈ nb v, f w = 0 := by
        by_contra hcon
        push Not at hcon
        exact hs ⟨hf0, hcon⟩
      obtain ⟨w, hw, hw0⟩ := this
      rw [mem_biUnion]
      exact ⟨w, hw, by simp [P, hf0, hw0]⟩
  have h1 : A.card ≤ (univ.filter fun f : V → K => Sel nb f v).card + ∑ w ∈ nb v, (P w).card :=
    (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  set s := (univ.filter fun f : V → K => Sel nb f v).card
  have h2 : A.card * N ^ 2 ≤ s * N ^ 2 + (nb v).card * Ω := by
    calc A.card * N ^ 2 ≤ (s + ∑ w ∈ nb v, (P w).card) * N ^ 2 := Nat.mul_le_mul_right _ h1
      _ = s * N ^ 2 + ∑ w ∈ nb v, (P w).card * N ^ 2 := by rw [add_mul, sum_mul]
      _ = s * N ^ 2 + ∑ w ∈ nb v, Ω := by rw [sum_congr rfl hPc]
      _ = _ := by rw [sum_const, smul_eq_mul]
  have h3 : A.card * N ^ 2 = Ω * N := by rw [← hA]; ring
  rw [h3] at h2
  have h4 : Ω * N ≤ s * N ^ 2 + n ^ 2 * Ω := h2.trans (by gcongr)
  rw [hK] at h4
  have hn2 : 0 < n ^ 2 := by positivity
  have h5 : n ^ 2 * Ω ≤ n ^ 2 * (s * (4 * n ^ 2)) := by
    have : s * (2 * n ^ 2) ^ 2 = n ^ 2 * (s * (4 * n ^ 2)) := by ring
    rw [this] at h4
    have : Ω * (2 * n ^ 2) = n ^ 2 * Ω + n ^ 2 * Ω := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h5 hn2

open Classical in
/-- Vertices with disjoint closed neighbourhoods are selected independently. -/
lemma card_miss {n : ℕ} (hn : 1 ≤ n) (hK : Fintype.card K = 2 * n ^ 2) (U : Finset V)
    (hU : ∀ v ∈ U, v ∉ nb v ∧ (nb v).card ≤ n ^ 2)
    (hdisj : ∀ v ∈ U, ∀ w ∈ U, v ≠ w → Disjoint (insert v (nb v)) (insert w (nb w))) :
    (univ.filter fun f : V → K => ∀ v ∈ U, ¬ Sel nb f v).card * (4 * n ^ 2) ^ U.card ≤
      (4 * n ^ 2 - 1) ^ U.card * Fintype.card (V → K) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert u U huU ih =>
    have ih := ih (fun v hv => hU v (mem_insert_of_mem hv))
      (fun v hv w hw => hdisj v (mem_insert_of_mem hv) w (mem_insert_of_mem hw))
    set Ω := Fintype.card (V → K)
    set Q := 4 * n ^ 2
    have hΩ : 0 < Ω := Fintype.card_pos
    have hsel := card_sel (K := K) nb hn hK u (hU u (mem_insert_self _ _)).1
      (hU u (mem_insert_self _ _)).2
    have hloc : ∀ (v : V) (f g : V → K), (∀ w ∈ insert v (nb v), f w = g w) →
        Sel nb f v → Sel nb g v := by
      intro v f g h hf
      refine ⟨by rw [← h v (mem_insert_self _ _)]; exact hf.1, fun w hw => ?_⟩
      rw [← h w (mem_insert_of_mem hw)]
      exact hf.2 w hw
    have hind := indep_count (V := V) (K := K) (insert u (nb u)) (fun f => ¬ Sel nb f u)
      (fun f => ∀ v ∈ U, ¬ Sel nb f v)
      (fun f g h hf hg => hf (hloc u g f (fun w hw => (h w hw).symm) hg))
      (fun f g h hf v hv hg => hf v hv (hloc v g f (fun w hw => (h w (fun hw' =>
        disjoint_left.mp (hdisj u (mem_insert_self _ _) v (mem_insert_of_mem hv)
          (fun he => huU (he ▸ hv))) hw' hw)).symm) hg))
    have hcompl : (univ.filter fun f : V → K => Sel nb f u).card +
        (univ.filter fun f : V → K => ¬ Sel nb f u).card = Ω := by
      rw [card_filter_add_card_filter_not, card_univ]
    have heq : (univ.filter fun f : V → K => ∀ v ∈ insert u U, ¬ Sel nb f v) =
        univ.filter fun f : V → K => ¬ Sel nb f u ∧ ∀ v ∈ U, ¬ Sel nb f v := by
      ext f
      simp only [mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
    rw [heq, card_insert_of_notMem huU]
    set m := (univ.filter fun f : V → K => ∀ v ∈ U, ¬ Sel nb f v).card
    set a := (univ.filter fun f : V → K => ¬ Sel nb f u).card
    set s := (univ.filter fun f : V → K => Sel nb f u).card
    set x := (univ.filter fun f : V → K => ¬ Sel nb f u ∧ ∀ v ∈ U, ¬ Sel nb f v).card
    have hQ : 1 ≤ Q := by
      have : 0 < n ^ 2 := by positivity
      omega
    have ha : a * Q ≤ (Q - 1) * Ω := by
      obtain ⟨q, hq⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
      have hsel' : Ω ≤ s * Q := hsel
      rw [hq] at hsel' ⊢
      rw [Nat.add_sub_cancel]
      nlinarith
    have : (x * Q ^ (U.card + 1)) * Ω ≤ ((Q - 1) ^ (U.card + 1) * Ω) * Ω := by
      calc (x * Q ^ (U.card + 1)) * Ω = (x * Ω) * Q ^ (U.card + 1) := by ring
        _ = (a * m) * Q ^ (U.card + 1) := by
            have h1' : x * Ω = a * m := by
              symm; convert hind
            rw [h1']
        _ = (a * Q) * (m * Q ^ U.card) := by ring
        _ ≤ ((Q - 1) * Ω) * ((Q - 1) ^ U.card * Ω) := Nat.mul_le_mul ha ih
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hΩ

end counting

/-- `(1 - 1/Q)^Q < 1/2`. -/
lemma two_mul_pow_lt {Q : ℕ} (hQ : 2 ≤ Q) : 2 * (Q - 1) ^ Q < Q ^ Q := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  have hq : 1 ≤ q := by omega
  rw [Nat.add_sub_cancel]
  have hb : ∀ m : ℕ, q ^ m * q + m * q ^ m ≤ (q + 1) ^ m * q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : (q ^ m * q + m * q ^ m) * (q + 1) ≤ (q + 1) ^ m * q * (q + 1) :=
        Nat.mul_le_mul_right _ ih
      calc q ^ (m + 1) * q + (m + 1) * q ^ (m + 1)
          ≤ (q ^ m * q + m * q ^ m) * (q + 1) := by
            rw [pow_succ]; nlinarith [Nat.zero_le (m * q ^ m)]
        _ ≤ _ := this
        _ = _ := by rw [pow_succ]; ring
  have h := hb (q + 1)
  have hpos : 0 < q ^ (q + 1) := by positivity
  have h1 : q ^ (q + 1) * q + (q + 1) * q ^ (q + 1) = (2 * q ^ (q + 1)) * q + q ^ (q + 1) := by ring
  rw [h1] at h
  have h2 : (2 * q ^ (q + 1)) * q < (q + 1) ^ (q + 1) * q := by omega
  exact Nat.lt_of_mul_lt_mul_right h2

section far

variable {α : Type*} [DecidableEq α]

/-- A large family of `k`-subsets of a `2k`-set with pairwise unions of size at least `k + 3`. -/
lemma exists_far {k : ℕ} (S : Finset α) (hS : S.card = 2 * k) :
    ∃ F ⊆ S.powersetCard k, (∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → k + 3 ≤ (T ∪ T').card) ∧
      (2 * k).choose k ≤ F.card * (k ^ 4 + 1) := by
  classical
  let good := ((S.powersetCard k).powerset).filter fun F =>
    ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → k + 3 ≤ (T ∪ T').card
  have hgood : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨F, hF, hmax⟩ := exists_max_image good card hgood
  rw [mem_filter, mem_powerset] at hF
  refine ⟨F, hF.1, hF.2, ?_⟩
  let ball : Finset α → Finset (Finset α) := fun T =>
    (S.powersetCard k).filter fun T' => (T ∪ T').card ≤ k + 2
  have hball : ∀ T ∈ F, (ball T).card ≤ k ^ 4 + 1 := by
    intro T hT
    have hT' := mem_powersetCard.mp (hF.1 hT)
    have hsub : ball T ⊆ insert T (((T ×ˢ T) ×ˢ ((S \ T) ×ˢ (S \ T))).image fun q =>
        (T \ {q.1.1, q.1.2}) ∪ {q.2.1, q.2.2}) := by
      intro U hU
      simp only [ball, mem_filter, mem_powersetCard] at hU
      obtain ⟨⟨hUS, hUc⟩, hun⟩ := hU
      rcases eq_or_ne U T with rfl | hne
      · exact mem_insert_self _ _
      · apply mem_insert_of_mem
        have hc1 : (T \ U).card ≤ 2 := by
          have := card_sdiff_add_card T U
          omega
        have hc2 : (U \ T).card ≤ 2 := by
          have := card_sdiff_add_card U T
          rw [union_comm] at this
          omega
        have hn1 : (T \ U).Nonempty := by
          rw [sdiff_nonempty]
          intro h
          exact hne (eq_of_subset_of_card_le h (by omega)).symm
        have hn2 : (U \ T).Nonempty := by
          rw [sdiff_nonempty]
          intro h
          exact hne (eq_of_subset_of_card_le h (by omega))
        have pair : ∀ R : Finset α, R.Nonempty → R.card ≤ 2 → ∃ a ∈ R, ∃ b ∈ R, R = {a, b} := by
          intro R hR hRc
          have : R.card = 1 ∨ R.card = 2 := by
            have := card_pos.mpr hR
            omega
          rcases this with h | h
          · obtain ⟨a, rfl⟩ := card_eq_one.mp h
            exact ⟨a, by simp, a, by simp, by simp⟩
          · obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp h
            exact ⟨a, by simp, b, by simp, rfl⟩
        obtain ⟨a, ha, b, hb, hab⟩ := pair _ hn1 hc1
        obtain ⟨c, hc, d, hd, hcd⟩ := pair _ hn2 hc2
        rw [mem_sdiff] at ha hb hc hd
        rw [mem_image]
        refine ⟨((a, b), (c, d)), ?_, ?_⟩
        · simp only [mem_product, mem_sdiff]
          exact ⟨⟨ha.1, hb.1⟩, ⟨hUS hc.1, hc.2⟩, ⟨hUS hd.1, hd.2⟩⟩
        · simp only
          rw [← hab, ← hcd]
          ext x
          simp only [mem_union, mem_sdiff]
          tauto
    calc (ball T).card ≤ _ := card_le_card hsub
      _ ≤ (((T ×ˢ T) ×ˢ ((S \ T) ×ˢ (S \ T))).card) + 1 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
      _ = k ^ 4 + 1 := by
          rw [card_product, card_product, card_product, card_sdiff_of_subset hT'.1, hS, hT'.2]
          have : 2 * k - k = k := by omega
          rw [this]; ring
  have hcov : S.powersetCard k ⊆ F.biUnion ball := by
    intro U hU
    rw [mem_biUnion]
    by_contra hcon
    push Not at hcon
    have hfar : ∀ T ∈ F, k + 3 ≤ (T ∪ U).card := by
      intro T hT
      have := hcon T hT
      simp only [ball, mem_filter, not_and, not_le] at this
      have := this hU
      omega
    have hUF : U ∉ F := by
      intro h
      have := hfar U h
      rw [union_self, (mem_powersetCard.mp hU).2] at this
      omega
    have : insert U F ∈ good := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset hU hF.1, ?_⟩
      intro T hT T' hT' hne
      rcases mem_insert.mp hT with h1 | h1 <;> rcases mem_insert.mp hT' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, union_comm]; exact hfar T' h2
      · rw [h2]; exact hfar T h1
      · exact hF.2 T h1 T' h2 hne
    have := hmax _ this
    rw [card_insert_of_notMem hUF] at this
    omega
  have := card_le_card hcov
  rw [card_powersetCard, hS] at this
  exact this.trans (card_biUnion_le_card_mul _ _ _ hball)

end far

section code

/-- A sparse family `𝓑` of `(n-1)`-subsets of a `2n`-set that meets every `(X, S)`-cube. -/
def HitCode (n k : ℕ) (𝓑 : Finset (Finset (Fin (2 * n)))) : Prop :=
  (∀ B ∈ 𝓑, B.card + 1 = n) ∧
  (∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → B.card + 2 ≤ (B ∪ B').card) ∧
  ∀ X S : Finset (Fin (2 * n)), Disjoint X S → X.card + k + 1 = n → S.card = 2 * k →
    ∃ T ⊆ S, T.card = k ∧ X ∪ T ∈ 𝓑

/-- The probabilistic construction. -/
lemma exists_hitCode {n k : ℕ} (hn : 1 ≤ n) (h : 16 * n ^ 3 * (k ^ 4 + 1) ≤ (2 * k).choose k) :
    ∃ 𝓑, HitCode n k 𝓑 := by
  classical
  have hn2 : 0 < n ^ 2 := by positivity
  have : NeZero (2 * n ^ 2) := ⟨by omega⟩
  let nb : (Finset (Fin (2 * n))) → Finset (Finset (Fin (2 * n))) := fun B => univ.filter fun B' => B'.card = B.card ∧
    (B ∪ B').card = B.card + 1
  have hself : ∀ B : (Finset (Fin (2 * n))), B ∉ nb B := by
    intro B hB
    simp only [nb, mem_filter, union_self] at hB
    omega
  have hnb : ∀ B : (Finset (Fin (2 * n))), B.card + 1 = n → (nb B).card ≤ n ^ 2 := by
    intro B hB
    have hsub : nb B ⊆ (B ×ˢ Bᶜ).image fun q => insert q.2 (B.erase q.1) := by
      intro B' hB'
      simp only [nb, mem_filter, mem_univ, true_and] at hB'
      have h1 : (B' \ B).card = 1 := by
        have := card_sdiff_add_card B' B
        rw [union_comm] at this
        omega
      have h2 : (B \ B').card = 1 := by
        have := card_sdiff_add_card B B'
        omega
      obtain ⟨y, hy⟩ := card_eq_one.mp h1
      obtain ⟨x, hx⟩ := card_eq_one.mp h2
      have hx' : x ∈ B \ B' := by rw [hx]; simp
      have hy' : y ∈ B' \ B := by rw [hy]; simp
      rw [mem_sdiff] at hx' hy'
      rw [mem_image]
      refine ⟨(x, y), by simp [hx'.1, hy'.2], ?_⟩
      ext z
      have e1 : z ∈ B \ B' ↔ z = x := by rw [hx]; simp
      have e2 : z ∈ B' \ B ↔ z = y := by rw [hy]; simp
      rw [mem_sdiff] at e1 e2
      simp only [mem_insert, mem_erase]
      tauto
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, card_compl, Fintype.card_fin]
    obtain ⟨b, hb⟩ : ∃ b, B.card = b := ⟨_, rfl⟩
    rw [hb] at hB ⊢
    subst hB
    have : 2 * (b + 1) - b = b + 2 := by omega
    rw [this]; nlinarith
  let Ω := Fintype.card ((Finset (Fin (2 * n))) → Fin (2 * n ^ 2))
  have hΩ : 0 < Ω := Fintype.card_pos
  -- the colourings that miss the cube `(X, S)`
  let valid : (Finset (Fin (2 * n))) × (Finset (Fin (2 * n))) → Prop := fun q =>
    Disjoint q.1 q.2 ∧ q.1.card + k + 1 = n ∧ q.2.card = 2 * k
  let miss : (Finset (Fin (2 * n))) × (Finset (Fin (2 * n))) → Finset ((Finset (Fin (2 * n))) → Fin (2 * n ^ 2)) := fun q => univ.filter fun f =>
    valid q ∧ ∀ T ⊆ q.2, T.card = k → ¬ Sel nb f (q.1 ∪ T)
  have hmiss : ∀ q : (Finset (Fin (2 * n))) × (Finset (Fin (2 * n))), (miss q).card * 16 ^ n < Ω := by
    rintro ⟨X, S⟩
    by_cases hv : valid (X, S)
    · obtain ⟨hXS, hXc, hSc⟩ := hv
      simp only at hXS hXc hSc
      obtain ⟨F, hF, hfar, hcount⟩ := exists_far S hSc
      have hFc : 16 * n ^ 3 ≤ F.card :=
        Nat.le_of_mul_le_mul_right (h.trans hcount) (by positivity)
      obtain ⟨G, hGF, hGc⟩ := exists_subset_card_eq hFc
      have hGS : ∀ T ∈ G, T ⊆ S ∧ T.card = k := fun T hT => mem_powersetCard.mp (hF (hGF hT))
      have hdis : ∀ T ∈ G, Disjoint X T := fun T hT => hXS.mono_right (hGS T hT).1
      have hcard : ∀ T ∈ G, (X ∪ T).card + 1 = n := by
        intro T hT
        rw [card_union_of_disjoint (hdis T hT), (hGS T hT).2]
        omega
      have hinj : Set.InjOn (fun T => X ∪ T) (G : Set (Finset (Fin (2 * n)))) := by
        intro T hT T' hT' he
        have he : X ∪ T = X ∪ T' := he
        by_contra hne
        have := hfar T (hGF hT) T' (hGF hT') hne
        have hsub : T ∪ T' ⊆ T := by
          apply union_subset subset_rfl
          intro x hx
          have : x ∈ X ∪ T := by rw [he]; exact mem_union_right _ hx
          rcases mem_union.mp this with h | h
          · exact absurd hx (disjoint_left.mp (hdis T' hT') h)
          · exact h
        have := card_le_card hsub
        have := (hGS T hT).2
        omega
      let U : Finset (Finset (Fin (2 * n))) := G.image fun T => X ∪ T
      have hUc : U.card = 16 * n ^ 3 := by rw [card_image_of_injOn hinj, hGc]
      have hm := card_miss (K := Fin (2 * n ^ 2)) nb hn (by simp ) U
        (by
          intro v hv
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hv
          exact ⟨hself _, hnb _ (hcard T hT)⟩)
        (by
          intro v hv w hw hvw
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hv
          obtain ⟨T', hT', rfl⟩ := mem_image.mp hw
          rw [disjoint_left]
          intro W hW hW'
          have close : ∀ A W : (Finset (Fin (2 * n))), W ∈ insert A (nb A) →
              W.card = A.card ∧ (A ∪ W).card ≤ A.card + 1 := by
            intro A W h
            rcases mem_insert.mp h with rfl | h
            · simp
            · simp only [nb, mem_filter, mem_univ, true_and] at h
              exact ⟨h.1, h.2.le⟩
          obtain ⟨a1, a2⟩ := close _ _ hW
          obtain ⟨b1, b2⟩ := close _ _ hW'
          have hne : T ≠ T' := fun he => hvw (by rw [he])
          have hf := hfar T (hGF hT) T' (hGF hT') hne
          have e1 : ((X ∪ T) ∪ (X ∪ T')).card = X.card + (T ∪ T').card := by
            have : (X ∪ T) ∪ (X ∪ T') = X ∪ (T ∪ T') := by
              ext x; simp only [mem_union]; tauto
            rw [this, card_union_of_disjoint]
            exact disjoint_union_right.mpr ⟨hdis T hT, hdis T' hT'⟩
          have e2 : ((X ∪ T) ∪ (X ∪ T')).card ≤ ((X ∪ T) ∪ W).card + ((X ∪ T') \ W).card := by
            refine (card_le_card ?_).trans (card_union_le _ _)
            intro x hx
            simp only [mem_union, mem_sdiff] at hx ⊢
            tauto
          have e3 := card_sdiff_add_card (X ∪ T') W
          have c1 := hcard T hT
          have c2 := hcard T' hT'
          omega)
      have hsub : (miss (X, S)).card ≤
          (univ.filter fun f : (Finset (Fin (2 * n))) → Fin (2 * n ^ 2) => ∀ v ∈ U, ¬ Sel nb f v).card := by
        apply card_le_card
        intro f hf
        simp only [miss, mem_filter, mem_univ, true_and] at hf ⊢
        intro v hv
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hv
        exact hf.2 T (hGS T hT).1 (hGS T hT).2
      rw [hUc] at hm
      set Q := 4 * n ^ 2
      have hQ : 2 ≤ Q := by omega
      have hexp : 16 * n ^ 3 = Q * (4 * n) := by simp only [Q]; ring
      rw [hexp, pow_mul Q Q, pow_mul (Q - 1) Q] at hm
      have hlt := two_mul_pow_lt hQ
      have hpow : 16 ^ n * ((Q - 1) ^ Q) ^ (4 * n) < (Q ^ Q) ^ (4 * n) := by
        have : (16 : ℕ) ^ n = 2 ^ (4 * n) := by rw [pow_mul]; norm_num
        rw [this, ← mul_pow]
        exact Nat.pow_lt_pow_left hlt (by omega)
      set a := ((Q - 1) ^ Q) ^ (4 * n)
      set b := (Q ^ Q) ^ (4 * n)
      have ha : 0 < a := pow_pos (pow_pos (by omega) _) _
      have h1 : (miss (X, S)).card * b ≤ a * Ω := (Nat.mul_le_mul_right _ hsub).trans hm
      rcases Nat.eq_zero_or_pos (miss (X, S)).card with h0 | h0
      · rw [h0, zero_mul]; exact hΩ
      · have h2 : ((miss (X, S)).card * 16 ^ n) * a < Ω * a := by
          calc ((miss (X, S)).card * 16 ^ n) * a = (miss (X, S)).card * (16 ^ n * a) := by ring
            _ < (miss (X, S)).card * b := Nat.mul_lt_mul_of_pos_left hpow h0
            _ ≤ Ω * a := by rw [mul_comm Ω]; exact h1
        exact Nat.lt_of_mul_lt_mul_right h2
    · have : miss (X, S) = ∅ := by
        ext f
        simp only [miss, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hf => hv hf.1
      rw [this, card_empty, zero_mul]
      exact hΩ
  have hsum : ((univ : Finset ((Finset (Fin (2 * n))) × (Finset (Fin (2 * n))))).biUnion miss).card < Ω := by
    have h1 : ((univ : Finset ((Finset (Fin (2 * n))) × (Finset (Fin (2 * n))))).biUnion miss).card ≤ ∑ q : (Finset (Fin (2 * n))) × (Finset (Fin (2 * n))), (miss q).card :=
      card_biUnion_le
    have h2 : (∑ q : (Finset (Fin (2 * n))) × (Finset (Fin (2 * n))), (miss q).card) * 16 ^ n < 16 ^ n * Ω := by
      have hcard : Fintype.card ((Finset (Fin (2 * n))) × (Finset (Fin (2 * n)))) = 16 ^ n := by
        simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
        rw [← pow_add]
        have : 2 * n + 2 * n = 4 * n := by ring
        rw [this, pow_mul]; norm_num
      calc (∑ q : (Finset (Fin (2 * n))) × (Finset (Fin (2 * n))), (miss q).card) * 16 ^ n = ∑ q : (Finset (Fin (2 * n))) × (Finset (Fin (2 * n))), (miss q).card * 16 ^ n := by
            rw [sum_mul]
        _ < ∑ _q : (Finset (Fin (2 * n))) × (Finset (Fin (2 * n))), Ω := sum_lt_sum_of_nonempty univ_nonempty fun q _ => hmiss q
        _ = _ := by rw [sum_const, card_univ, hcard, smul_eq_mul]
    rw [mul_comm] at h2
    exact h1.trans_lt (Nat.lt_of_mul_lt_mul_left h2)
  have : ∃ f : (Finset (Fin (2 * n))) → Fin (2 * n ^ 2), f ∉ (univ : Finset ((Finset (Fin (2 * n))) × (Finset (Fin (2 * n))))).biUnion miss := by
    by_contra hcon
    push Not at hcon
    have : (univ : Finset ((Finset (Fin (2 * n))) × (Finset (Fin (2 * n))))).biUnion miss = univ := eq_univ_iff_forall.mpr hcon
    rw [this, card_univ] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨f, hf⟩ := this
  refine ⟨univ.filter fun B => B.card + 1 = n ∧ Sel nb f B, ?_, ?_, ?_⟩
  · intro B hB
    exact (mem_filter.mp hB).2.1
  · intro B hB B' hB' hne
    obtain ⟨_, hc, hs⟩ := mem_filter.mp hB
    obtain ⟨_, hc', hs'⟩ := mem_filter.mp hB'
    have h1 : B.card + 1 ≤ (B ∪ B').card := by
      by_contra hcon
      have hle : (B ∪ B').card ≤ B.card := by omega
      have e1 := eq_of_subset_of_card_le (subset_union_left (s₁ := B) (s₂ := B')) hle
      have e2 := eq_of_subset_of_card_le (subset_union_right (s₁ := B) (s₂ := B')) (by omega)
      exact hne (e1.trans e2.symm)
    have h2 : (B ∪ B').card ≠ B.card + 1 := by
      intro he
      have : B' ∈ nb B := by
        simp only [nb, mem_filter, mem_univ, true_and]
        exact ⟨by omega, he⟩
      exact hs.2 B' this hs'.1
    omega
  · intro X S hXS hX hS
    by_contra hcon
    push Not at hcon
    apply hf
    rw [mem_biUnion]
    refine ⟨(X, S), mem_univ _, ?_⟩
    simp only [miss, mem_filter, mem_univ, true_and]
    refine ⟨⟨hXS, hX, hS⟩, fun T hT hTc hsel => hcon T hT hTc ?_⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, hsel⟩
    rw [card_union_of_disjoint (hXS.mono_right hT), hTc]
    omega

end code

section matroid

open Matroid

/-- `M` is isomorphic to the uniform matroid `U_{r,m}`: it has `m` elements, and a set is
independent if and only if it has at most `r` elements. -/
def IsUniform {α : Type*} (M : Matroid α) (r m : ℕ) : Prop :=
  M.E.Finite ∧ M.E.ncard = m ∧ ∀ I ⊆ M.E, (M.Indep I ↔ I.ncard ≤ r)

/-- `M` is an elementary projection of `N`: there are a matroid `L` and an element `e` of `L` such
that `N = L \ e` and `M = L / e`. -/
def IsElemProj {α : Type*} (M N : Matroid α) : Prop :=
  ∃ L : Matroid α, ∃ e ∈ L.E, N = L ＼ {e} ∧ M = L ／ {e}

/-- `M` has a minor isomorphic to `U_{r,m}`. -/
def HasUniformMinor {α : Type*} (M : Matroid α) (r m : ℕ) : Prop :=
  ∃ N : Matroid α, N ≤m M ∧ IsUniform N r m

/-- Lemma 7.2 holds for `k` with the value `n`: every elementary projection of `U_{n,2n}` has a
`U_{k,2k}`-minor. -/
def Forces (n k : ℕ) : Prop :=
  ∀ (α : Type) (N M : Matroid α), IsUniform N n (2 * n) → IsElemProj M N →
    HasUniformMinor M k (2 * k)

variable {α : Type*}

lemma hasUniformMinor_of_sets [DecidableEq α] {M : Matroid α} {k : ℕ} {X S : Finset α}
    (hS : (S : Set α) ⊆ M.E) (hd : Disjoint X S)
    (hgood : ∀ T ⊆ S, T.card ≤ k → M.Indep ((X ∪ T : Finset α) : Set α))
    (hbad : ∀ T ⊆ S, T.card = k + 1 → ¬ M.Indep ((X ∪ T : Finset α) : Set α)) :
    HasUniformMinor M k S.card := by
  have hX : M.Indep (X : Set α) := by
    have := hgood ∅ (empty_subset _) (by simp)
    simpa using this
  have hdS : Disjoint (X : Set α) (S : Set α) := by exact_mod_cast hd
  refine ⟨M ／ (X : Set α) ＼ (M.E \ ((X : Set α) ∪ S)), ⟨_, _, rfl⟩, ?_⟩
  have hE : (M ／ (X : Set α) ＼ (M.E \ ((X : Set α) ∪ S))).E = (S : Set α) := by
    rw [delete_ground, contract_ground]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, not_and, not_not]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact (h3 h1).resolve_left h2
    · intro hx
      exact ⟨⟨hS hx, fun h => Set.disjoint_left.mp hdS h hx⟩, fun _ => Or.inr hx⟩
  refine ⟨by rw [hE]; exact S.finite_toSet, by rw [hE, Set.ncard_coe_finset], ?_⟩
  intro I hI
  rw [hE] at hI
  obtain ⟨T, rfl⟩ : ∃ T : Finset α, (T : Set α) = I :=
    ⟨(S.finite_toSet.subset hI).toFinset, by simp⟩
  have hTS : T ⊆ S := by exact_mod_cast hI
  rw [delete_indep_iff, hX.contract_indep_iff, Set.ncard_coe_finset]
  have hun : ((T : Set α) ∪ (X : Set α)) = ((X ∪ T : Finset α) : Set α) := by
    push_cast; exact Set.union_comm _ _
  rw [hun]
  constructor
  · rintro ⟨⟨_, h⟩, _⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (s := T) (n := k + 1) hcon
    refine hbad T' (hT'.trans hTS) hc (h.subset ?_)
    exact_mod_cast union_subset_union_right hT'
  · intro h
    refine ⟨⟨(hdS.mono_right hI).symm, hgood T hTS h⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro x hx ⟨_, hx'⟩
    exact hx' (Or.inr (hI hx))

lemma IsUniform.hasUniformMinor {M : Matroid α} {n k : ℕ} (h : IsUniform M n (2 * n))
    (hk : k ≤ n) : HasUniformMinor M k (2 * k) := by
  classical
  obtain ⟨hf, hc, hI⟩ := h
  have hcE : hf.toFinset.card = 2 * n := by rw [← Set.ncard_eq_toFinset_card _ hf, hc]
  obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq (s := hf.toFinset) (n := n - k) (by omega)
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := hf.toFinset \ X) (n := 2 * k)
    (by rw [card_sdiff_of_subset hX]; omega)
  have hSE : S ⊆ hf.toFinset := hS.trans sdiff_subset
  have hXS : Disjoint X S := disjoint_of_subset_right hS disjoint_sdiff
  have hcard : ∀ T ⊆ S, (X ∪ T).card = n - k + T.card := fun T hT => by
    rw [card_union_of_disjoint (hXS.mono_right hT), hXc]
  have hsub : ∀ T ⊆ S, ((X ∪ T : Finset α) : Set α) ⊆ M.E := by
    intro T hT x hx
    have : x ∈ X ∪ T := by exact_mod_cast hx
    have : x ∈ hf.toFinset := (union_subset hX (hT.trans hSE)) this
    simpa using this
  rw [← hSc]
  refine hasUniformMinor_of_sets (X := X) (S := S) ?_ hXS ?_ ?_
  · intro x hx
    have : x ∈ hf.toFinset := hSE (by exact_mod_cast hx)
    simpa using this
  · intro T hT hTc
    rw [hI _ (hsub T hT), Set.ncard_coe_finset, hcard T hT]; omega
  · intro T hT hTc
    rw [hI _ (hsub T hT), Set.ncard_coe_finset, hcard T hT]; omega

/-- **Upper bound (Lemma 7.2 with an explicit value of `n`).**  Every elementary projection of
`U_{n,2n}` has a `U_{k,2k}`-minor as soon as `n ≥ C(2k-1, k) + k - 1` (and `n ≥ 2` if `k = 1`). -/
theorem hasUniformMinor_of_isElemProj {M N : Matroid α} {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (hn : (2 * k - 1).choose k + k - 1 ≤ n) (hN : IsUniform N n (2 * n)) (hM : IsElemProj M N) :
    HasUniformMinor M k (2 * k) := by
  classical
  obtain ⟨L, e, he, rfl, rfl⟩ := hM
  rcases L.isLoop_or_isNonloop e he with hl | hnl
  · have : L ／ {e} = L ＼ {e} :=
      contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr hl)
    rw [this]
    exact hN.hasUniformMinor (by omega)
  obtain ⟨hf, hc, hI⟩ := hN
  rw [delete_ground] at hf hc hI
  have hunif : ∀ I ⊆ L.E \ {e}, (L.Indep I ↔ I.ncard ≤ n) := by
    intro I hIE
    rw [← hI I hIE, deleteElem_indep_iff]
    exact ⟨fun h => ⟨h, fun heI => (hIE heI).2 rfl⟩, fun h => h.1⟩
  have hcE : hf.toFinset.card = 2 * n := by rw [← Set.ncard_eq_toFinset_card _ hf, hc]
  by_cases hB : ∃ I ⊆ L.E \ {e}, (L ／ {e}).Indep I ∧ I.ncard = n
  · -- `e` is a coloop: the projection is `U_{n,2n}` itself
    obtain ⟨I, hIE, hIi, hIc⟩ := hB
    rw [hnl.contractElem_indep_iff] at hIi
    refine IsUniform.hasUniformMinor (n := n) ⟨hf, hc, ?_⟩ (by omega)
    intro D hD
    rw [contract_ground] at hD
    rw [hnl.contractElem_indep_iff]
    constructor
    · rintro ⟨_, h⟩
      exact (hunif D hD).mp (h.subset (Set.subset_insert _ _))
    · intro hDc
      refine ⟨fun h => (hD h).2 rfl, ?_⟩
      obtain ⟨D', hDD', hD'E, hD'c⟩ := Set.exists_subsuperset_card_eq hD hDc (by omega : n ≤ _)
      have hD'i : L.Indep D' := (hunif D' hD'E).mpr hD'c.le
      have hIfin := hf.subset hIE
      have hD'fin := hf.subset hD'E
      have hlt : D'.encard < (insert e I).encard := by
        rw [← hD'fin.cast_ncard_eq, ← (hIfin.insert e).cast_ncard_eq,
          Set.ncard_insert_of_notMem hIi.1 hIfin, hIc, hD'c]
        exact_mod_cast Nat.lt_succ_self n
      obtain ⟨z, hz, hzi⟩ := hD'i.augment hIi.2 hlt
      have hze : z = e := by
        rcases hz.1 with h | h
        · exact h
        · exfalso
          have := (hunif _ (Set.insert_subset (hIE h) hD'E)).mp hzi
          rw [Set.ncard_insert_of_notMem hz.2 hD'fin, hD'c] at this
          omega
      subst hze
      exact hzi.subset (Set.insert_subset_insert hDD')
  · push Not at hB
    have hmemE : ∀ {x}, x ∈ hf.toFinset ↔ x ∈ L.E \ {e} := fun {x} => by simp
    have hEs : ∀ {W : Finset α}, W ⊆ hf.toFinset → (W : Set α) ⊆ L.E \ {e} :=
      fun hW x hx => hmemE.mp (hW (by exact_mod_cast hx))
    have hind : ∀ W : Finset α, W ⊆ hf.toFinset →
        ((L ／ {e}).Indep (W : Set α) ↔ L.Indep ((insert e W : Finset α) : Set α)) := by
      intro W hW
      rw [hnl.contractElem_indep_iff]
      push_cast
      exact ⟨fun h => h.2, fun h => ⟨fun h' => (hEs hW h').2 rfl, h⟩⟩
    have heE : ∀ W : Finset α, W ⊆ hf.toFinset → e ∉ W :=
      fun W hW h => (hmemE.mp (hW h)).2 rfl
    obtain ⟨X, hXE, S, hSE, hXS, hXc, hSc, hgood⟩ := greedy hf.toFinset
      (fun W => (L ／ {e}).Indep (W : Set α))
      (fun I J hIJ hJ => hJ.subset (by exact_mod_cast hIJ)) (by simp)
      (by
        intro W hWE hW hWc x hx y hy hxW hyW hxy
        rw [hind W hWE] at hW
        rw [hind _ (insert_subset hx hWE), hind _ (insert_subset hy hWE)]
        have heW := heE W hWE
        have hJsub : insert x (insert y W) ⊆ hf.toFinset := insert_subset hx (insert_subset hy hWE)
        have hxyW : x ∉ insert y W := by
          simp only [mem_insert, not_or]; exact ⟨hxy, hxW⟩
        have hJ : L.Indep ((insert x (insert y W) : Finset α) : Set α) := by
          rw [hunif _ (hEs hJsub), Set.ncard_coe_finset, card_insert_of_notMem hxyW,
            card_insert_of_notMem hyW]
          omega
        obtain ⟨z, hz, hzW, hzi⟩ := hW.augment_finset hJ (by
          rw [card_insert_of_notMem hxyW, card_insert_of_notMem hyW, card_insert_of_notMem heW]
          omega)
        simp only [mem_insert, not_or] at hz hzW
        rcases hz with rfl | rfl | hz
        · left
          push_cast at hzi ⊢
          rwa [Set.insert_comm]
        · right
          push_cast at hzi ⊢
          rwa [Set.insert_comm]
        · exact absurd hz hzW.2)
      hcE hk hkn hn
    rw [← hSc]
    refine hasUniformMinor_of_sets (X := X) (S := S) (hEs hSE) hXS hgood ?_
    intro T hT hTc h
    refine hB _ (hEs (union_subset hXE (hT.trans hSE))) h ?_
    rw [Set.ncard_coe_finset, card_union_of_disjoint (hXS.mono_right hT)]
    omega

theorem forces {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (hn : (2 * k - 1).choose k + k - 1 ≤ n) : Forces n k :=
  fun _ _ _ hN hM => hasUniformMinor_of_isElemProj hk hkn hn hN hM

/-! ### The lower bound -/

/-- The set `{e} ∪ B` of the extension, with `e = none`. -/
def circ {n : ℕ} (B : Finset (Fin (2 * n))) : Finset (Option (Fin (2 * n))) :=
  insert none (B.map Function.Embedding.some)

lemma none_mem_circ {n : ℕ} (B : Finset (Fin (2 * n))) : none ∈ circ B := by simp [circ]

lemma some_mem_circ {n : ℕ} (B : Finset (Fin (2 * n))) (x : Fin (2 * n)) :
    some x ∈ circ B ↔ x ∈ B := by simp [circ]

lemma circ_inj {n : ℕ} {B B' : Finset (Fin (2 * n))} (h : circ B = circ B') : B = B' := by
  ext x
  rw [← some_mem_circ B, ← some_mem_circ B', h]

lemma card_circ {n : ℕ} (B : Finset (Fin (2 * n))) : (circ B).card = B.card + 1 := by
  rw [circ, card_insert_of_notMem (by simp), card_map]

/-- The sparse paving extension of `U_{n,2n}` by `none`, whose nonspanning circuits of size `n` are
the sets `{none} ∪ B` with `B ∈ 𝓑`. -/
def sparse {n k : ℕ} {𝓑 : Finset (Finset (Fin (2 * n)))} (h : HitCode n k 𝓑) :
    Matroid (Option (Fin (2 * n))) :=
  Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ
    (fun D => D.ncard = n ∧ ∀ B ∈ 𝓑, D ≠ (circ B : Set (Option (Fin (2 * n)))))
    (by
      obtain ⟨T, -, hT⟩ := exists_subset_card_eq
        (s := (univ : Finset (Fin (2 * n))).map Function.Embedding.some) (n := n)
        (by rw [card_map, card_univ, Fintype.card_fin]; omega)
      obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq
        (s := (univ : Finset (Fin (2 * n))).map Function.Embedding.some) (n := n)
        (by rw [card_map, card_univ, Fintype.card_fin]; omega)
      refine ⟨(D : Set _), by rw [Set.ncard_coe_finset, hDc], ?_⟩
      intro B _ he
      have he : D = circ B := by exact_mod_cast he
      have : none ∈ D := by rw [he]; exact none_mem_circ B
      have := hD this
      simp at this)
    (by
      classical
      rintro X Y ⟨hXc, hX⟩ ⟨hYc, hY⟩ a ⟨haX, haY⟩
      have hfX : X.Finite := Set.toFinite _
      have hfY : Y.Finite := Set.toFinite _
      have hcXa : (X \ {a}).ncard + 1 = n := by
        rw [Set.ncard_sdiff_singleton_add_one haX hfX, hXc]
      have hins : ∀ b ∈ Y \ X, (insert b (X \ {a})).ncard = n := by
        intro b hb
        have hn : b ∉ X \ {a} := fun h => hb.2 h.1
        rw [Set.ncard_insert_of_notMem hn (Set.toFinite _), hcXa]
      have hne : (Y \ X).Nonempty := by
        rw [Set.sdiff_nonempty]
        intro hsub
        have := Set.eq_of_subset_of_ncard_le hsub (by omega) hfX
        exact haY (this ▸ haX)
      obtain ⟨b, hb⟩ := hne
      by_cases hb1 : ∀ B ∈ 𝓑, insert b (X \ {a}) ≠ (circ B : Set (Option (Fin (2 * n))))
      · exact ⟨b, hb, hins b hb, hb1⟩
      push Not at hb1
      obtain ⟨B, hB, heB⟩ := hb1
      by_cases hone : ∃ c ∈ Y \ X, c ≠ b
      · obtain ⟨c, hc, hcb⟩ := hone
        refine ⟨c, hc, hins c hc, ?_⟩
        intro B' hB' heB'
        have hBB' : B ≠ B' := by
          rintro rfl
          have : c ∈ insert b (X \ {a}) := by rw [heB, ← heB']; exact Set.mem_insert _ _
          rcases this with h | h
          · exact hcb h
          · exact hc.2 h.1
        have h1 := h.2.1 B hB B' hB' hBB'
        have h2 : (circ (B ∪ B') : Set (Option (Fin (2 * n)))) ⊆
            insert c (insert b (X \ {a})) := by
          intro x hx
          have hx : x ∈ circ (B ∪ B') := by exact_mod_cast hx
          have : x ∈ circ B ∨ x ∈ circ B' := by
            cases x with
            | none => exact Or.inl (none_mem_circ B)
            | some y =>
              rw [some_mem_circ, mem_union] at hx
              rw [some_mem_circ, some_mem_circ]
              exact hx
          rcases this with h | h
          · have : x ∈ insert b (X \ {a}) := by rw [heB]; exact_mod_cast h
            exact Set.mem_insert_of_mem _ this
          · have : x ∈ insert c (X \ {a}) := by rw [heB']; exact_mod_cast h
            rcases this with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
        have h4 := Set.ncard_insert_le c (insert b (X \ {a}))
        rw [Set.ncard_coe_finset, card_circ] at h3
        have h5 := hins b hb
        have h6 := h.1 B hB
        omega
      · push Not at hone
        refine ⟨b, hb, ?_⟩
        have hsub : Y ⊆ insert b (X \ {a}) := by
          intro y hy
          by_cases hyX : y ∈ X
          · exact Or.inr ⟨hyX, fun h => haY (by rw [← (h : y = a)]; exact hy)⟩
          · exact Or.inl (hone y ⟨hy, hyX⟩)
        have : Y = insert b (X \ {a}) :=
          Set.eq_of_subset_of_ncard_le hsub (by rw [hins b hb, hYc]) (Set.toFinite _)
        rw [← this]
        exact ⟨hYc, hY⟩)
    (fun _ _ => Set.subset_univ _)

lemma sparse_isBase {n k : ℕ} {𝓑 : Finset (Finset (Fin (2 * n)))} (h : HitCode n k 𝓑)
    (D : Set (Option (Fin (2 * n)))) : (sparse h).IsBase D ↔
      D.ncard = n ∧ ∀ B ∈ 𝓑, D ≠ (circ B : Set (Option (Fin (2 * n)))) := Iff.rfl

lemma sparse_ground {n k : ℕ} {𝓑 : Finset (Finset (Fin (2 * n)))} (h : HitCode n k 𝓑) :
    (sparse h).E = Set.univ := rfl

lemma sparse_delete {n k : ℕ} {𝓑 : Finset (Finset (Fin (2 * n)))} (h : HitCode n k 𝓑) :
    IsUniform (sparse h ＼ {none}) n (2 * n) := by
  have hc : ((Set.univ : Set (Option (Fin (2 * n)))) \ {none}).ncard = 2 * n := by
    have := Set.ncard_sdiff_singleton_add_one (Set.mem_univ (none : Option (Fin (2 * n))))
      Set.finite_univ
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at this
    omega
  refine ⟨Set.toFinite _, by rw [delete_ground, sparse_ground, hc], ?_⟩
  intro I hI
  rw [delete_ground, sparse_ground] at hI
  rw [deleteElem_indep_iff]
  constructor
  · rintro ⟨hi, _⟩
    obtain ⟨D, hD, hID⟩ := hi.exists_isBase_superset
    rw [sparse_isBase] at hD
    have := Set.ncard_le_ncard hID (Set.toFinite _)
    have := hD.1
    omega
  · intro hIc
    have hnI : none ∉ I := fun h => (hI h).2 rfl
    refine ⟨?_, hnI⟩
    obtain ⟨D, hID, hDE, hDc⟩ := Set.exists_subsuperset_card_eq hI hIc (by omega : n ≤ _)
    have : (sparse h).IsBase D := by
      rw [sparse_isBase]
      refine ⟨hDc, fun B _ he => ?_⟩
      have : none ∈ D := by rw [he]; exact_mod_cast none_mem_circ B
      exact (hDE this).2 rfl
    exact this.indep.subset hID

lemma sparse_contract {n k : ℕ} {𝓑 : Finset (Finset (Fin (2 * n)))} (h : HitCode n k 𝓑)
    (hB₀ : ∃ B₀ : Finset (Fin (2 * n)), B₀.card + 1 = n ∧ B₀ ∉ 𝓑) :
    ¬ HasUniformMinor (sparse h ／ {none}) k (2 * k) := by
  classical
  rintro ⟨N, ⟨C, D, rfl⟩, hfin, hcard, hunif⟩
  obtain ⟨B₀, hB₀c, hB₀⟩ := hB₀
  have hnone : (sparse h).Indep {none} := by
    have : (sparse h).IsBase (circ B₀ : Set (Option (Fin (2 * n)))) := by
      rw [sparse_isBase, Set.ncard_coe_finset, card_circ]
      refine ⟨hB₀c, fun B hB he => hB₀ ?_⟩
      have he : circ B₀ = circ B := by exact_mod_cast he
      rwa [circ_inj he]
    exact this.indep.subset (by
      rw [Set.singleton_subset_iff]; exact_mod_cast none_mem_circ B₀)
  set M := sparse h ／ {none} with hM
  have hbase : ∀ Q, M.IsBase Q ↔ (sparse h).IsBase (Q ∪ {none}) ∧ Disjoint Q {none} :=
    fun Q => hnone.contract_isBase_iff
  have hbc : ∀ Q, M.IsBase Q → none ∉ Q ∧ Q.ncard + 1 = n := by
    intro Q hQ
    rw [hbase, sparse_isBase, Set.disjoint_singleton_right] at hQ
    refine ⟨hQ.2, ?_⟩
    have := hQ.1.1
    rwa [Set.union_singleton, Set.ncard_insert_of_notMem hQ.2 (Set.toFinite _)] at this
  obtain ⟨J, hJ⟩ := M.exists_isBasis' C
  have hNi : ∀ I, (M ／ C ＼ D).Indep I ↔ (M.Indep (I ∪ J) ∧ Disjoint C I) ∧ Disjoint I D := by
    intro I
    rw [delete_indep_iff, hJ.contract_indep_iff]
  set S := (M ／ C ＼ D).E with hSdef
  have hSC : Disjoint C S := by
    rw [Set.disjoint_right]
    intro x hx
    exact hx.1.2
  have hSD : Disjoint S D := by
    rw [Set.disjoint_left]
    intro x hx
    exact hx.2
  -- independent sets `I ⊆ S` have at most `k` elements, where `I ∪ J` independent suffices
  have hle : ∀ I ⊆ S, M.Indep (I ∪ J) → I.ncard ≤ k := by
    intro I hI hi
    exact (hunif I hI).mp ((hNi I).mpr ⟨⟨hi, hSC.mono_right hI⟩, hSD.mono_left hI⟩)
  have hge : ∀ I ⊆ S, I.ncard ≤ k → M.Indep (I ∪ J) := by
    intro I hI hi
    exact ((hNi I).mp ((hunif I hI).mpr hi)).1.1
  obtain ⟨T₀, -, hT₀S, hT₀c⟩ := Set.exists_subsuperset_card_eq (Set.empty_subset S)
    (by simp : (∅ : Set (Option (Fin (2 * n)))).ncard ≤ k) (by omega)
  obtain ⟨Q, hQ, hQsup⟩ := (hge T₀ hT₀S hT₀c.le).exists_isBase_superset
  obtain ⟨hnQ, hQc⟩ := hbc Q hQ
  have hT₀Q : T₀ ⊆ Q := Set.subset_union_left.trans hQsup
  have hJQ : J ⊆ Q := Set.subset_union_right.trans hQsup
  have hJS : ∀ x ∈ J, x ∉ S := fun x hx hxS => Set.disjoint_left.mp hSC (hJ.subset hx) hxS
  -- no element of `S` outside a `k`-subset `T` of `S` can be added to it
  have hadd : ∀ T ⊆ S, T.ncard = k → ∀ z ∈ S, z ∉ T → ¬ M.Indep (insert z T ∪ J) := by
    intro T hT hTc z hz hzT hi
    have := hle _ (Set.insert_subset hz hT) hi
    rw [Set.ncard_insert_of_notMem hzT (Set.toFinite _)] at this
    omega
  let X : Set (Option (Fin (2 * n))) := Q \ T₀
  have hXS : Disjoint X S := by
    rw [Set.disjoint_left]
    rintro z ⟨hzQ, hzT⟩ hzS
    refine hadd T₀ hT₀S hT₀c z hzS hzT (hQ.indep.subset ?_)
    exact Set.union_subset (Set.insert_subset hzQ hT₀Q) hJQ
  have hXc : X.ncard + k + 1 = n := by
    have : X.ncard + T₀.ncard = Q.ncard := Set.ncard_sdiff_add_ncard_of_subset hT₀Q (Set.toFinite _)
    omega
  have hnX : none ∉ X := fun h => hnQ h.1
  have hnS : none ∉ S := by
    intro hh
    have : none ∈ M.E := hh.1.1
    rw [hM, contract_ground] at this
    exact this.2 rfl
  -- pull back to `Fin (2 * n)`
  let X' : Finset (Fin (2 * n)) := univ.filter fun x => some x ∈ X
  let S' : Finset (Fin (2 * n)) := univ.filter fun x => some x ∈ S
  have pull : ∀ Y : Set (Option (Fin (2 * n))), none ∉ Y →
      Y.ncard = (univ.filter fun x : Fin (2 * n) => some x ∈ Y).card := by
    intro Y hY
    rw [← card_map Function.Embedding.some, ← Set.ncard_coe_finset]
    congr 1
    ext x
    cases x with
    | none => simpa using hY
    | some y => simp
  obtain ⟨T', hT'S, hT'c, hmem⟩ := h.2.2 X' S'
    (by
      rw [disjoint_left]
      intro x hx hx'
      simp only [X', S', mem_filter, mem_univ, true_and] at hx hx'
      exact Set.disjoint_left.mp hXS hx hx')
    (by have e : X.ncard = X'.card := by convert pull X hnX
        omega)
    (by have e : S.ncard = S'.card := by convert pull S hnS
        omega)
  let T : Set (Option (Fin (2 * n))) := (T'.map Function.Embedding.some : Finset _)
  have hTS : T ⊆ S := by
    intro x hx
    simp only [T, coe_map, Set.mem_image, mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := hT'S hy
    simpa [S'] using this
  have hTc : T.ncard = k := by rw [Set.ncard_coe_finset, card_map, hT'c]
  obtain ⟨Q', hQ', hTQ', hQ'sub⟩ := (hge T hTS hTc.le).exists_isBase_subset_union_isBase hQ
  obtain ⟨hnQ', hQ'c⟩ := hbc Q' hQ'
  have hsub : Q' ⊆ X ∪ T := by
    intro z hz
    rcases hQ'sub hz with (hzT | hzJ) | hzQ
    · exact Or.inr hzT
    · exact Or.inl ⟨hJQ hzJ, fun hh => hJS z hzJ (hT₀S hh)⟩
    · by_cases hzT₀ : z ∈ T₀
      · by_cases hzT : z ∈ T
        · exact Or.inr hzT
        · exfalso
          refine hadd T hTS hTc z (hT₀S hzT₀) hzT (hQ'.indep.subset ?_)
          exact Set.union_subset (Set.insert_subset hz (Set.subset_union_left.trans hTQ'))
            (Set.subset_union_right.trans hTQ')
      · exact Or.inl ⟨hzQ, hzT₀⟩
  have hXT : (X ∪ T).ncard = X.ncard + T.ncard :=
    Set.ncard_union_eq (hXS.mono_right hTS) (Set.toFinite _) (Set.toFinite _)
  have hQ'eq : Q' = X ∪ T := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hfinal := ((hbase Q').mp hQ').1
  rw [sparse_isBase] at hfinal
  apply hfinal.2 _ hmem
  rw [hQ'eq]
  ext x
  cases x with
  | none => simp [circ]
  | some y =>
    have : some y ∈ (circ (X' ∪ T') : Set (Option (Fin (2 * n)))) ↔ y ∈ X' ∪ T' := by
      rw [mem_coe, some_mem_circ]
    rw [this]
    simp [X', T]

theorem not_forces_of_hitCode {n k : ℕ} {𝓑 : Finset (Finset (Fin (2 * n)))} (h : HitCode n k 𝓑)
    (hB₀ : ∃ B₀ : Finset (Fin (2 * n)), B₀.card + 1 = n ∧ B₀ ∉ 𝓑) : ¬ Forces n k := by
  intro hF
  exact sparse_contract h hB₀ (hF _ (sparse h ＼ {none}) (sparse h ／ {none}) (sparse_delete h)
    ⟨sparse h, none, by rw [sparse_ground]; exact Set.mem_univ _, rfl, rfl⟩)

/-- The hypotheses of the upper bound are satisfiable: for every `n ≥ 1` there are a copy `N` of
`U_{n,2n}` and an elementary projection `M` of `N` which is not `N` itself. -/
theorem exists_isElemProj {n : ℕ} (hn : 1 ≤ n) :
    ∃ N M : Matroid (Option (Fin (2 * n))), IsUniform N n (2 * n) ∧ IsElemProj M N ∧ M ≠ N := by
  have hcode : HitCode n n ∅ := ⟨by simp, by simp, fun X S _ hX _ => by omega⟩
  obtain ⟨B₀, -, hB₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * n)))) (n := n - 1)
    (by rw [card_univ, Fintype.card_fin]; omega)
  refine ⟨sparse hcode ＼ {none}, sparse hcode ／ {none}, sparse_delete hcode,
    ⟨sparse hcode, none, by rw [sparse_ground]; exact Set.mem_univ _, rfl, rfl⟩, fun he => ?_⟩
  refine sparse_contract hcode ⟨B₀, by omega, by simp⟩ ?_
  rw [he]
  exact (sparse_delete hcode).hasUniformMinor le_rfl

/-- `n ≤ k` never suffices. -/
theorem not_forces_of_le {n k : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) : ¬ Forces n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · intro hF
    obtain ⟨N, hN, hf, hc, _⟩ := hF Unit (Matroid.loopyOn {()} ＼ {()}) (Matroid.loopyOn {()} ／ {()})
      ⟨Set.toFinite _, by simp, fun I hI => by
        have : I = ∅ := by simpa using hI
        subst this
        simp⟩ ⟨_, (), by simp, rfl, rfl⟩
    have : N.E = ∅ := by
      have := hN.subset
      simpa using this
    rw [this, Set.ncard_empty] at hc
    omega
  · have hcode : HitCode n k ∅ := by
      refine ⟨by simp, by simp, fun X S _ hX _ => ?_⟩
      omega
    obtain ⟨B₀, -, hB₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * n)))) (n := n - 1)
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact not_forces_of_hitCode hcode ⟨B₀, by omega, by simp⟩

/-- **Lower bound.**  If `16 n³ (k⁴ + 1) ≤ C(2k, k)`, then some elementary projection of `U_{n,2n}`
has no `U_{k,2k}`-minor. -/
theorem not_forces {n k : ℕ} (hk : 1 ≤ k) (h : 16 * n ^ 3 * (k ^ 4 + 1) ≤ (2 * k).choose k) :
    ¬ Forces n k := by
  classical
  rcases le_or_gt n k with hn | hn
  · exact not_forces_of_le hk hn
  · obtain ⟨𝓑, hB⟩ := exists_hitCode (by omega) h
    refine not_forces_of_hitCode hB ?_
    -- two `(n-1)`-sets that differ by an exchange cannot both be in the code
    obtain ⟨W, -, hW⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * n)))) (n := n - 2)
      (by rw [card_univ, Fintype.card_fin]; omega)
    have : 1 < (Wᶜ).card := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp this
    rw [mem_compl] at hx hy
    by_contra hcon
    push Not at hcon
    have cx : (insert x W).card + 1 = n := by rw [card_insert_of_notMem hx]; omega
    have cy : (insert y W).card + 1 = n := by rw [card_insert_of_notMem hy]; omega
    have hne : insert x W ≠ insert y W := by
      intro he
      have : x ∈ insert y W := by rw [← he]; exact mem_insert_self _ _
      rcases mem_insert.mp this with h | h
      · exact hxy h
      · exact hx h
    have h1 := hB.2.1 _ (hcon _ cx) _ (hcon _ cy) hne
    have h2 : insert x W ∪ insert y W ⊆ insert x (insert y W) := by
      intro z hz
      simp only [mem_union, mem_insert] at hz ⊢
      tauto
    have h3 := card_le_card h2
    have h4 := card_insert_le x (insert y W)
    omega

lemma numeric {k : ℕ} (hk : 72 ≤ k) : 1024 * k ^ 2 * (k ^ 4 + 1) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 72 * (k + 1) ≤ 73 * k := by omega
    have h2 : 72 ^ 4 * ((k + 1) ^ 4 + 1) ≤ 73 ^ 4 * (k ^ 4 + 1) := by
      have := Nat.pow_le_pow_left h1 4
      rw [mul_pow, mul_pow] at this
      omega
    have h3 : 72 ^ 2 * (k + 1) ^ 2 ≤ 73 ^ 2 * k ^ 2 := by
      have := Nat.pow_le_pow_left h1 2
      rwa [mul_pow, mul_pow] at this
    have h4 := Nat.pow_le_pow_left h2 2
    rw [mul_pow, mul_pow] at h4
    have h5 := Nat.mul_le_mul h3 h4
    have h6 : 72 ^ 10 * (1024 * (k + 1) ^ 2 * ((k + 1) ^ 4 + 1) ^ 2) ≤
        72 ^ 10 * (2 ^ (k + 1)) := by
      calc 72 ^ 10 * (1024 * (k + 1) ^ 2 * ((k + 1) ^ 4 + 1) ^ 2)
          = 1024 * ((72 ^ 2 * (k + 1) ^ 2) * ((72 ^ 4) ^ 2 * ((k + 1) ^ 4 + 1) ^ 2)) := by ring
        _ ≤ 1024 * ((73 ^ 2 * k ^ 2) * ((73 ^ 4) ^ 2 * (k ^ 4 + 1) ^ 2)) :=
            Nat.mul_le_mul_left _ h5
        _ = 73 ^ 10 * (1024 * k ^ 2 * (k ^ 4 + 1) ^ 2) := by ring
        _ ≤ 73 ^ 10 * 2 ^ k := Nat.mul_le_mul_left _ ih
        _ ≤ (72 ^ 10 * 2) * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left h6 (by positivity)

/-- **Exponential lower bound.**  For `k ≥ 72`, no `n ≤ 2^{k/2}` suffices. -/
theorem not_forces_of_sq_le {n k : ℕ} (hk : 72 ≤ k) (hn : n ^ 2 ≤ 2 ^ k) : ¬ Forces n k := by
  apply not_forces (by omega)
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom k (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 := numeric hk
  have h3 : (16 * n ^ 3 * (k ^ 4 + 1) * (2 * k)) ^ 2 ≤ (4 ^ k) ^ 2 := by
    calc (16 * n ^ 3 * (k ^ 4 + 1) * (2 * k)) ^ 2
        = (n ^ 2) ^ 3 * (1024 * k ^ 2 * (k ^ 4 + 1) ^ 2) := by ring
      _ ≤ (2 ^ k) ^ 3 * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_left hn 3) h2
      _ = (4 ^ k) ^ 2 := by
          rw [← pow_mul, ← pow_mul, ← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          congr 1; ring
  have h4 : 16 * n ^ 3 * (k ^ 4 + 1) * (2 * k) ≤ 4 ^ k :=
    (Nat.pow_le_pow_iff_left (two_ne_zero)).mp h3
  have h5 : 16 * n ^ 3 * (k ^ 4 + 1) * (2 * k) ≤ (2 * k).choose k * (2 * k) := by
    rw [mul_comm ((2 * k).choose k)]; exact h4.trans h1
  exact Nat.le_of_mul_le_mul_right h5 (by omega)

/-- The least `n` for which Lemma 7.2 holds for `k`. -/
noncomputable def threshold (k : ℕ) : ℕ := sInf {n | Forces n k}

/-- **Main theorem.**  Let `n(k)` be the least `n` in Geelen's Lemma 7.2.  For `k ≥ 72`,
`2^{k/2} < n(k) ≤ C(2k-1, k) + k - 1 < 4^k`. -/
theorem threshold_bounds {k : ℕ} (hk : 72 ≤ k) :
    2 ^ k < threshold k ^ 2 ∧ threshold k ≤ (2 * k - 1).choose k + k - 1 ∧
      (2 * k - 1).choose k + k - 1 < 4 ^ k := by
  have hc : 2 * k - 1 ≤ (2 * k - 1).choose k := by
    have h1 : (2 * k - 1).choose 1 ≤ (2 * k - 1).choose ((2 * k - 1) / 2) :=
      Nat.choose_le_middle 1 _
    have h2 : (2 * k - 1) / 2 = k - 1 := by omega
    rw [h2, Nat.choose_one_right, ← Nat.choose_symm_of_eq_add (n := 2 * k - 1) (a := k) (b := k - 1)
      (by omega)] at h1
    exact h1
  have hup : Forces ((2 * k - 1).choose k + k - 1) k :=
    forces (by omega) (by omega) le_rfl
  refine ⟨?_, Nat.sInf_le hup, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact not_forces_of_sq_le hk hcon (Nat.sInf_mem (s := {n | Forces n k}) ⟨_, hup⟩)
  · have h1 : (2 * k - 1).choose k ≤ 2 ^ (2 * k - 1) := Nat.choose_le_two_pow _ _
    have h2 : (4 : ℕ) ^ k = 2 * 2 ^ (2 * k - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
      congr 1; omega
    have h3 : 2 * k - 1 < 2 ^ (2 * k - 1) := Nat.lt_two_pow_self
    omega

/-- The upper bound holds for every `k ≥ 2`, and for every `n` above it. -/
theorem threshold_le {k : ℕ} (hk : 2 ≤ k) : threshold k ≤ (2 * k - 1).choose k + k - 1 := by
  apply Nat.sInf_le
  refine forces (by omega) ?_ le_rfl
  have : k + 1 ≤ (2 * k - 1).choose k + 1 := by
    have h1 : (2 * k - 1).choose 1 ≤ (2 * k - 1).choose ((2 * k - 1) / 2) :=
      Nat.choose_le_middle 1 _
    have h2 : (2 * k - 1) / 2 = k - 1 := by omega
    rw [h2, Nat.choose_one_right, ← Nat.choose_symm_of_eq_add (n := 2 * k - 1) (a := k) (b := k - 1)
      (by omega)] at h1
    omega
  omega

/-- `n(1) = 2`. -/
theorem threshold_one : threshold 1 = 2 := by
  have h2 : Forces 2 1 := forces le_rfl le_rfl (by decide)
  refine le_antisymm (Nat.sInf_le h2 : threshold 1 ≤ 2) ?_
  by_contra hcon
  push Not at hcon
  exact not_forces_of_le le_rfl (by omega : threshold 1 ≤ 1)
    (Nat.sInf_mem (s := {n | Forces n 1}) ⟨2, h2⟩)

/-- `U_{3,6}` has an elementary projection without `U_{2,4}`-minor (three parallel pairs). -/
theorem not_forces_three_two : ¬ Forces 3 2 := by
  have hcode : HitCode 3 2 ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin (2 * 3)))) := by
    refine ⟨by decide, by decide, ?_⟩
    intro X S _ hX hS
    have : X = ∅ := card_eq_zero.mp (by omega)
    subst this
    revert S
    decide
  exact not_forces_of_hitCode hcode ⟨{0, 2}, by decide, by decide⟩

/-- `n(2) = 4`: the upper bound is sharp for `k = 2`. -/
theorem threshold_two : threshold 2 = 4 := by
  have h4 : Forces 4 2 := forces (by norm_num) (by norm_num) (by decide)
  refine le_antisymm (Nat.sInf_le h4 : threshold 2 ≤ 4) ?_
  by_contra hcon
  push Not at hcon
  have hm := Nat.sInf_mem (s := {n | Forces n 2}) ⟨4, h4⟩
  have hm : Forces (threshold 2) 2 := hm
  rcases Nat.lt_or_ge (threshold 2) 3 with h | h
  · exact not_forces_of_le (by norm_num) (by omega) hm
  · have : threshold 2 = 3 := by omega
    rw [this] at hm
    exact not_forces_three_two hm

end matroid

end ElemProj
