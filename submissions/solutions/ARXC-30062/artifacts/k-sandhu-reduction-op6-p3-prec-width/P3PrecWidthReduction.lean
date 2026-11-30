import Mathlib

/-!
# Formal Reduction for Open Problem 6 of Mnich & van Bevern (arXiv:1709.01670v3, ARXC-30062)

Open Problem 6 (Section 3.2, line 1142 of `main.tex` in arXiv:1709.01670v3) asks:

> Is `P3 | prec, p_j = 1 | C_max` fixed-parameter tractable parameterized by the width `w`
> of the partial order induced by the precedence constraints?

We formalize four exact structural theorems for `Pm | prec, p_j = 1 | C_max` (instantiated at `m = 3`):
1. `schedule_iff_ideal_walk`: Exact equivalence between feasibility of makespan `≤ T` and
   reachability from `∅` to `Finset.univ` in `T` steps of the order-ideal (downset) transition
   graph `IdealStep m`, where each step adds an antichain of at most `m` minimal remaining jobs.
2. `card_ideals_le_chain_prod`: For any decomposition of the precedence poset into `w` chains
   `C : Fin w → Finset J` (guaranteed by Dilworth's theorem for width `w`), the chain-profile map
   `I ↦ (fun r => (I ∩ C r).card)` is injective on order ideals, giving the sharp XP state-space
   bound `|Ideals(J)| ≤ ∏ r, ((C r).card + 1)`.
3. `makespan_lower_bounds`: Any valid `m`-machine schedule of makespan `T` satisfies both the
   volume lower bound `|J| ≤ m * T` and the chain lower bound `|C| ≤ T` for every chain `C`.
4. `width_le_m_exact_makespan`: When every antichain has size `≤ m` (i.e., poset width `≤ m`,
   in particular `w ≤ 3` for `P3`), the longest-chain depth function yields a valid `m`-machine
   schedule whose makespan equals the maximum chain length (exact optimum).
-/

open scoped BigOperators Classical

namespace ARXC30062

section SchedulingModel

variable {J : Type*} [Fintype J] [DecidableEq J] [PartialOrder J]

/-- A valid `m`-machine unit-processing-time schedule with precedence constraints and makespan `≤ T`:
each job `j` is assigned an integer time slot `s j < T` such that `i < j → s i < s j` and at most
`m` jobs are scheduled at each time slot `t`. -/
structure ValidSchedule (J : Type*) [Fintype J] [DecidableEq J] [PartialOrder J] (m T : ℕ) where
  slot : J → ℕ
  slot_lt : ∀ j : J, slot j < T
  prec : ∀ i j : J, i < j → slot i < slot j
  cap : ∀ t : ℕ, (Finset.univ.filter (fun j : J => slot j = t)).card ≤ m

/-- An order ideal (downset) of `(J, ≤)`: closed downward under precedence. -/
def IsOrderIdeal (I : Finset J) : Prop :=
  ∀ ⦃x y : J⦄, y ∈ I → x ≤ y → x ∈ I

/-- One time-step transition in the `m`-machine order-ideal DAG: `I ⊆ I'`, both are order ideals,
at most `m` new jobs are completed (`(I' \ I).card ≤ m`), and all strict predecessors of any newly
scheduled job are already in `I` (equivalently, `I' \ I` is an antichain of minimal remaining jobs). -/
def IdealStep (m : ℕ) (I I' : Finset J) : Prop :=
  IsOrderIdeal I ∧ IsOrderIdeal I' ∧ I ⊆ I' ∧ (I' \ I).card ≤ m ∧
    ∀ ⦃x y : J⦄, y ∈ I' \ I → x < y → x ∈ I

/-- Reachability in exactly `T` steps of `IdealStep m`. -/
inductive IdealWalk (m : ℕ) : ℕ → Finset J → Finset J → Prop
  | zero (I : Finset J) (hI : IsOrderIdeal I) : IdealWalk m 0 I I
  | succ {T : ℕ} {I I' I'' : Finset J} :
      IdealStep m I I' → IdealWalk m T I' I'' → IdealWalk m (T + 1) I I''

lemma isOrderIdeal_empty : IsOrderIdeal (∅ : Finset J) := by
  intro x y hy; simp at hy

lemma isOrderIdeal_univ : IsOrderIdeal (Finset.univ : Finset J) := by
  intro x y _ _; exact Finset.mem_univ x

/-- Forward direction: any valid `m`-machine schedule of makespan `≤ T` induces a `T`-step walk
from `∅` to `Finset.univ` in the order-ideal transition graph. -/
lemma idealWalk_of_validSchedule {m T : ℕ} (S : ValidSchedule J m T) :
    IdealWalk m T (∅ : Finset J) (Finset.univ : Finset J) := by
  have hprefix_ideal : ∀ k : ℕ, IsOrderIdeal (Finset.univ.filter (fun j : J => S.slot j < k)) := by
    intro k x y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact hy
    · exact lt_trans (S.prec x y hlt) hy
  have hstep : ∀ k : ℕ,
      IdealStep m (Finset.univ.filter (fun j : J => S.slot j < k))
                  (Finset.univ.filter (fun j : J => S.slot j < k + 1)) := by
    intro k
    refine ⟨hprefix_ideal k, hprefix_ideal (k + 1), ?_, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    · have hsdiff :
          Finset.univ.filter (fun j : J => S.slot j < k + 1) \
            Finset.univ.filter (fun j : J => S.slot j < k) =
          Finset.univ.filter (fun j : J => S.slot j = k) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hsdiff]
      exact S.cap k
    · intro x y hy hxy
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hyk : S.slot y = k := by omega
      have hlt := S.prec x y hxy
      omega
  suffices hwalk : ∀ d k : ℕ, k + d = T →
      IdealWalk m d (Finset.univ.filter (fun j : J => S.slot j < k)) Finset.univ by
    have h0 := hwalk T 0 (zero_add T)
    have hempty : Finset.univ.filter (fun j : J => S.slot j < 0) = ∅ := by
      ext j; simp
    rwa [hempty] at h0
  intro d
  induction d with
  | zero =>
    intro k hk
    have huniv : Finset.univ.filter (fun j : J => S.slot j < k) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := S.slot_lt j
      omega
    rw [huniv]
    exact IdealWalk.zero Finset.univ isOrderIdeal_univ
  | succ d ih =>
    intro k hk
    exact IdealWalk.succ (hstep k) (ih (k + 1) (by omega))

/-- Backward direction: any `T`-step walk from `I₀` to `Finset.univ` in the order-ideal graph
induces a valid `m`-machine schedule of the remaining jobs `Finset.univ \ I₀` in slots `< T`. -/
lemma validSchedule_of_idealWalk_aux {m : ℕ} :
    ∀ {T : ℕ} {I I_end : Finset J}, IdealWalk m T I I_end → I_end = Finset.univ →
      ∃ slot : J → ℕ,
        (∀ j, j ∉ I → slot j < T) ∧
        (∀ i j, i ∉ I → j ∉ I → i < j → slot i < slot j) ∧
        (∀ t, (Finset.univ.filter (fun j => j ∉ I ∧ slot j = t)).card ≤ m)
  | 0, I, _, IdealWalk.zero _ _, h_end => by
    subst h_end
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro j hj; exact absurd (Finset.mem_univ j) hj
    · intro i _ hi; exact absurd (Finset.mem_univ i) hi
    · intro t
      have h0 : Finset.univ.filter (fun j : J => j ∉ (Finset.univ : Finset J) ∧ (0 : ℕ) = t) = ∅ := by
        ext j; simp
      rw [h0, Finset.card_empty]
      exact Nat.zero_le m
  | T + 1, I, _, IdealWalk.succ (I' := I') hstep hrest, h_end => by
    rcases hstep with ⟨hI, hI', hsub, hcard, hprec⟩
    obtain ⟨slot', hlt', hprec', hcap'⟩ := validSchedule_of_idealWalk_aux hrest h_end
    let slot : J → ℕ := fun j => if j ∈ I' then 0 else slot' j + 1
    refine ⟨slot, ?_, ?_, ?_⟩
    · intro j hjI
      by_cases hjI' : j ∈ I'
      · simp [slot, hjI']
      · simp only [slot, if_neg hjI']
        have := hlt' j hjI'
        omega
    · intro i j hiI hjI hij
      by_cases hiI' : i ∈ I'
      · by_cases hjI' : j ∈ I'
        · exfalso
          have hj_diff : j ∈ I' \ I := Finset.mem_sdiff.mpr ⟨hjI', hjI⟩
          exact hiI (hprec hj_diff hij)
        · simp only [slot, if_pos hiI', if_neg hjI']
          omega
      · have hjI' : j ∉ I' := fun hj_in => hiI' (hI' hj_in hij.le)
        simp only [slot, if_neg hiI', if_neg hjI']
        have := hprec' i j hiI' hjI' hij
        omega
    · intro t
      cases t with
      | zero =>
        have hsub_f : Finset.univ.filter (fun j : J => j ∉ I ∧ slot j = 0) ⊆ I' \ I := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjI' : j ∈ I' := by
            by_contra hnot
            simp only [slot, if_neg hnot] at hj
            omega
          exact Finset.mem_sdiff.mpr ⟨hjI', hj.1⟩
        exact le_trans (Finset.card_le_card hsub_f) hcard
      | succ t =>
        have hsub_f : Finset.univ.filter (fun j : J => j ∉ I ∧ slot j = t + 1) ⊆
            Finset.univ.filter (fun j : J => j ∉ I' ∧ slot' j = t) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hjI' : j ∉ I' := by
            intro hin
            simp only [slot, if_pos hin] at hj
            omega
          simp only [slot, if_neg hjI'] at hj
          exact ⟨hjI', by omega⟩
        exact le_trans (Finset.card_le_card hsub_f) (hcap' t)

/-- **Theorem 1 (Exact Order-Ideal DAG Reduction):**
`Pm | prec, p_j = 1 | C_max ≤ T` is feasible if and only if there is a `T`-step walk
from `∅` to `Finset.univ` in the `m`-machine order-ideal transition graph. -/
theorem schedule_iff_ideal_walk (m T : ℕ) :
    Nonempty (ValidSchedule J m T) ↔ IdealWalk m T (∅ : Finset J) (Finset.univ : Finset J) := by
  constructor
  · rintro ⟨S⟩
    exact idealWalk_of_validSchedule S
  · intro hwalk
    obtain ⟨slot, hlt, hprec, hcap⟩ := validSchedule_of_idealWalk_aux hwalk rfl
    refine ⟨⟨slot, fun j => hlt j (by simp), fun i j hij => hprec i j (by simp) (by simp) hij, ?_⟩⟩
    intro t
    simpa using hcap t

/-- **Theorem 2 (Chain-Profile State-Space Bound for Width `w`):**
Given a cover of `J` by `w` chains `C : Fin w → Finset J` (whose existence for poset width `w`
is Dilworth's theorem), the chain-profile map `I ↦ (fun r => (I ∩ C r).card)` is injective on
order ideals, bounding the number of order ideals by `∏ r, ((C r).card + 1)`. -/
theorem card_ideals_le_chain_prod {w : ℕ} (C : Fin w → Finset J)
    (hcover : ∀ j : J, ∃ r : Fin w, j ∈ C r)
    (hchain : ∀ r : Fin w, ∀ x ∈ C r, ∀ y ∈ C r, x ≤ y ∨ y ≤ x) :
    (Finset.univ.filter (fun I : Finset J => IsOrderIdeal I)).card ≤
      ∏ r : Fin w, ((C r).card + 1) := by
  let profile : Finset J → (r : Fin w) → Fin ((C r).card + 1) :=
    fun I r => ⟨(I ∩ C r).card, Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)⟩
  have hinj : Set.InjOn profile
      (Finset.univ.filter (fun I : Finset J => IsOrderIdeal I) : Set (Finset J)) := by
    intro I₁ hI₁ I₂ hI₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hI₁ hI₂
    -- First show that on any chain C r, two order ideals with equal intersection cardinality
    -- have equal intersections.
    have hinter_eq : ∀ r : Fin w, I₁ ∩ C r = I₂ ∩ C r := by
      intro r
      have hcard_eq : (I₁ ∩ C r).card = (I₂ ∩ C r).card := by
        have := congrFun heq r
        exact congrArg Fin.val this
      by_contra hne
      have hsub_or : I₁ ∩ C r ⊆ I₂ ∩ C r ∨ I₂ ∩ C r ⊆ I₁ ∩ C r := by
        by_contra hneither
        push Not at hneither
        obtain ⟨h12, h21⟩ := hneither
        rw [Finset.not_subset] at h12 h21
        obtain ⟨x, hx1, hx2⟩ := h12
        obtain ⟨y, hy2, hy1⟩ := h21
        rcases Finset.mem_inter.mp hx1 with ⟨hxI1, hxC⟩
        rcases Finset.mem_inter.mp hy2 with ⟨hyI2, hyC⟩
        rcases hchain r x hxC y hyC with hxy | hyx
        · exact hx2 (Finset.mem_inter.mpr ⟨hI₂ hyI2 hxy, hxC⟩)
        · exact hy1 (Finset.mem_inter.mpr ⟨hI₁ hxI1 hyx, hyC⟩)
      rcases hsub_or with hsub | hsub
      · exact hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
      · exact hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.le).symm
    ext j
    obtain ⟨r, hjr⟩ := hcover j
    have hmem := Finset.ext_iff.mp (hinter_eq r) j
    simp only [Finset.mem_inter, hjr, and_true] at hmem
    exact hmem
  have hle := Finset.card_le_card_of_injOn profile (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_pi, Fintype.card_fin] using hle

/-- **Theorem 3 (Volume and Chain Lower Bounds):**
Every valid `m`-machine schedule of makespan `≤ T` satisfies `|J| ≤ m * T` and `|C| ≤ T`
for every chain `C ⊆ J`. -/
theorem makespan_lower_bounds {m T : ℕ} (S : ValidSchedule J m T) :
    Fintype.card J ≤ m * T ∧
      ∀ C : Finset J, (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) → C.card ≤ T := by
  constructor
  · have hpart : (Finset.univ : Finset J) =
        (Finset.range T).biUnion (fun t => Finset.univ.filter (fun j : J => S.slot j = t)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨S.slot j, S.slot_lt j, rfl⟩
    calc Fintype.card J
        = (Finset.univ : Finset J).card := rfl
      _ = ((Finset.range T).biUnion (fun t => Finset.univ.filter (fun j : J => S.slot j = t))).card :=
          congrArg Finset.card hpart
      _ ≤ ∑ t ∈ Finset.range T, (Finset.univ.filter (fun j : J => S.slot j = t)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.range T, m := Finset.sum_le_sum (fun t _ => S.cap t)
      _ = m * T := by simp [mul_comm]
  · intro C hC
    have hinj : Set.InjOn S.slot (C : Set J) := by
      intro x hx y hy hxy
      rcases hC x hx y hy with hle | hle
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · exact absurd hxy (ne_of_lt (S.prec x y hlt))
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · exact absurd hxy.symm (ne_of_lt (S.prec y x hlt))
    have hmap : ∀ x ∈ C, S.slot x ∈ Finset.range T := fun x _ =>
      Finset.mem_range.mpr (S.slot_lt x)
    have hle := Finset.card_le_card_of_injOn S.slot hmap hinj
    simpa using hle

/-- Strict-predecessor depth of a job `j` (number of elements in a longest strict chain below `j`,
i.e., `0` for minimal elements and `max_{i < j} (depth i + 1)` otherwise). -/
noncomputable def jobDepth (j : J) : ℕ :=
  WellFounded.fix (Finite.wellFounded_of_trans_of_irrefl (· < ·))
    (fun x rec =>
      if h : (Finset.univ.filter (fun i : J => i < x)).Nonempty then
        ((Finset.univ.filter (fun i : J => i < x)).attach.image
          (fun ⟨i, hi⟩ => rec i (Finset.mem_filter.mp hi).2 + 1)).max'
          (by simpa using h)
      else 0) j

lemma jobDepth_eq (x : J) :
    jobDepth x =
      if h : (Finset.univ.filter (fun i : J => i < x)).Nonempty then
        ((Finset.univ.filter (fun i : J => i < x)).image (fun i => jobDepth i + 1)).max'
          (h.image _)
      else 0 := by
  unfold jobDepth
  rw [WellFounded.fix_eq]
  split_ifs with h
  · congr 1
    ext k
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
  · rfl

lemma jobDepth_strictMono {i j : J} (hij : i < j) : jobDepth i < jobDepth j := by
  rw [jobDepth_eq j]
  have hne : (Finset.univ.filter (fun x : J => x < j)).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩⟩
  rw [dif_pos hne]
  have hmem : jobDepth i + 1 ∈
      (Finset.univ.filter (fun x : J => x < j)).image (fun x => jobDepth x + 1) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, rfl⟩
  have hle := Finset.le_max' _ _ hmem
  omega

/-- Every job `j` belongs to a chain of length `jobDepth j + 1`. -/
lemma exists_chain_of_jobDepth (j : J) :
    ∃ C : Finset J, (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) ∧
      (∀ x ∈ C, x ≤ j) ∧ C.card = jobDepth j + 1 := by
  refine (Finite.wellFounded_of_trans_of_irrefl (r := (· < · : J → J → Prop))).induction
    (C := fun x => ∃ C : Finset J, (∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) ∧
      (∀ a ∈ C, a ≤ x) ∧ C.card = jobDepth x + 1) j ?_
  intro x ih
  rw [jobDepth_eq x]
  split_ifs with hne
  · set img := (Finset.univ.filter (fun i : J => i < x)).image (fun i => jobDepth i + 1)
    have hmax_mem : img.max' (hne.image _) ∈ img := Finset.max'_mem _ _
    rcases Finset.mem_image.mp hmax_mem with ⟨i, hi, hval⟩
    have hix : i < x := (Finset.mem_filter.mp hi).2
    obtain ⟨C, hCchain, hCle, hCcard⟩ := ih i hix
    have hx_not_C : x ∉ C := fun hxC => not_lt_of_ge (hCle x hxC) hix
    refine ⟨insert x C, ?_, ?_, ?_⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | haC
      · rcases Finset.mem_insert.mp hb with rfl | hbC
        · exact Or.inl le_rfl
        · exact Or.inr (le_trans (hCle b hbC) hix.le)
      · rcases Finset.mem_insert.mp hb with rfl | hbC
        · exact Or.inl (le_trans (hCle a haC) hix.le)
        · exact hCchain a haC b hbC
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haC
      · exact le_rfl
      · exact le_trans (hCle a haC) hix.le
    · rw [Finset.card_insert_of_notMem hx_not_C, hCcard, ← hval]
  · refine ⟨{x}, ?_, ?_, by simp⟩
    · intro a ha b hb
      simp only [Finset.mem_singleton] at ha hb
      subst ha; subst hb; exact Or.inl le_rfl
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha; exact le_rfl

/-- **Theorem 4 (Exact Optimality for Poset Width `≤ m`, including `w ≤ 3` on `P3`):**
If every antichain in `(J, ≤)` has cardinality at most `m`, then `jobDepth` defines a valid
`m`-machine schedule whose makespan `T*` is strictly optimal (attaining the maximum chain length). -/
theorem width_le_m_exact_makespan {m : ℕ}
    (hwidth : ∀ A : Finset J, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x < y) → A.card ≤ m) :
    ∃ T : ℕ, Nonempty (ValidSchedule J m T) ∧
      ∀ T' : ℕ, Nonempty (ValidSchedule J m T') → T ≤ T' := by
  by_cases hJ : (Finset.univ : Finset J).Nonempty
  · let T : ℕ := ((Finset.univ : Finset J).image (fun j => jobDepth j + 1)).max' (hJ.image _)
    have hS : ValidSchedule J m T := {
      slot := jobDepth
      slot_lt := fun j => by
        have hmem : jobDepth j + 1 ∈ (Finset.univ : Finset J).image (fun x => jobDepth x + 1) :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hle := Finset.le_max' _ _ hmem
        omega
      prec := fun _ _ hij => jobDepth_strictMono hij
      cap := fun t => by
        apply hwidth
        intro x hx y hy _ hlt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have := jobDepth_strictMono hlt
        omega
    }
    refine ⟨T, ⟨hS⟩, ?_⟩
    rintro T' ⟨S'⟩
    have hmax_mem : T ∈ (Finset.univ : Finset J).image (fun x => jobDepth x + 1) :=
      Finset.max'_mem _ _
    rcases Finset.mem_image.mp hmax_mem with ⟨j, _, hjT⟩
    obtain ⟨C, hCchain, _, hCcard⟩ := exists_chain_of_jobDepth j
    have hlb := (makespan_lower_bounds S').2 C hCchain
    omega
  · refine ⟨0, ⟨⟨fun _ => 0, ?_, ?_, ?_⟩⟩, fun T' _ => Nat.zero_le T'⟩
    · intro j; exact absurd ⟨j, Finset.mem_univ j⟩ hJ
    · intro i _ _; exact absurd ⟨i, Finset.mem_univ i⟩ hJ
    · intro t
      have hempty : (Finset.univ : Finset J) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      simp [hempty]

/-- Specialization of Theorem 1 to `m = 3` (`P3 | prec, p_j = 1 | C_max`, Open Problem 6). -/
theorem p3_schedule_iff_ideal_walk (T : ℕ) :
    Nonempty (ValidSchedule J 3 T) ↔ IdealWalk 3 T (∅ : Finset J) (Finset.univ : Finset J) :=
  schedule_iff_ideal_walk 3 T

end SchedulingModel

end ARXC30062
