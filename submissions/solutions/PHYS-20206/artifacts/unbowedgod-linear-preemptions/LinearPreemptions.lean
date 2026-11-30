import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Linearly many preemptions are necessary for `P2 | pmtn, in-tree, r_j, p_j = 1 | ∑ C_j`

Source: B. Chen, E. Coffman, D. Dereniowski, W. Kubiak, *Normal-form preemption sequences for
an open problem in scheduling theory*, J. Sched. 19 (2016) 701-728,
doi:10.1007/s10951-015-0446-9.

The paper states that `2n - 1` preemptions always suffice for `n` jobs and that `Ω(log n)` are
sometimes necessary. This file proves that `n / 4` are sometimes necessary, which improves the stated
lower bound to a linear one. The instances are `k` time-separated copies of the paper's job set `A_0`.
-/

open MeasureTheory Set

namespace LinearPreemptions

/-! ## The scheduling problem -/

/-- An instance: unit execution time jobs with integer release dates and precedence arcs
(`prec a b` is an arc `a → b`: job `b` cannot start before `a` is finished). -/
structure Instance (J : Type) where
  release : J → ℕ
  prec : J → J → Prop

/-- In-tree precedence constraints: no directed cycle, and every job has at most one
immediate successor. -/
def Instance.InTree {J : Type} (I : Instance J) : Prop :=
  (∀ a, ¬ Relation.TransGen I.prec a a) ∧ ∀ a b c, I.prec a b → I.prec a c → b = c

/-- One uninterrupted piece of a job: it runs on `machine` from `lo` to `hi`. -/
structure Piece where
  machine : Fin 2
  lo : ℝ
  hi : ℝ

/-- A feasible preemptive schedule on two identical machines. -/
structure Schedule {J : Type} (I : Instance J) where
  /-- the pieces of each job, in chronological order -/
  pieces : J → List Piece
  pos : ∀ j, ∀ p ∈ pieces j, p.lo < p.hi
  /-- pieces of the same job are ordered in time and never overlap -/
  ordered : ∀ j, (pieces j).Pairwise fun p q => p.hi ≤ q.lo
  /-- every job has unit length -/
  work : ∀ j, ((pieces j).map fun p => p.hi - p.lo).sum = 1
  /-- no job runs before its release date -/
  release : ∀ j, ∀ p ∈ pieces j, (I.release j : ℝ) ≤ p.lo
  /-- a machine processes at most one job at a time -/
  machine : ∀ i j, i ≠ j → ∀ p ∈ pieces i, ∀ q ∈ pieces j,
    p.machine = q.machine → p.hi ≤ q.lo ∨ q.hi ≤ p.lo
  /-- precedence constraints -/
  precedence : ∀ i j, I.prec i j → ∀ p ∈ pieces i, ∀ q ∈ pieces j, p.hi ≤ q.lo

/-- Latest end of a piece in the list (`0` for the empty list). -/
noncomputable def lastEnd (l : List Piece) : ℝ := (l.map Piece.hi).foldr max 0

open Classical in
/-- Number of interruptions: consecutive pieces separated by a strictly positive time gap.
A change of machine without a time gap is not counted. -/
noncomputable def gaps : List Piece → ℕ
  | [] => 0
  | [_] => 0
  | p :: q :: l => (if p.hi < q.lo then 1 else 0) + gaps (q :: l)

namespace Schedule

variable {J : Type} {I : Instance J}

/-- Completion time of a job. -/
noncomputable def completion (S : Schedule I) (j : J) : ℝ := lastEnd (S.pieces j)

/-- Number of preemptions of a job. -/
noncomputable def jobPreemptions (S : Schedule I) (j : J) : ℕ := gaps (S.pieces j)

/-- Total completion time. -/
noncomputable def cost [Fintype J] (S : Schedule I) : ℝ := ∑ j, S.completion j

/-- Total number of preemptions. -/
noncomputable def preemptions [Fintype J] (S : Schedule I) : ℕ := ∑ j, S.jobPreemptions j

/-- Optimality for the total completion time among all feasible schedules. -/
def Optimal [Fintype J] (S : Schedule I) : Prop := ∀ T : Schedule I, S.cost ≤ T.cost

end Schedule

/-! ## Pieces and measure -/

/-- Time points at which some piece of the list runs. -/
def support (l : List Piece) : Set ℝ := {t | ∃ p ∈ l, t ∈ Ioc p.lo p.hi}

/-- Time points at which some piece of the list runs on machine `m`. -/
def onMachine (l : List Piece) (m : Fin 2) : Set ℝ :=
  {t | ∃ p ∈ l, p.machine = m ∧ t ∈ Ioc p.lo p.hi}

lemma support_cons (p : Piece) (l : List Piece) :
    support (p :: l) = Ioc p.lo p.hi ∪ support l := by
  ext t; simp [support]

lemma support_nil : support [] = ∅ := by ext t; simp [support]

lemma support_eq (l : List Piece) : support l = onMachine l 0 ∪ onMachine l 1 := by
  ext t
  constructor
  · rintro ⟨p, hp, ht⟩
    have hm : p.machine = 0 ∨ p.machine = 1 := by omega
    rcases hm with hm | hm
    · exact Or.inl ⟨p, hp, hm, ht⟩
    · exact Or.inr ⟨p, hp, hm, ht⟩
  · rintro (⟨p, hp, -, ht⟩ | ⟨p, hp, -, ht⟩) <;> exact ⟨p, hp, ht⟩

lemma onMachine_eq (l : List Piece) (m : Fin 2) :
    onMachine l m = ⋃ p ∈ {p | p ∈ l}, (if p.machine = m then Ioc p.lo p.hi else ∅) := by
  ext t
  simp only [onMachine, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hp, hm, ht⟩
    exact ⟨p, hp, by simpa [hm] using ht⟩
  · rintro ⟨p, hp, ht⟩
    by_cases hm : p.machine = m
    · exact ⟨p, hp, hm, by simpa [hm] using ht⟩
    · simp [hm] at ht

lemma measurable_onMachine (l : List Piece) (m : Fin 2) : MeasurableSet (onMachine l m) := by
  rw [onMachine_eq]
  refine MeasurableSet.biUnion (List.finite_toSet l).countable fun p _ => ?_
  split_ifs
  · exact measurableSet_Ioc
  · exact MeasurableSet.empty

lemma measurable_support (l : List Piece) : MeasurableSet (support l) := by
  rw [support_eq]; exact (measurable_onMachine l 0).union (measurable_onMachine l 1)

lemma support_finite (l : List Piece) : volume (support l) ≠ ⊤ := by
  induction l with
  | nil => simp [support_nil]
  | cons p l ih =>
    rw [support_cons]
    exact (measure_union_lt_top measure_Ioc_lt_top (lt_top_iff_ne_top.2 ih)).ne

lemma volume_support (l : List Piece) (hpos : ∀ p ∈ l, p.lo < p.hi)
    (hord : l.Pairwise fun p q => p.hi ≤ q.lo) :
    volume.real (support l) = (l.map fun p => p.hi - p.lo).sum := by
  induction l with
  | nil => simp [support_nil]
  | cons p l ih =>
    rw [List.pairwise_cons] at hord
    have hd : Disjoint (Ioc p.lo p.hi) (support l) := by
      rw [Set.disjoint_left]
      rintro t ht ⟨q, hq, hqt⟩
      have := hord.1 q hq
      exact absurd (hqt.1) (not_lt.2 (ht.2.trans this))
    rw [support_cons, measureReal_union hd (measurable_support l) (by simp) (support_finite l),
      ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) hord.2,
      Real.volume_real_Ioc_of_le (hpos p List.mem_cons_self).le]
    simp

lemma le_lastEnd {l : List Piece} {p : Piece} (hp : p ∈ l) : p.hi ≤ lastEnd l := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rcases List.mem_cons.1 hp with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma lastEnd_le {l : List Piece} {x : ℝ} (h0 : 0 ≤ x) (h : ∀ p ∈ l, p.hi ≤ x) :
    lastEnd l ≤ x := by
  induction l with
  | nil => simpa [lastEnd] using h0
  | cons q l ih =>
    exact max_le (h q List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- A job without a time gap occupies a single interval. -/
lemma support_of_gaps_eq_zero (l : List Piece) : ∀ (p : Piece),
    (∀ q ∈ p :: l, q.lo < q.hi) → ((p :: l).Pairwise fun a b => a.hi ≤ b.lo) →
    gaps (p :: l) = 0 →
    ∃ c, p.lo < c ∧ support (p :: l) = Ioc p.lo c ∧ ∀ q ∈ p :: l, q.hi ≤ c := by
  induction l with
  | nil =>
    intro p hpos _ _
    refine ⟨p.hi, hpos p List.mem_cons_self, ?_, by simp⟩
    rw [support_cons, support_nil, union_empty]
  | cons q l ih =>
    intro p hpos hord hg
    have hpq : p.hi ≤ q.lo := (List.pairwise_cons.1 hord).1 q List.mem_cons_self
    have hp := hpos p List.mem_cons_self
    simp only [gaps] at hg
    have hnot : ¬ p.hi < q.lo := by
      intro h; simp [h] at hg
    have heq : p.hi = q.lo := le_antisymm hpq (not_lt.1 hnot)
    obtain ⟨c, hc, hs, hall⟩ := ih q (fun r hr => hpos r (List.mem_cons_of_mem _ hr))
      (List.pairwise_cons.1 hord).2 (by omega)
    refine ⟨c, ?_, ?_, ?_⟩
    · linarith
    · rw [support_cons, hs, ← heq]
      exact Ioc_union_Ioc_eq_Ioc hp.le (by linarith)
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | h
      · linarith
      · exact hall r h

/-! ## Work done by a job in a time window -/

namespace Schedule

variable {J : Type} {I : Instance J} (S : Schedule I)

/-- Amount of job `j` processed during `(u, v]`. -/
noncomputable def amount (j : J) (u v : ℝ) : ℝ := volume.real (support (S.pieces j) ∩ Ioc u v)

lemma pieces_ne_nil (j : J) : S.pieces j ≠ [] := by
  intro h; have := S.work j; simp [h] at this

lemma support_subset (j : J) :
    support (S.pieces j) ⊆ Ioc (I.release j : ℝ) (S.completion j) := by
  rintro t ⟨p, hp, ht⟩
  exact ⟨(S.release j p hp).trans_lt ht.1, ht.2.trans (le_lastEnd hp)⟩

lemma amount_eq_one {j : J} {u v : ℝ} (h : support (S.pieces j) ⊆ Ioc u v) :
    S.amount j u v = 1 := by
  rw [amount, inter_eq_left.2 h, volume_support _ (S.pos j) (S.ordered j), S.work j]

lemma amount_le (j : J) {u v : ℝ} (h : u ≤ v) : S.amount j u v ≤ v - u := by
  rw [← Real.volume_real_Ioc_of_le h]
  exact measureReal_mono inter_subset_right (by simp)

lemma amount_add (j : J) {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    S.amount j u w = S.amount j u v + S.amount j v w := by
  have hd : Disjoint (support (S.pieces j) ∩ Ioc u v) (support (S.pieces j) ∩ Ioc v w) := by
    rw [Set.disjoint_left]
    rintro t ⟨-, h1⟩ ⟨-, h2⟩
    exact absurd h2.1 (not_lt.2 h1.2)
  have hfin : ∀ a b : ℝ, volume (support (S.pieces j) ∩ Ioc a b) ≠ ⊤ := fun a b =>
    ne_top_of_le_ne_top (support_finite (S.pieces j)) (measure_mono inter_subset_left)
  rw [amount, amount, amount, ← measureReal_union hd
    ((measurable_support _).inter measurableSet_Ioc) (hfin _ _) (hfin _ _),
    ← inter_union_distrib_left, Ioc_union_Ioc_eq_Ioc huv hvw]

/-- Three different jobs receive at most twice the length of a time window. -/
lemma capacity {x y z : J} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {u v : ℝ} (h : u ≤ v) :
    S.amount x u v + S.amount y u v + S.amount z u v ≤ 2 * (v - u) := by
  let E : J → Fin 2 → Set ℝ := fun j m => onMachine (S.pieces j) m ∩ Ioc u v
  have hmeas : ∀ j m, MeasurableSet (E j m) := fun j m =>
    (measurable_onMachine _ _).inter measurableSet_Ioc
  have hfin : ∀ j m, volume (E j m) ≠ ⊤ := fun j m =>
    ne_top_of_le_ne_top (measure_Ioc_lt_top (a := u) (b := v)).ne (measure_mono inter_subset_right)
  have hdisj : ∀ i j m, i ≠ j → Disjoint (E i m) (E j m) := by
    intro i j m hij
    rw [Set.disjoint_left]
    rintro t ⟨⟨p, hp, hpm, hpt⟩, -⟩ ⟨⟨q, hq, hqm, hqt⟩, -⟩
    rcases S.machine i j hij p hp q hq (hpm.trans hqm.symm) with h | h
    · exact absurd hqt.1 (not_lt.2 (hpt.2.trans h))
    · exact absurd hpt.1 (not_lt.2 (hqt.2.trans h))
  have hone : ∀ m, volume.real (E x m) + volume.real (E y m) + volume.real (E z m) ≤ v - u := by
    intro m
    have hd : Disjoint (E x m ∪ E y m) (E z m) :=
      (hdisj x z m hxz).union_left (hdisj y z m hyz)
    rw [← measureReal_union (hdisj x y m hxy) (hmeas y m) (hfin _ _) (hfin _ _),
      ← measureReal_union hd (hmeas z m) (measure_union_ne_top (hfin _ _) (hfin _ _)) (hfin _ _),
      ← Real.volume_real_Ioc_of_le h]
    refine measureReal_mono ?_ (by simp)
    exact union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have htwo : ∀ j, S.amount j u v ≤ volume.real (E j 0) + volume.real (E j 1) := by
    intro j
    rw [amount, support_eq, union_inter_distrib_right]
    exact measureReal_union_le _ _
  have h0 := hone 0
  have h1 := hone 1
  have hx := htwo x
  have hy := htwo y
  have hz := htwo z
  linarith

lemma completion_ge (j : J) : (I.release j : ℝ) + 1 ≤ S.completion j := by
  have hsub := S.support_subset j
  have h1 := S.amount_eq_one hsub
  by_cases h : (I.release j : ℝ) ≤ S.completion j
  · have := S.amount_le j h; linarith
  · have hemp : Ioc (I.release j : ℝ) (S.completion j) = ∅ := Ioc_eq_empty (by linarith)
    rw [amount, hemp, inter_empty, measureReal_empty] at h1
    norm_num at h1

lemma completion_prec {i j : J} (h : I.prec i j) : S.completion i + 1 ≤ S.completion j := by
  have hsub : support (S.pieces j) ⊆ Ioc (S.completion i) (S.completion j) := by
    rintro t ⟨q, hq, ht⟩
    refine ⟨lt_of_le_of_lt ?_ ht.1, ht.2.trans (le_lastEnd hq)⟩
    exact lastEnd_le ((Nat.cast_nonneg _).trans (S.release j q hq))
      fun p hp => S.precedence i j h p hp q hq
  have h1 := S.amount_eq_one hsub
  by_cases h : S.completion i ≤ S.completion j
  · have := S.amount_le j h; linarith
  · have hemp : Ioc (S.completion i) (S.completion j) = ∅ := Ioc_eq_empty (by linarith)
    rw [amount, hemp, inter_empty, measureReal_empty] at h1
    norm_num at h1

/-- A job that is never interrupted occupies the unit interval before its completion. -/
lemma support_of_not_preempted {j : J} (h : S.jobPreemptions j = 0) :
    support (S.pieces j) = Ioc (S.completion j - 1) (S.completion j) := by
  obtain ⟨p, l, hl⟩ := List.exists_cons_of_ne_nil (S.pieces_ne_nil j)
  have hpos := S.pos j
  have hord := S.ordered j
  have hrel := S.release j
  have hvol := volume_support _ hpos hord
  rw [S.work j] at hvol
  unfold jobPreemptions at h
  rw [hl] at hpos hord h hvol hrel
  obtain ⟨c, hc, hs, hall⟩ := support_of_gaps_eq_zero l p hpos hord h
  have hlo : (0 : ℝ) ≤ p.lo := (Nat.cast_nonneg _).trans (hrel p List.mem_cons_self)
  have hcC : S.completion j = c := by
    apply le_antisymm
    · unfold completion; rw [hl]; exact lastEnd_le (by linarith) hall
    · have hmem : c ∈ support (S.pieces j) := by rw [hl, hs]; exact ⟨hc, le_rfl⟩
      exact (S.support_subset j hmem).2
  rw [hs, Real.volume_real_Ioc_of_le hc.le] at hvol
  rw [hl, hs, hcC]
  congr 1
  linarith

/-! ## One block: three jobs released together and a common successor -/

section Block

variable {x y z w : J} {r : ℝ}

lemma sorted_bound (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (I.release x : ℝ) = r) (hy : (I.release y : ℝ) = r) (hz : (I.release z : ℝ) = r)
    (h1 : S.completion x ≤ S.completion y) (h2 : S.completion y ≤ S.completion z) :
    2 * r + 3 ≤ S.completion y + S.completion z := by
  have hry : r + 1 ≤ S.completion y := hy ▸ S.completion_ge y
  have ax : S.amount x r (S.completion y) = 1 :=
    S.amount_eq_one ((S.support_subset x).trans (hx ▸ Ioc_subset_Ioc_right h1))
  have ay : S.amount y r (S.completion y) = 1 :=
    S.amount_eq_one (hy ▸ S.support_subset y)
  have az : S.amount z r (S.completion z) = 1 :=
    S.amount_eq_one (hz ▸ S.support_subset z)
  rw [S.amount_add z (by linarith : r ≤ S.completion y) h2] at az
  have hc := S.capacity hxy hxz hyz (by linarith : r ≤ S.completion y)
  have hl := S.amount_le z h2
  linarith

lemma sorted_bound_nonpreemptive (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (I.release x : ℝ) = r)
    (h1 : S.completion x ≤ S.completion y) (h2 : S.completion y ≤ S.completion z)
    (px : S.jobPreemptions x = 0) (py : S.jobPreemptions y = 0) (pz : S.jobPreemptions z = 0) :
    r + 2 ≤ S.completion z := by
  by_contra hlt
  have hrx : r + 1 ≤ S.completion x := hx ▸ S.completion_ge x
  have huv : S.completion z - 1 < S.completion x := by linarith
  have key : ∀ j, S.jobPreemptions j = 0 → S.completion x ≤ S.completion j →
      S.completion j ≤ S.completion z →
      S.amount j (S.completion z - 1) (S.completion x) =
        S.completion x - (S.completion z - 1) := by
    intro j hj hvj hjz
    rw [amount, S.support_of_not_preempted hj, inter_eq_right.2
      (Ioc_subset_Ioc (by linarith) hvj), Real.volume_real_Ioc_of_le huv.le]
  have hc := S.capacity hxy hxz hyz huv.le
  rw [key x px le_rfl (h1.trans h2), key y py h1 h2, key z pz (h1.trans h2) le_rfl] at hc
  linarith

lemma block_bound_sorted (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (I.release x : ℝ) = r) (hy : (I.release y : ℝ) = r) (hz : (I.release z : ℝ) = r)
    (hzw : I.prec z w)
    (h1 : S.completion x ≤ S.completion y) (h2 : S.completion y ≤ S.completion z) :
    4 * r + 13 / 2 ≤
      S.completion x + S.completion y + S.completion z + S.completion w ∧
    (S.jobPreemptions x = 0 → S.jobPreemptions y = 0 → S.jobPreemptions z = 0 →
      4 * r + 7 ≤ S.completion x + S.completion y + S.completion z + S.completion w) := by
  have hrx : r + 1 ≤ S.completion x := hx ▸ S.completion_ge x
  have hry : r + 1 ≤ S.completion y := hy ▸ S.completion_ge y
  have hw := S.completion_prec hzw
  have hb := S.sorted_bound hxy hxz hyz hx hy hz h1 h2
  refine ⟨by linarith, fun px py pz => ?_⟩
  have := S.sorted_bound_nonpreemptive hxy hxz hyz hx h1 h2 px py pz
  linarith

lemma block_bound (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (I.release x : ℝ) = r) (hy : (I.release y : ℝ) = r) (hz : (I.release z : ℝ) = r)
    (hxw : I.prec x w) (hyw : I.prec y w) (hzw : I.prec z w) :
    4 * r + 13 / 2 ≤
      S.completion x + S.completion y + S.completion z + S.completion w ∧
    (S.jobPreemptions x = 0 → S.jobPreemptions y = 0 → S.jobPreemptions z = 0 →
      4 * r + 7 ≤ S.completion x + S.completion y + S.completion z + S.completion w) := by
  rcases le_total (S.completion x) (S.completion y) with a | a
  · rcases le_total (S.completion y) (S.completion z) with b | b
    · exact S.block_bound_sorted hxy hxz hyz hx hy hz hzw a b
    · rcases le_total (S.completion x) (S.completion z) with c | c
      · have h := S.block_bound_sorted hxz hxy hyz.symm hx hz hy hyw c b
        exact ⟨by linarith [h.1], fun p q s => by linarith [h.2 p s q]⟩
      · have h := S.block_bound_sorted hxz.symm hyz.symm hxy hz hx hy hyw c a
        exact ⟨by linarith [h.1], fun p q s => by linarith [h.2 s p q]⟩
  · rcases le_total (S.completion x) (S.completion z) with c | c
    · have h := S.block_bound_sorted hxy.symm hyz hxz hy hx hz hzw a c
      exact ⟨by linarith [h.1], fun p q s => by linarith [h.2 q p s]⟩
    · rcases le_total (S.completion y) (S.completion z) with b | b
      · have h := S.block_bound_sorted hyz hxy.symm hxz.symm hy hz hx hxw b c
        exact ⟨by linarith [h.1], fun p q s => by linarith [h.2 q s p]⟩
      · have h := S.block_bound_sorted hyz.symm hxz.symm hxy.symm hz hy hx hxw b a
        exact ⟨by linarith [h.1], fun p q s => by linarith [h.2 s q p]⟩

end Block

end Schedule

/-! ## The instances -/

/-- `k` blocks. Block `b` is released at time `3 b`; its jobs `0, 1, 2` precede its job `3`. -/
def blocks (k : ℕ) : Instance (Fin k × Fin 4) where
  release j := 3 * j.1
  prec i j := i.1 = j.1 ∧ i.2 ≠ 3 ∧ j.2 = 3

lemma blocks_inTree (k : ℕ) : (blocks k).InTree := by
  refine ⟨fun a h => ?_, ?_⟩
  · obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.1 h
    obtain ⟨e, -, he⟩ := Relation.TransGen.tail'_iff.1 h
    exact hd.2.1 he.2.2
  · rintro a b c ⟨h1, -, h2⟩ ⟨h3, -, h4⟩
    exact Prod.ext (h1.symm.trans h3) (h2.trans h4.symm)

/-- The pieces used in a block released at `r` (wrap-around rule, then the successor). -/
noncomputable def blockPieces (r : ℝ) : Fin 4 → List Piece
  | 0 => [⟨0, r, r + 1⟩]
  | 1 => [⟨1, r, r + 1 / 2⟩, ⟨0, r + 1, r + 3 / 2⟩]
  | 2 => [⟨1, r + 1 / 2, r + 3 / 2⟩]
  | 3 => [⟨0, r + 3 / 2, r + 5 / 2⟩]

lemma blockPieces_range (r : ℝ) (i : Fin 4) :
    ∀ p ∈ blockPieces r i, r ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ r + 5 / 2 := by
  fin_cases i <;> intro p hp <;>
    simp only [blockPieces, List.mem_cons, List.not_mem_nil, or_false] at hp
  · subst hp; refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · rcases hp with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · subst hp; refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · subst hp; refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> linarith

lemma blockPieces_machine (r : ℝ) (i j : Fin 4) (hij : i ≠ j) :
    ∀ p ∈ blockPieces r i, ∀ q ∈ blockPieces r j,
      p.machine = q.machine → p.hi ≤ q.lo ∨ q.hi ≤ p.lo := by
  intro p hp q hq hm
  fin_cases i <;> fin_cases j <;>
    simp only [blockPieces, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  all_goals first
    | exact absurd rfl hij
    | (rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> dsimp only at hm ⊢ <;>
        first
          | exact absurd hm (by decide)
          | (left; linarith)
          | (right; linarith))

/-- The optimal schedule: every block is processed separately. -/
noncomputable def witness (k : ℕ) : Schedule (blocks k) where
  pieces j := blockPieces (3 * ((j.1 : ℕ) : ℝ)) j.2
  pos j p hp := (blockPieces_range _ _ p hp).2.1
  ordered := by
    rintro ⟨b, i⟩
    fin_cases i <;> simp [blockPieces]
    linarith
  work := by
    rintro ⟨b, i⟩
    fin_cases i <;> simp [blockPieces] <;> ring
  release := by
    rintro ⟨b, i⟩ p hp
    have := (blockPieces_range _ _ p hp).1
    simpa [blocks] using this
  machine := by
    rintro ⟨b, i⟩ ⟨c, j⟩ hne p hp q hq hm
    have hp' := blockPieces_range _ _ p hp
    have hq' := blockPieces_range _ _ q hq
    dsimp only at hp hq hp' hq'
    rcases lt_trichotomy b c with h | h | h
    · left
      have : ((b : ℕ) : ℝ) + 1 ≤ ((c : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
      linarith [hp'.2.2, hq'.1]
    · subst h
      exact blockPieces_machine _ i j (fun h => hne (by rw [h])) p hp q hq hm
    · right
      have : ((c : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
      linarith [hp'.1, hq'.2.2]
  precedence := by
    rintro ⟨b, i⟩ ⟨c, j⟩ ⟨h1, h2, h3⟩ p hp q hq
    dsimp only at h1 h2 h3 hp hq
    subst h1 h3
    simp only [blockPieces, List.mem_singleton] at hq
    subst hq
    fin_cases i <;> simp only [blockPieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    · subst hp; dsimp only; linarith
    · rcases hp with rfl | rfl <;> dsimp only <;> linarith
    · subst hp; dsimp only; linarith
    · exact absurd rfl h2

lemma witness_completion (k : ℕ) (b : Fin k) :
    (witness k).completion (b, 0) = 3 * ((b : ℕ) : ℝ) + 1 ∧
    (witness k).completion (b, 1) = 3 * ((b : ℕ) : ℝ) + 3 / 2 ∧
    (witness k).completion (b, 2) = 3 * ((b : ℕ) : ℝ) + 3 / 2 ∧
    (witness k).completion (b, 3) = 3 * ((b : ℕ) : ℝ) + 5 / 2 := by
  have hr : (0 : ℝ) ≤ 3 * ((b : ℕ) : ℝ) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Schedule.completion, witness, blockPieces, lastEnd, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil]
  · exact max_eq_left (by linarith)
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 3 * ((b : ℕ) : ℝ) + 3 / 2)]
    exact max_eq_right (by linarith)
  · exact max_eq_left (by linarith)
  · exact max_eq_left (by linarith)

/-- Total completion time of the jobs of block `b`. -/
noncomputable def blockCost {k : ℕ} (S : Schedule (blocks k)) (b : Fin k) : ℝ :=
  S.completion (b, 0) + S.completion (b, 1) + S.completion (b, 2) + S.completion (b, 3)

lemma cost_eq {k : ℕ} (S : Schedule (blocks k)) : S.cost = ∑ b, blockCost S b := by
  simp only [Schedule.cost, Fintype.sum_prod_type, Fin.sum_univ_four, blockCost]

lemma blockCost_bound {k : ℕ} (S : Schedule (blocks k)) (b : Fin k) :
    4 * (3 * ((b : ℕ) : ℝ)) + 13 / 2 ≤ blockCost S b ∧
    (S.jobPreemptions (b, 0) = 0 → S.jobPreemptions (b, 1) = 0 → S.jobPreemptions (b, 2) = 0 →
      4 * (3 * ((b : ℕ) : ℝ)) + 7 ≤ blockCost S b) :=
  S.block_bound (x := (b, 0)) (y := (b, 1)) (z := (b, 2)) (w := (b, 3))
    (by simp) (by simp) (by simp)
    (by simp [blocks]) (by simp [blocks]) (by simp [blocks])
    ⟨rfl, by simp, rfl⟩ ⟨rfl, by simp, rfl⟩ ⟨rfl, by simp, rfl⟩

lemma witness_blockCost (k : ℕ) (b : Fin k) :
    blockCost (witness k) b = 4 * (3 * ((b : ℕ) : ℝ)) + 13 / 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := witness_completion k b
  rw [blockCost, h0, h1, h2, h3]; ring

lemma witness_optimal (k : ℕ) : (witness k).Optimal := by
  intro T
  rw [cost_eq, cost_eq]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [witness_blockCost]
  exact (blockCost_bound T b).1

lemma witness_preemptions (k : ℕ) : (witness k).preemptions = k := by
  have h : ∀ b : Fin k, (witness k).jobPreemptions (b, 0) + (witness k).jobPreemptions (b, 1) +
      (witness k).jobPreemptions (b, 2) + (witness k).jobPreemptions (b, 3) = 1 := by
    intro b
    simp only [Schedule.jobPreemptions, witness, blockPieces, gaps]
    norm_num
  rw [Schedule.preemptions, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, h]
  simp

/-- In every optimal schedule every block contains a preempted job. -/
lemma one_le_block_preemptions {k : ℕ} (S : Schedule (blocks k)) (hS : S.Optimal) (b : Fin k) :
    1 ≤ S.jobPreemptions (b, 0) + S.jobPreemptions (b, 1) + S.jobPreemptions (b, 2) +
      S.jobPreemptions (b, 3) := by
  by_contra hlt
  have hstrict : (witness k).cost < S.cost := by
    rw [cost_eq, cost_eq]
    refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
    · rw [witness_blockCost]; exact (blockCost_bound S c).1
    · rw [witness_blockCost]
      have := (blockCost_bound S b).2 (by omega) (by omega) (by omega)
      linarith
  exact absurd (hS (witness k)) (not_le.2 hstrict)

/-- **Main theorem.** For every `k` there is an in-tree instance of
`P2 | pmtn, in-tree, r_j, p_j = 1 | ∑ C_j` with exactly `4 k` jobs which has an optimal schedule
and in which every optimal schedule has at least `k` preemptions; `k` is attained. -/
theorem linear_preemptions_necessary (k : ℕ) :
    ∃ I : Instance (Fin k × Fin 4),
      Fintype.card (Fin k × Fin 4) = 4 * k ∧ I.InTree ∧
      (∃ S : Schedule I, S.Optimal ∧ S.preemptions = k) ∧
      ∀ S : Schedule I, S.Optimal → k ≤ S.preemptions := by
  refine ⟨blocks k, by simp [mul_comm], blocks_inTree k,
    ⟨witness k, witness_optimal k, witness_preemptions k⟩, fun S hS => ?_⟩
  rw [Schedule.preemptions, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  calc k = ∑ _b : Fin k, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun b _ => one_le_block_preemptions S hS b

lemma mul_add_lt_two_pow (C : ℕ) : C * (C + 7) + 8 ≤ 2 ^ (C + 5) := by
  induction C with
  | zero => norm_num
  | succ C ih =>
    have h : 2 ^ (C + 1 + 5) = 2 * 2 ^ (C + 5) := by ring
    rw [h]
    nlinarith

/-- **Corollary.** No multiple of `log n` preemptions suffices: for every constant `C` there is an
in-tree instance with `n` jobs which has an optimal schedule and in which every optimal schedule
has more than `C * log₂ n` preemptions. -/
theorem not_logarithmic (C : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (I : Instance J), I.InTree ∧ 0 < Fintype.card J ∧
      (∃ S : Schedule I, S.Optimal) ∧
      ∀ S : Schedule I, S.Optimal → C * Nat.log 2 (Fintype.card J) < S.preemptions := by
  obtain ⟨I, hcard, htree, ⟨S, hS, -⟩, hlow⟩ := linear_preemptions_necessary (2 ^ (C + 5))
  refine ⟨_, inferInstance, I, htree, by rw [hcard]; positivity, ⟨S, hS⟩, fun T hT => ?_⟩
  refine lt_of_lt_of_le ?_ (hlow T hT)
  have hlog : Nat.log 2 (4 * 2 ^ (C + 5)) = C + 7 := by
    have : 4 * 2 ^ (C + 5) = 2 ^ (C + 7) := by ring
    rw [this, Nat.log_pow (by norm_num)]
  rw [hcard, hlog]
  have := mul_add_lt_two_pow C
  omega

end LinearPreemptions
