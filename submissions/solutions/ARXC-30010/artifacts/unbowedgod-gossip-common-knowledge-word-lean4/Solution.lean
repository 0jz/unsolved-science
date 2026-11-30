import Lean

/-!
  Structural lemmas for Problem 3 of Apt and Wojtczak (arXiv:1907.09097v1).
  Ordered telephone calls are private, push-pull, and observed by their two
  endpoints with the shared post-call holding. The proof in SOLUTION.md uses
  the block-rotation theorem to obtain a uniform bound on component diameter.
-/
namespace Gossip

variable {Agent : Type} [DecidableEq Agent]

structure Call (Agent : Type) where
  caller : Agent
  callee : Agent
  distinct : caller ≠ callee

def Involves (c : Call Agent) (a : Agent) : Prop :=
  a = c.caller ∨ a = c.callee

instance (c : Call Agent) (a : Agent) : Decidable (Involves c a) :=
  inferInstanceAs (Decidable (a = c.caller ∨ a = c.callee))

abbrev State (Agent : Type) := Agent → Agent → Prop

def root : State Agent := fun a s => a = s

def update (s : State Agent) (c : Call Agent) : State Agent :=
  fun a secret =>
    if Involves c a then s c.caller secret ∨ s c.callee secret else s a secret

def run (s : State Agent) : List (Call Agent) → State Agent
  | [] => s
  | c :: tail => run (update s c) tail

def view (a : Agent) (s : State Agent) :
    List (Call Agent) → List (Call Agent × (Agent → Prop))
  | [] => []
  | c :: tail =>
    if Involves c a then (c, update s c a) :: view a (update s c) tail
    else view a (update s c) tail

def ObsEq (a : Agent) (u v : List (Call Agent)) : Prop :=
  view a root u = view a root v

def Mutual (a b : Agent) (c : Call Agent) : Prop :=
  Involves c a ∧ Involves c b

theorem update_involves (s : State Agent) (c : Call Agent) {a : Agent}
    (h : Involves c a) :
    update s c a = fun secret => s c.caller secret ∨ s c.callee secret := by
  funext secret
  simp [update, h]

theorem update_uninvolved (s : State Agent) (c : Call Agent) {a : Agent}
    (h : ¬ Involves c a) : update s c a = s a := by
  funext secret
  simp [update, h]

omit [DecidableEq Agent] in
theorem mutualEndpoints {a b : Agent} {c : Call Agent} (hab : a ≠ b)
    (hc : Mutual a b c) :
    (a = c.caller ∧ b = c.callee) ∨ (a = c.callee ∧ b = c.caller) := by
  rcases hc with ⟨ha, hb⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact (hab (ha.trans hb.symm)).elim

theorem update_eq_of_same (s : State Agent) (c : Call Agent)
    (hs : s c.caller = s c.callee) : update s c = s := by
  funext a secret
  by_cases ha : Involves c a
  · rw [show update s c a secret = (s c.caller secret ∨ s c.callee secret)
          by simp [update, ha], hs, or_self]
    rcases ha with he | he
    · rw [he, hs]
    · rw [he]
  · simp [update, ha]

theorem mutual_stationary {a b : Agent} {s : State Agent} {c : Call Agent}
    (hab : a ≠ b) (hs : s a = s b) (hc : Mutual a b c) : update s c = s := by
  apply update_eq_of_same
  rcases mutualEndpoints hab hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simpa only [ha, hb] using hs
  · simpa only [ha, hb] using hs.symm

theorem learn_monotone (s : State Agent) (h : List (Call Agent)) (a secret : Agent)
    (known : s a secret) : run s h a secret := by
  induction h generalizing s with
  | nil => exact known
  | cons c tail ih =>
    apply ih
    by_cases ha : Involves c a
    · simp only [update, ite_eq_left ha]
      rcases ha with h | h
      · exact Or.inl (h ▸ known)
      · exact Or.inr (h ▸ known)
    · simpa [update, ha] using known

theorem run_append (s : State Agent) (xs ys : List (Call Agent)) :
    run s (xs ++ ys) = run (run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons c tail ih => exact ih (update s c)

theorem view_append (a : Agent) (s : State Agent) (xs ys : List (Call Agent)) :
    view a s (xs ++ ys) = view a s xs ++ view a (run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons c tail ih =>
    by_cases h : Involves c a <;> simp [view, run, h, ih]

/-- A whole block of mutual calls is an identity as soon as the pair shares its holding. -/
theorem mutual_block_run {a b : Agent} (hab : a ≠ b) (s : State Agent)
    (hs : s a = s b) (block : List (Call Agent))
    (hm : ∀ c ∈ block, Mutual a b c) : run s block = s := by
  induction block with
  | nil => rfl
  | cons c tail ih =>
    rw [run, mutual_stationary hab hs (hm c (by simp))]
    exact ih (fun d hd => hm d (List.mem_cons_of_mem _ hd))

theorem mutual_block_view {a b : Agent} (hab : a ≠ b) {s t : State Agent}
    (hs : s a = s b) (ht : t a = t b) {observer : Agent}
    (heq : s observer = t observer) (block : List (Call Agent))
    (hm : ∀ c ∈ block, Mutual a b c) :
    view observer s block = view observer t block := by
  induction block with
  | nil => rfl
  | cons c tail ih =>
    have hc := hm c (by simp)
    have htail : ∀ d ∈ tail, Mutual a b d := fun d hd => hm d (List.mem_cons_of_mem _ hd)
    simp [view, mutual_stationary hab hs hc, mutual_stationary hab ht hc, heq, ih htail]

/-- The key move: an arbitrarily long stable shared block can cross a single
    nonmutual call in one private-view edge, with any surrounding history. -/
theorem rotate_mutual_block {a b observer : Agent} (hab : a ≠ b)
    (observer_mem : observer = a ∨ observer = b)
    (pre suffix block : List (Call Agent)) (x : Call Agent)
    (hidden : ¬ Involves x observer)
    (hs : run (root : State Agent) pre a = run root pre b)
    (ha : update (run root pre) x a = run root pre a)
    (hb : update (run root pre) x b = run root pre b)
    (hm : ∀ c ∈ block, Mutual a b c) :
    ObsEq observer (pre ++ ([x] ++ block) ++ suffix)
      (pre ++ (block ++ [x]) ++ suffix) ∧
    run (root : State Agent) (pre ++ ([x] ++ block) ++ suffix) =
      run root (pre ++ (block ++ [x]) ++ suffix) := by
  let s := run (root : State Agent) pre
  let t := update s x
  have ht : t a = t b := ha.trans (hs.trans hb.symm)
  have heq : t observer = s observer := by
    rcases observer_mem with h | h
    · simpa only [h] using ha
    · simpa only [h] using hb
  have rs : run s block = s := mutual_block_run hab s hs block hm
  have rt : run t block = t := mutual_block_run hab t ht block hm
  have hview := mutual_block_view hab ht hs heq block hm
  have runs : run s ([x] ++ block) = run s (block ++ [x]) := by
    simp only [run_append, rs]
    exact rt
  have views : view observer s ([x] ++ block) = view observer s (block ++ [x]) := by
    simpa [view_append, view, hidden, rs, t] using hview
  constructor
  · unfold ObsEq
    rw [List.append_assoc pre ([x] ++ block) suffix,
        List.append_assoc pre (block ++ [x]) suffix]
    rw [view_append observer root pre, view_append observer root pre]
    change view observer root pre ++ view observer s (([x] ++ block) ++ suffix) =
      view observer root pre ++ view observer s ((block ++ [x]) ++ suffix)
    rw [view_append observer s ([x] ++ block) suffix,
        view_append observer s (block ++ [x]) suffix, runs, views]
  · rw [List.append_assoc pre ([x] ++ block) suffix,
        List.append_assoc pre (block ++ [x]) suffix]
    rw [run_append root pre, run_append root pre]
    change run s (([x] ++ block) ++ suffix) = run s ((block ++ [x]) ++ suffix)
    rw [run_append s ([x] ++ block) suffix, run_append s (block ++ [x]) suffix, runs]

/-- If a subsequent mutual call displays the same holding, the pair did not
    learn any new secret in the intervening interval. -/
theorem constant_until_mutual {a b : Agent} {s : State Agent}
    (share : s a = s b) (mid : List (Call Agent)) (last : Call Agent)
    (hm : Mutual a b last)
    (same : update (run s mid) last a = s a) :
    run s mid a = s a ∧ run s mid b = s b := by
  have endShare : update (run s mid) last a = update (run s mid) last b := by
    rw [update_involves _ _ hm.1, update_involves _ _ hm.2]
  have sameB : update (run s mid) last b = s b :=
    endShare.symm.trans (same.trans share)
  have fixHolding (x : Agent) (ex : update (run s mid) last x = s x) :
      run s mid x = s x := by
    funext secret
    apply propext
    constructor
    · intro h
      have h' := learn_monotone (run s mid) [last] x secret h
      change update (run s mid) last x secret at h'
      simpa only [ex] using h'
    · exact learn_monotone s mid x secret
  exact ⟨fixHolding a same, fixHolding b sameB⟩

/-- Delete any batch of stationary calls invisible to a fixed observer. -/
inductive Erases (observer : Agent) :
    State Agent → List (Call Agent) → List (Call Agent) → Prop
  | nil (s) : Erases observer s [] []
  | keep {s c u v} : Erases observer (update s c) u v →
      Erases observer s (c :: u) (c :: v)
  | skip {s c u v} : (¬ Involves c observer) → update s c = s →
      Erases observer s u v → Erases observer s (c :: u) v

theorem Erases.preserves {o : Agent} {s : State Agent} {u v : List (Call Agent)}
    (erase : Erases o s u v) :
    run s u = run s v ∧ view o s u = view o s v := by
  induction erase with
  | nil => exact ⟨rfl, rfl⟩
  | @keep st c u v _ ih =>
    rcases ih with ⟨hr, hv⟩
    constructor
    · exact hr
    · by_cases h : Involves c o <;> simp [view, h, hv]
  | skip hidden stationary _ ih =>
    exact ⟨by simpa only [run, stationary] using ih.1,
      by simpa [view, hidden, stationary] using ih.2⟩

/-- The inductive equivalence generated by Definition 1 of the paper. -/
inductive PaperEq (a : Agent) : List (Call Agent) → List (Call Agent) → Prop
  | base : PaperEq a [] []
  | symm {u v} : PaperEq a u v → PaperEq a v u
  | trans {u v w} : PaperEq a u v → PaperEq a v w → PaperEq a u w
  | refl (u) : PaperEq a u u
  | hidden {u v c} : ¬ Involves c a → PaperEq a u v → PaperEq a (u ++ [c]) v
  | shared {u v c} : Involves c a →
      update (run root u) c a = update (run root v) c a →
      PaperEq a u v → PaperEq a (u ++ [c]) (v ++ [c])

theorem view_snoc_hidden {a : Agent} {c : Call Agent} (u : List (Call Agent))
    (h : ¬ Involves c a) : view a root (u ++ [c]) = view a root u := by
  simp [view_append, view, h]

theorem view_snoc_seen {a : Agent} {c : Call Agent} (u : List (Call Agent))
    (h : Involves c a) :
    view a root (u ++ [c]) = view a root u ++ [(c, update (run root u) c a)] := by
  simp [view_append, view, h]

theorem PaperEq.observations {a : Agent} {u v : List (Call Agent)}
    (h : PaperEq a u v) : ObsEq a u v := by
  induction h with
  | base => rfl
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | hidden inv _ ih =>
    unfold ObsEq at *
    rw [view_snoc_hidden _ inv, ih]
  | shared vis holdings _ ih =>
    unfold ObsEq at *
    rw [view_snoc_seen _ vis, view_snoc_seen _ vis, holdings, ih]

private theorem PaperEq.of_reverse_views (a : Agent) (u v : List (Call Agent))
    (h : ObsEq a u.reverse v.reverse) : PaperEq a u.reverse v.reverse := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => exact .base
    | cons d v inner =>
      unfold ObsEq at h
      simp only [List.reverse_cons, List.reverse_nil] at h ⊢
      by_cases vd : Involves d a
      · rw [view_snoc_seen _ vd] at h
        simp [view] at h
      · rw [view_snoc_hidden _ vd] at h
        exact (PaperEq.hidden vd (inner h).symm).symm
  | cons c u outer =>
    induction v with
    | nil =>
      unfold ObsEq at h
      simp only [List.reverse_cons, List.reverse_nil] at h ⊢
      by_cases vc : Involves c a
      · rw [view_snoc_seen _ vc] at h
        simp [view] at h
      · rw [view_snoc_hidden _ vc] at h
        exact .hidden vc (outer [] h)
    | cons d v inner =>
      unfold ObsEq at h
      simp only [List.reverse_cons] at h ⊢
      by_cases vc : Involves c a
      · by_cases vd : Involves d a
        · rw [view_snoc_seen _ vc, view_snoc_seen _ vd] at h
          have r := congrArg List.reverse h
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append] at r
          obtain ⟨eq, rest⟩ := List.cons.inj r
          obtain ⟨eqCall, eqHold⟩ := Prod.mk.inj eq
          subst d
          have innerViews := congrArg List.reverse rest
          simp only [List.reverse_reverse] at innerViews
          exact .shared vc eqHold (outer v innerViews)
        · rw [view_snoc_hidden _ vd] at h
          have p := inner (by simpa only [ObsEq, List.reverse_cons] using h)
          have q := (PaperEq.hidden vd p.symm).symm
          simpa only [List.reverse_cons] using q
      · rw [view_snoc_hidden _ vc] at h
        have p := outer (d :: v) (by simpa only [ObsEq, List.reverse_cons] using h)
        simp only [List.reverse_cons] at p
        exact .hidden vc p

theorem paperEq_iff_observations (a : Agent) (u v : List (Call Agent)) :
    PaperEq a u v ↔ ObsEq a u v := by
  refine ⟨PaperEq.observations, fun h => ?_⟩
  have h' : ObsEq a u.reverse.reverse v.reverse.reverse := by simpa using h
  simpa using PaperEq.of_reverse_views a u.reverse v.reverse h'

def transcript (a b : Agent) (s : State Agent) (h : List (Call Agent)) :=
  (view a s h).filter (fun event => decide (Involves event.1 b))

theorem transcript_symm (a b : Agent) (s : State Agent) (h : List (Call Agent)) :
    transcript a b s h = transcript b a s h := by
  induction h generalizing s with
  | nil => rfl
  | cons c cs ih =>
    by_cases ha : Involves c a <;> by_cases hb : Involves c b
    · have heq : update s c a = update s c b := by
        rw [update_involves _ _ ha, update_involves _ _ hb]
      simpa [transcript, view, ha, hb, heq] using
        congrArg (List.cons (c, update s c b)) (ih (update s c))
    · simpa [transcript, view, ha, hb] using ih (update s c)
    · simpa [transcript, view, ha, hb] using ih (update s c)
    · simpa [transcript, view, ha, hb] using ih (update s c)

theorem transcript_invariant {a b observer : Agent} {u v : List (Call Agent)}
    (observer_mem : observer = a ∨ observer = b) (obs : ObsEq observer u v) :
    transcript a b root u = transcript a b root v := by
  rcases observer_mem with h | h
  · subst observer
    unfold transcript
    rw [show view a root u = view a root v from obs]
  · subst observer
    rw [transcript_symm a b root u, transcript_symm a b root v]
    unfold transcript
    rw [show view b root u = view b root v from obs]

instance (a b : Agent) (c : Call Agent) : Decidable (Mutual a b c) :=
  inferInstanceAs (Decidable (Involves c a ∧ Involves c b))

def Stable (a b : Agent) (s : State Agent) : List (Call Agent) → Prop
  | [] => True
  | c :: cs => update s c a = s a ∧ update s c b = s b ∧ Stable a b (update s c) cs

abbrev History (Agent : Type) := List (Call Agent)

inductive PairPath (a b : Agent) : Nat → History Agent → History Agent → Prop
  | nil (h) : PairPath a b 0 h h
  | hop {o u v w k} : (o = a ∨ o = b) →
      ObsEq o u v → PairPath a b k v w → PairPath a b (k + 1) u w

theorem PairPath.appendHop {a b o : Agent} {u v w : History Agent} {k : Nat}
    (p : PairPath a b k u v) (mem : o = a ∨ o = b) (obs : ObsEq o v w) :
    PairPath a b (k + 1) u w := by
  induction p with
  | nil => exact .hop mem obs (.nil _)
  | hop m h _ ih => exact .hop m h (ih obs)

theorem outsider_to_pair {a b : Agent} {c : Call Agent} (h : ¬ Mutual a b c) :
    ∃ o, (o = a ∨ o = b) ∧ ¬ Involves c o := by
  by_cases ha : Involves c a
  · exact ⟨b, Or.inr rfl, fun hb => h ⟨ha, hb⟩⟩
  · exact ⟨a, Or.inl rfl, ha⟩

/-- All mutual calls in a stable segment can be moved to the start of that
    segment using at most one indistinguishability edge per nonmutual call. -/
theorem sort_stable_segment {a b : Agent} (hab : a ≠ b) (pre mid post : History Agent)
    (hshare : run root pre a = run root pre b)
    (stable : Stable a b (run root pre) mid) :
    let common := mid.filter (fun c => decide (Mutual a b c))
    let other := mid.filter (fun c => ! decide (Mutual a b c))
    PairPath a b other.length (pre ++ mid ++ post) (pre ++ common ++ other ++ post) := by
  induction mid generalizing pre with
  | nil =>
    simpa using PairPath.nil (a := a) (b := b) (pre ++ post)
  | cons c cs ih =>
    obtain ⟨ha, hb, scs⟩ := stable
    have stateAfter : run root (pre ++ [c]) = update (run root pre) c := by
      rw [run_append]
      rfl
    have shareAfter : run root (pre ++ [c]) a = run root (pre ++ [c]) b := by
      rw [stateAfter, ha, hb]
      exact hshare
    have stableAfter : Stable a b (run root (pre ++ [c])) cs := by
      simpa only [stateAfter] using scs
    have path := ih (pre ++ [c]) shareAfter stableAfter
    let mc := cs.filter (fun c => decide (Mutual a b c))
    let nc := cs.filter (fun c => ! decide (Mutual a b c))
    change PairPath a b nc.length ((pre ++ [c]) ++ cs ++ post)
      ((pre ++ [c]) ++ mc ++ nc ++ post) at path
    by_cases commonCall : Mutual a b c
    · simp only [List.filter_cons, decide_eq_true commonCall, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false]
      simpa [List.append_assoc] using path
    · obtain ⟨o, mem, hidden⟩ := outsider_to_pair commonCall
      have allCommon : ∀ x ∈ mc, Mutual a b x := by
        intro x hx
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      have rotation := (rotate_mutual_block hab mem pre (nc ++ post) mc c hidden
        hshare ha hb allCommon).1
      have start : pre ++ ([c] ++ mc) ++ (nc ++ post) =
          ((pre ++ [c]) ++ mc ++ nc ++ post) := by simp [List.append_assoc]
      rw [start] at rotation
      have extended := path.appendHop mem rotation
      simp only [List.filter_cons, decide_eq_false commonCall, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false, List.length_cons]
      simpa [List.append_assoc] using extended

end Gossip

namespace Knowledge

variable {Agent World : Type}
variable (E : Agent → World → World → Prop)

/-- A path whose edge labels form a specified knowledge word. -/
def WordReach : List Agent → World → World → Prop
  | [], x, y => x = y
  | a :: w, x, y => ∃ z, E a x z ∧ WordReach w z y

def GroupReach (G : Agent → Prop) (x y : World) : Prop :=
  ∃ w, (∀ a ∈ w, G a) ∧ WordReach E w x y

def Common (G : Agent → Prop) (P : World → Prop) (x : World) : Prop :=
  ∀ y, GroupReach E G x y → P y

def Iterated : List Agent → (World → Prop) → World → Prop
  | [], P, x => P x
  | a :: w, P, x => ∀ y, E a x y → Iterated w P y

theorem iterated_iff (w : List Agent) (P : World → Prop) (x : World) :
    Iterated E w P x ↔ ∀ y, WordReach E w x y → P y := by
  induction w generalizing x with
  | nil => simp [Iterated, WordReach]
  | cons a w ih =>
    constructor
    · rintro h y ⟨z, hx, hy⟩
      exact (ih z).mp (h z hx) y hy
    · intro h z hz
      apply (ih z).mpr
      intro y hy
      exact h y ⟨z, hz, hy⟩

theorem pad (refl : ∀ a x, E a x x) {w v : List Agent}
    (sub : w.Sublist v) {x y : World} (p : WordReach E w x y) :
    WordReach E v x y := by
  induction sub generalizing x with
  | slnil => exact p
  | cons a _ ih => exact ⟨x, refl a x, ih p⟩
  | cons_cons a _ ih =>
    obtain ⟨z, hz, hp⟩ := p
    exact ⟨z, hz, ih hp⟩

/-- Every bounded-length word in a finite alphabet is a sublist of a
    sufficiently long repetition of a list covering that alphabet. -/
theorem repeat_contains {w alphabet : List Agent} {k : Nat}
    (len : w.length ≤ k) (mem : ∀ a ∈ w, a ∈ alphabet) :
    w.Sublist (List.flatten (List.replicate k alphabet)) := by
  induction k generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst w
    exact List.nil_sublist _
  | succ k ih =>
    cases w with
    | nil => exact List.nil_sublist _
    | cons a w =>
      rw [List.replicate_succ, List.flatten_cons]
      apply List.Sublist.append (l₁ := [a]) (l₂ := alphabet)
      · exact List.singleton_sublist.mpr (mem a (by simp))
      · exact ih (by simpa using len) (fun b hb => mem b (List.mem_cons_of_mem _ hb))

theorem uniform_iteration (refl : ∀ a x, E a x x) (G : Agent → Prop)
    (alphabet : List Agent) (k : Nat)
    (cover : ∀ a, G a ↔ a ∈ alphabet)
    (diameter : ∀ x y, GroupReach E G x y →
      ∃ w, w.length ≤ k ∧ (∀ a ∈ w, G a) ∧ WordReach E w x y) :
    ∀ (P : World → Prop) x,
      Common E G P x ↔ Iterated E (List.flatten (List.replicate k alphabet)) P x := by
  intro P x
  rw [iterated_iff]
  constructor
  · intro hc y h
    apply hc y
    refine ⟨_, ?_, h⟩
    intro a ha
    obtain ⟨ys, hys, ha⟩ := List.mem_flatten.mp ha
    exact (cover a).mpr ((List.eq_of_mem_replicate hys) ▸ ha)
  · intro hi y hy
    obtain ⟨w, hlen, hg, hr⟩ := diameter x y hy
    exact hi y (pad E refl (repeat_contains hlen fun a ha => (cover a).mp (hg a ha)) hr)

end Knowledge

namespace Compression

variable {World : Type}

/-- A finite graph walk, with the starting vertex stored separately. -/
inductive Walk (R : World → World → Prop) : World → List World → World → Prop
  | nil {x : World} : Walk R x [] x
  | cons {x y z : World} {tail : List World} :
      R x y → Walk R y tail z → Walk R x (y :: tail) z

def Bounded (R : World → World → Prop) (n : Nat) (x y : World) : Prop :=
  ∃ vertices, Walk R x vertices y ∧ vertices.length ≤ n

theorem Walk.append {R : World → World → Prop} {x y z : World}
    {xs ys : List World} (p : Walk R x xs y) (q : Walk R y ys z) :
    Walk R x (xs ++ ys) z := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Bounded.append {R : World → World → Prop} {x y z : World} {m n : Nat}
    (p : Bounded R m x y) (q : Bounded R n y z) : Bounded R (m + n) x z := by
  obtain ⟨xs, hp, hx⟩ := p
  obtain ⟨ys, hq, hy⟩ := q
  exact ⟨xs ++ ys, hp.append hq, by simp only [List.length_append]; omega⟩

theorem Walk.map {R : World → World → Prop} {Vertex : Type}
    {S : Vertex → Vertex → Prop} {f : World → Vertex}
    (preserve : ∀ ⦃x y⦄, R x y → S (f x) (f y))
    {x y : World} {xs : List World} (p : Walk R x xs y) :
    Walk S (f x) (xs.map f) (f y) := by
  induction p with
  | nil => exact .nil
  | cons h _ ih => exact .cons (preserve h) ih

theorem Walk.suffix_at {R : World → World → Prop} {x y subject : World}
    {xs : List World} (p : Walk R x xs y) (mem : subject ∈ xs) :
    ∃ tail, Walk R subject tail y ∧ (subject :: tail).Sublist xs := by
  induction p with
  | nil => simp at mem
  | @cons start next last tail edge rest ih =>
    rcases List.mem_cons.mp mem with eq | h
    · subst subject
      exact ⟨tail, rest, List.Sublist.refl _⟩
    · obtain ⟨ws, hw, hs⟩ := ih h
      exact ⟨ws, hw, hs.cons _⟩

theorem Walk.simple {R : World → World → Prop} {x y : World}
    {xs : List World} (p : Walk R x xs y) :
    ∃ ys, Walk R x ys y ∧ (x :: ys).Nodup := by
  classical
  induction p with
  | nil => exact ⟨[], .nil, by simp⟩
  | @cons start next last tail edge rest ih =>
    obtain ⟨ws, hw, nd⟩ := ih
    by_cases again : start ∈ next :: ws
    · obtain ⟨zs, hz, sub⟩ := (Walk.cons edge hw).suffix_at again
      exact ⟨zs, hz, nd.sublist sub⟩
    · exact ⟨next :: ws, .cons edge hw, List.nodup_cons.mpr ⟨again, nd⟩⟩

theorem Walk.vertices_on {R : World → World → Prop} {x y : World}
    {xs : List World} (p : Walk R x xs y) (L : List World)
    (end_in : ∀ ⦃u v⦄, R u v → v ∈ L) :
    ∀ v ∈ xs, v ∈ L := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with h' | h'
    · subst v
      exact end_in h
    · exact ih v h'

def QuotientEdge (R : World → World → Prop) (representative : World → World)
    (x y : World) : Prop :=
  ∃ u v, representative u = x ∧ representative v = y ∧ R u v

/-- A finite list of representatives at distance at most B in both directions
    gives a uniform bound on every walk in a connected component. -/
theorem finite_representative_bound (R : World → World → Prop)
    (r : World → World) (L : List World) (B : Nat)
    (covers : ∀ x, r x ∈ L)
    (near : ∀ x, Bounded R B x (r x) ∧ Bounded R B (r x) x)
    {x y : World} {xs : List World} (p : Walk R x xs y) :
    Bounded R (B + (2 * B + 1) * (L.length - 1) + B) x y := by
  classical
  let S := QuotientEdge R r
  have projected : Walk S (r x) (xs.map r) (r y) :=
    p.map (f := r) (fun {u v} h => ⟨u, v, rfl, rfl, h⟩)
  obtain ⟨ys, path, nodup⟩ := projected.simple
  have members : ∀ v ∈ r x :: ys, v ∈ L := by
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact covers x
    · exact path.vertices_on L (fun {_ _} ⟨_, v, _, eq, _⟩ => eq ▸ covers v) v h
  have hlen : ys.length ≤ L.length - 1 := by
    have h := nodup.length_le_of_subset members
    simp at h
    omega
  have liftEdge : ∀ ⦃u v⦄, S u v → Bounded R (2 * B + 1) u v := by
    intro u v
    rintro ⟨a, b, rfl, rfl, e⟩
    have middle : Bounded R 1 a b := ⟨[b], .cons e .nil, by simp⟩
    have h := ((near a).2.append middle).append (near b).1
    rw [show 2 * B + 1 = (B + 1) + B by omega]
    exact h
  have liftWalk : ∀ {u v zs}, Walk S u zs v →
      Bounded R ((2 * B + 1) * zs.length) u v := by
    intro u v zs q
    induction q with
    | nil => exact ⟨[], .nil, by simp⟩
    | cons e _ ih =>
      simpa [Nat.mul_succ, Nat.add_comm] using (liftEdge e).append ih
  obtain ⟨zs, hzs, bound⟩ := liftWalk path
  have lifted : Bounded R ((2 * B + 1) * (L.length - 1)) (r x) (r y) :=
    ⟨zs, hzs, Nat.le_trans bound (Nat.mul_le_mul_left _ hlen)⟩
  exact (((near x).1.append lifted).append (near y).2)

end Compression
