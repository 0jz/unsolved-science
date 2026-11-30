import Mathlib

namespace ARXC30100

/-! ## Part A: Core String Rewriting & Confluence Modulo Commutation -/

abbrev Rule (α : Type*) := List α × List α
abbrev SRS (α : Type*) := List (Rule α)

def StrictlyLengthReducing {α : Type*} (R : SRS α) : Prop :=
  ∀ r ∈ R, r.2.length < r.1.length

inductive Step {α : Type*} (R : SRS α) : List α → List α → Prop
  | mk {p q l r : List α} : (l, r) ∈ R → Step R (p ++ l ++ q) (p ++ r ++ q)

abbrev Reduces {α : Type*} (R : SRS α) : List α → List α → Prop :=
  Relation.ReflTransGen (Step R)

def Confluent {α : Type*} (R : SRS α) : Prop :=
  ∀ w u v, Reduces R w u → Reduces R w v → ∃ z, Reduces R u z ∧ Reduces R v z

def LocallyConfluent {α : Type*} (R : SRS α) : Prop :=
  ∀ w u v, Step R w u → Step R w v → ∃ z, Reduces R u z ∧ Reduces R v z

theorem Step.length_lt {α : Type*} {R : SRS α} (hR : StrictlyLengthReducing R)
    {u v : List α} (h : Step R u v) : v.length < u.length := by
  cases h with
  | mk hmem =>
    have hlt := hR _ hmem
    dsimp at hlt
    simp only [List.length_append]
    omega

theorem Step.append_left {α : Type*} {R : SRS α} (s : List α) {u v : List α}
    (h : Step R u v) : Step R (s ++ u) (s ++ v) := by
  cases h with
  | @mk p q l r hmem =>
    simpa [List.append_assoc] using Step.mk (p := s ++ p) (q := q) hmem

theorem Step.append_right {α : Type*} {R : SRS α} (s : List α) {u v : List α}
    (h : Step R u v) : Step R (u ++ s) (v ++ s) := by
  cases h with
  | @mk p q l r hmem =>
    simpa [List.append_assoc] using Step.mk (p := p) (q := q ++ s) hmem

theorem Reduces.append_left {α : Type*} {R : SRS α} (s : List α) {u v : List α}
    (h : Reduces R u v) : Reduces R (s ++ u) (s ++ v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_left s)

theorem Reduces.append_right {α : Type*} {R : SRS α} (s : List α) {u v : List α}
    (h : Reduces R u v) : Reduces R (u ++ s) (v ++ s) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_right s)

theorem Reduces.mono {α : Type*} {R₁ R₂ : SRS α} (hsub : ∀ r ∈ R₁, r ∈ R₂)
    {u v : List α} (h : Reduces R₁ u v) : Reduces R₂ u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    cases hstep with
    | mk hmem => exact ih.tail (Step.mk (hsub _ hmem))

theorem newman_step {α : Type*} {R : SRS α} (hR : StrictlyLengthReducing R)
    (hlc : LocallyConfluent R) : Confluent R := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    intro u v hu hv
    cases Relation.ReflTransGen.cases_head hu with
    | inl hwu =>
      subst hwu
      exact ⟨v, hv, .refl⟩
    | inr h1 =>
      rcases h1 with ⟨u₁, hwu₁, hu₁u⟩
      cases Relation.ReflTransGen.cases_head hv with
      | inl hwv =>
        subst hwv
        exact ⟨u, .refl, hu⟩
      | inr h2 =>
        rcases h2 with ⟨v₁, hwv₁, hv₁v⟩
        obtain ⟨z₁, hu₁z₁, hv₁z₁⟩ := hlc w u₁ v₁ hwu₁ hwv₁
        have hlt_u : u₁.length < n := hn ▸ hwu₁.length_lt hR
        have hlt_v : v₁.length < n := hn ▸ hwv₁.length_lt hR
        obtain ⟨z₂, huz₂, hz₁z₂⟩ := ih u₁.length hlt_u u₁ rfl u z₁ hu₁u hu₁z₁
        obtain ⟨z₃, hvz₃, hz₂z₃⟩ := ih v₁.length hlt_v v₁ rfl v z₂ hv₁v (hv₁z₁.trans hz₁z₂)
        exact ⟨z₃, huz₂.trans hz₂z₃, hvz₃⟩

inductive CommStep {α : Type*} (a b : α) : List α → List α → Prop
  | ab (p q : List α) : CommStep a b (p ++ [a, b] ++ q) (p ++ [b, a] ++ q)
  | ba (p q : List α) : CommStep a b (p ++ [b, a] ++ q) (p ++ [a, b] ++ q)

abbrev CommEq {α : Type*} (a b : α) : List α → List α → Prop :=
  Relation.ReflTransGen (CommStep a b)

theorem CommStep.symm {α : Type*} {a b : α} {u v : List α} (h : CommStep a b u v) :
    CommStep a b v u := by
  cases h with
  | ab p q => exact .ba p q
  | ba p q => exact .ab p q

theorem CommEq.symm {α : Type*} {a b : α} {u v : List α} (h : CommEq a b u v) :
    CommEq a b v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

theorem CommStep.length_eq {α : Type*} {a b : α} {u v : List α} (h : CommStep a b u v) :
    u.length = v.length := by
  cases h <;> simp

theorem CommEq.length_eq {α : Type*} {a b : α} {u v : List α} (h : CommEq a b u v) :
    u.length = v.length := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.length_eq

theorem CommStep.mem_iff {α : Type*} {a b : α} {u v : List α} (h : CommStep a b u v) (x : α) :
    x ∈ u ↔ x ∈ v := by
  cases h <;> simp [or_left_comm, or_comm]

theorem CommEq.mem_iff {α : Type*} {a b : α} {u v : List α} (h : CommEq a b u v) (x : α) :
    x ∈ u ↔ x ∈ v := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hstep.mem_iff x)

theorem CommStep.append_left {α : Type*} {a b : α} (s : List α) {u v : List α}
    (h : CommStep a b u v) : CommStep a b (s ++ u) (s ++ v) := by
  cases h with
  | ab p q => simpa [List.append_assoc] using CommStep.ab (s ++ p) q
  | ba p q => simpa [List.append_assoc] using CommStep.ba (s ++ p) q

theorem CommStep.append_right {α : Type*} {a b : α} (s : List α) {u v : List α}
    (h : CommStep a b u v) : CommStep a b (u ++ s) (v ++ s) := by
  cases h with
  | ab p q => simpa [List.append_assoc] using CommStep.ab p (q ++ s)
  | ba p q => simpa [List.append_assoc] using CommStep.ba p (q ++ s)

theorem CommEq.append_left {α : Type*} {a b : α} (s : List α) {u v : List α}
    (h : CommEq a b u v) : CommEq a b (s ++ u) (s ++ v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_left s)

theorem CommEq.append_right {α : Type*} {a b : α} (s : List α) {u v : List α}
    (h : CommEq a b u v) : CommEq a b (u ++ s) (v ++ s) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_right s)

theorem CommEq.append {α : Type*} {a b : α} {u₁ u₂ v₁ v₂ : List α}
    (h₁ : CommEq a b u₁ u₂) (h₂ : CommEq a b v₁ v₂) : CommEq a b (u₁ ++ v₁) (u₂ ++ v₂) :=
  (h₁.append_right v₁).trans (h₂.append_left u₂)

theorem commEq_b_replicate_a {α : Type*} (a b : α) (n : ℕ) :
    CommEq a b (b :: List.replicate n a) (List.replicate n a ++ [b]) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h1 : CommStep a b (b :: a :: List.replicate n a) (a :: b :: List.replicate n a) := by
      simpa using CommStep.ba ([] : List α) (List.replicate n a)
    have h2 : CommEq a b (a :: b :: List.replicate n a) (a :: (List.replicate n a ++ [b])) := by
      simpa using ih.append_left [a]
    simpa [List.replicate_succ] using (Relation.ReflTransGen.single h1).trans h2

def QuotStep {α : Type*} (R : SRS α) (a b : α) (u v : List α) : Prop :=
  ∃ u' v', CommEq a b u u' ∧ Step R u' v' ∧ CommEq a b v' v

abbrev QuotReduces {α : Type*} (R : SRS α) (a b : α) : List α → List α → Prop :=
  Relation.ReflTransGen (QuotStep R a b)

def ConfluentModC {α : Type*} (R : SRS α) (a b : α) : Prop :=
  ∀ w u v, QuotReduces R a b w u → QuotReduces R a b w v →
    ∃ z₁ z₂, QuotReduces R a b u z₁ ∧ QuotReduces R a b v z₂ ∧ CommEq a b z₁ z₂

def LocallyConfluentModC {α : Type*} (R : SRS α) (a b : α) : Prop :=
  ∀ w u v, QuotStep R a b w u → QuotStep R a b w v →
    ∃ z₁ z₂, QuotReduces R a b u z₁ ∧ QuotReduces R a b v z₂ ∧ CommEq a b z₁ z₂

theorem Step.to_quotStep {α : Type*} {R : SRS α} {a b : α} {u v : List α}
    (h : Step R u v) : QuotStep R a b u v :=
  ⟨u, v, .refl, h, .refl⟩

theorem Reduces.to_quotReduces {α : Type*} {R : SRS α} {a b : α} {u v : List α}
    (h : Reduces R u v) : QuotReduces R a b u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.to_quotStep

theorem QuotStep.length_lt {α : Type*} {R : SRS α} {a b : α}
    (hR : StrictlyLengthReducing R) {u v : List α} (h : QuotStep R a b u v) :
    v.length < u.length := by
  rcases h with ⟨u', v', hu, hst, hv⟩
  have h1 := hu.length_eq
  have h2 := hv.length_eq
  have h3 := hst.length_lt hR
  omega

theorem QuotStep.of_comm_left {α : Type*} {R : SRS α} {a b : α} {u₁ u₂ v : List α}
    (hc : CommEq a b u₁ u₂) (hq : QuotStep R a b u₂ v) : QuotStep R a b u₁ v := by
  rcases hq with ⟨u', v', hu, hst, hv⟩
  exact ⟨u', v', hc.trans hu, hst, hv⟩

theorem QuotStep.of_comm_right {α : Type*} {R : SRS α} {a b : α} {u v₁ v₂ : List α}
    (hq : QuotStep R a b u v₁) (hc : CommEq a b v₁ v₂) : QuotStep R a b u v₂ := by
  rcases hq with ⟨u', v', hu, hst, hv⟩
  exact ⟨u', v', hu, hst, hv.trans hc⟩

theorem QuotReduces.of_comm_left {α : Type*} {R : SRS α} {a b : α} {u₁ u₂ v : List α}
    (hc : CommEq a b u₁ u₂) (hq : QuotReduces R a b u₂ v) :
    ∃ v', QuotReduces R a b u₁ v' ∧ CommEq a b v' v := by
  cases Relation.ReflTransGen.cases_head hq with
  | inl heq =>
    subst heq
    exact ⟨u₁, .refl, hc⟩
  | inr h =>
    rcases h with ⟨w, hstep, hrest⟩
    exact ⟨v, Relation.ReflTransGen.head (hstep.of_comm_left hc) hrest, .refl⟩

theorem newman_quot {α : Type*} {R : SRS α} {a b : α}
    (hR : StrictlyLengthReducing R) (hlc : LocallyConfluentModC R a b) :
    ConfluentModC R a b := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    intro u v hu hv
    cases Relation.ReflTransGen.cases_head hu with
    | inl hwu =>
      subst hwu
      exact ⟨v, v, hv, .refl, .refl⟩
    | inr h1 =>
      rcases h1 with ⟨u₁, hwu₁, hu₁u⟩
      cases Relation.ReflTransGen.cases_head hv with
      | inl hwv =>
        subst hwv
        exact ⟨u, u, .refl, hu, .refl⟩
      | inr h2 =>
        rcases h2 with ⟨v₁, hwv₁, hv₁v⟩
        obtain ⟨m₁, m₂, hu₁m₁, hv₁m₂, hm⟩ := hlc w u₁ v₁ hwu₁ hwv₁
        have hlt_u : u₁.length < n := hn ▸ hwu₁.length_lt hR
        have hlt_v : v₁.length < n := hn ▸ hwv₁.length_lt hR
        obtain ⟨p₁, p₂, hup₁, hm₁p₂, hp⟩ := ih u₁.length hlt_u u₁ rfl u m₁ hu₁u hu₁m₁
        obtain ⟨p₂', hm₂p₂', hp₂'⟩ := QuotReduces.of_comm_left hm.symm hm₁p₂
        obtain ⟨q₁, q₂, hvq₁, hp₂'q₂, hq⟩ := ih v₁.length hlt_v v₁ rfl v p₂' hv₁v (hv₁m₂.trans hm₂p₂')
        obtain ⟨q₂', hp₁q₂', hq₂'⟩ := QuotReduces.of_comm_left (hp.trans hp₂'.symm) hp₂'q₂
        exact ⟨q₂', q₁, hup₁.trans hp₁q₂', hvq₁, hq₂'.trans hq.symm⟩

def commRules {α : Type*} (a b : α) : SRS α :=
  [([a, b], [b, a]), ([b, a], [a, b])]

theorem commEq_to_union {α : Type*} {R : SRS α} {a b : α} {u v : List α}
    (h : CommEq a b u v) : Reduces (R ++ commRules a b) u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    cases hstep with
    | ab p q => exact ih.tail (Step.mk (p := p) (q := q) (by simp [commRules]))
    | ba p q => exact ih.tail (Step.mk (p := p) (q := q) (by simp [commRules]))

theorem quotReduces_to_union {α : Type*} {R : SRS α} {a b : α} {u v : List α}
    (h : QuotReduces R a b u v) : Reduces (R ++ commRules a b) u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases hstep with ⟨u', v', hu, hst, hv⟩
    have hst' : Step (R ++ commRules a b) u' v' := by
      cases hst with
      | mk hmem => exact Step.mk (List.mem_append_left _ hmem)
    exact (ih.trans (commEq_to_union hu)).trans ((Relation.ReflTransGen.single hst').trans (commEq_to_union hv))

theorem union_to_quotReduces {α : Type*} {R : SRS α} {a b : α} {u v : List α}
    (h : Reduces (R ++ commRules a b) u v) :
    ∃ v', QuotReduces R a b u v' ∧ CommEq a b v' v := by
  induction h with
  | refl => exact ⟨u, .refl, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨v', huv', hv'c⟩
    cases hstep with
    | @mk p q l r hmem =>
      simp only [List.mem_append, commRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hR | hC
      · exact ⟨p ++ r ++ q, huv'.tail ⟨p ++ l ++ q, p ++ r ++ q, hv'c, Step.mk hR, .refl⟩, .refl⟩
      · rcases hC with h1 | h2
        · cases h1
          exact ⟨v', huv', hv'c.tail (CommStep.ab p q)⟩
        · cases h2
          exact ⟨v', huv', hv'c.tail (CommStep.ba p q)⟩

theorem confluent_union_iff_confluentModC {α : Type*} (R : SRS α) (a b : α) :
    Confluent (R ++ commRules a b) ↔ ConfluentModC R a b := by
  constructor
  · intro hconf w u v hu hv
    obtain ⟨z, huz, hvz⟩ := hconf w u v (quotReduces_to_union hu) (quotReduces_to_union hv)
    obtain ⟨z₁, huz₁, hz₁z⟩ := union_to_quotReduces huz
    obtain ⟨z₂, hvz₂, hz₂z⟩ := union_to_quotReduces hvz
    exact ⟨z₁, z₂, huz₁, hvz₂, hz₁z.trans hz₂z.symm⟩
  · intro hmod w u v hu hv
    obtain ⟨u', hwu', hu'u⟩ := union_to_quotReduces hu
    obtain ⟨v', hwv', hv'v⟩ := union_to_quotReduces hv
    obtain ⟨z₁, z₂, hu'z₁, hv'z₂, hz⟩ := hmod w u' v' hwu' hwv'
    refine ⟨z₂, ?_, ?_⟩
    · exact ((commEq_to_union hu'u.symm).trans (quotReduces_to_union hu'z₁)).trans (commEq_to_union hz)
    · exact (commEq_to_union hv'v.symm).trans (quotReduces_to_union hv'z₂)

/-! ## Helper: Absorbing Zero Rules and Disjoint Redexes -/

noncomputable def zeroRules (α : Type*) [Fintype α] (z : α) : SRS α :=
  (Finset.univ.toList.map fun c => ([c, z], [z])) ++
  (Finset.univ.toList.map fun c => ([z, c], [z]))

theorem mem_zeroRules_iff {α : Type*} [Fintype α] (z : α) (r : Rule α) :
    r ∈ zeroRules α z ↔ ∃ c : α, (r.1 = [c, z] ∨ r.1 = [z, c]) ∧ r.2 = [z] := by
  rcases r with ⟨l, rhs⟩
  simp only [zeroRules, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  constructor
  · rintro (⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩)
    · exact ⟨c, Or.inl rfl, rfl⟩
    · exact ⟨c, Or.inr rfl, rfl⟩
  · rintro ⟨c, rfl | rfl, rfl⟩
    · exact Or.inl ⟨c, rfl, rfl⟩
    · exact Or.inr ⟨c, rfl, rfl⟩

theorem zeroRules_strictlyLengthReducing (α : Type*) [Fintype α] (z : α) :
    StrictlyLengthReducing (zeroRules α z) := by
  intro r hr
  rw [mem_zeroRules_iff] at hr
  rcases hr with ⟨c, h1 | h1, h2⟩ <;> simp [h1, h2]

theorem reduces_z_append {α : Type*} [Fintype α] {R : SRS α} {z : α}
    (hz : ∀ r ∈ zeroRules α z, r ∈ R) (q : List α) :
    Reduces R (z :: q) [z] := by
  induction q with
  | nil => exact .refl
  | cons c q ih =>
    have hmem : ([z, c], [z]) ∈ R := hz _ ((mem_zeroRules_iff z _).2 ⟨c, Or.inr rfl, rfl⟩)
    have hst : Step R (z :: c :: q) (z :: q) := by
      simpa using Step.mk (p := []) (q := q) hmem
    exact Relation.ReflTransGen.head hst ih

theorem reduces_append_z {α : Type*} [Fintype α] {R : SRS α} {z : α}
    (hz : ∀ r ∈ zeroRules α z, r ∈ R) (p : List α) :
    Reduces R (p ++ [z]) [z] := by
  induction p with
  | nil => exact .refl
  | cons c p ih =>
    have h1 : Reduces R (c :: (p ++ [z])) (c :: [z]) := by
      simpa using ih.append_left [c]
    have hmem : ([c, z], [z]) ∈ R := hz _ ((mem_zeroRules_iff z _).2 ⟨c, Or.inl rfl, rfl⟩)
    have h2 : Step R [c, z] [z] := by
      simpa using Step.mk (p := []) (q := []) hmem
    exact h1.tail h2

theorem reduces_to_z_of_mem {α : Type*} [Fintype α] {R : SRS α} {z : α}
    (hz : ∀ r ∈ zeroRules α z, r ∈ R) {w : List α} (hw : z ∈ w) :
    Reduces R w [z] := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hw
  have h1 : Reduces R ((p ++ [z]) ++ q) ([z] ++ q) := (reduces_append_z hz p).append_right q
  simpa [List.append_assoc] using h1.trans (reduces_z_append hz q)

/-- Two occurrences in the same word are either disjoint (left-right or right-left) or overlapping. -/
theorem two_occurrences_cases {α : Type*} {p₁ l₁ q₁ p₂ l₂ q₂ : List α}
    (h : p₁ ++ l₁ ++ q₁ = p₂ ++ l₂ ++ q₂) :
    (∃ m, p₂ = p₁ ++ l₁ ++ m ∧ q₁ = m ++ l₂ ++ q₂) ∨
    (∃ m, p₁ = p₂ ++ l₂ ++ m ∧ q₂ = m ++ l₁ ++ q₁) ∨
    (p₁.length < p₂.length + l₂.length ∧ p₂.length < p₁.length + l₁.length) := by
  by_cases h1 : p₁.length + l₁.length ≤ p₂.length
  · left
    have h' : (p₁ ++ l₁) ++ q₁ = p₂ ++ (l₂ ++ q₂) := by simpa [List.append_assoc] using h
    rw [List.append_eq_append_iff] at h'
    rcases h' with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
    · exact ⟨m, hm1, by simpa [List.append_assoc] using hm2⟩
    · have hm0 : m = [] := by
        have hlen := congrArg List.length hm1
        simp only [List.length_append] at hlen
        have : m.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      subst hm0
      simp only [List.append_nil] at hm1 hm2
      exact ⟨[], by simpa using hm1.symm, by simpa [List.append_assoc] using hm2.symm⟩
  · by_cases h2 : p₂.length + l₂.length ≤ p₁.length
    · right; left
      have h' : (p₂ ++ l₂) ++ q₂ = p₁ ++ (l₁ ++ q₁) := by simpa [List.append_assoc] using h.symm
      rw [List.append_eq_append_iff] at h'
      rcases h' with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
      · exact ⟨m, hm1, by simpa [List.append_assoc] using hm2⟩
      · have hm0 : m = [] := by
          have hlen := congrArg List.length hm1
          simp only [List.length_append] at hlen
          have : m.length = 0 := by omega
          exact List.eq_nil_of_length_eq_zero this
        subst hm0
        simp only [List.append_nil] at hm1 hm2
        exact ⟨[], by simpa using hm1.symm, by simpa [List.append_assoc] using hm2.symm⟩
    · right; right
      omega

theorem disjoint_join_lr {α : Type*} {R : SRS α} {p₁ l₁ r₁ q₁ p₂ l₂ r₂ q₂ m : List α}
    (hr₁ : (l₁, r₁) ∈ R) (hr₂ : (l₂, r₂) ∈ R)
    (hp₂ : p₂ = p₁ ++ l₁ ++ m) (hq₁ : q₁ = m ++ l₂ ++ q₂) :
    ∃ z, Reduces R (p₁ ++ r₁ ++ q₁) z ∧ Reduces R (p₂ ++ r₂ ++ q₂) z := by
  refine ⟨p₁ ++ r₁ ++ m ++ r₂ ++ q₂, ?_, ?_⟩
  · rw [hq₁]
    exact Relation.ReflTransGen.single (by
      simpa [List.append_assoc] using Step.mk (p := p₁ ++ r₁ ++ m) (q := q₂) hr₂)
  · rw [hp₂]
    exact Relation.ReflTransGen.single (by
      simpa [List.append_assoc] using Step.mk (p := p₁) (q := m ++ r₂ ++ q₂) hr₁)

/-- Overlap implies there is a common element in `l₁` and `l₂`. -/
theorem overlap_exists_common {α : Type*} {p₁ l₁ q₁ p₂ l₂ q₂ : List α}
    (h : p₁ ++ l₁ ++ q₁ = p₂ ++ l₂ ++ q₂)
    (hl₁ : 0 < l₁.length) (hl₂ : 0 < l₂.length)
    (h1 : p₁.length < p₂.length + l₂.length) (h2 : p₂.length < p₁.length + l₁.length) :
    ∃ x, x ∈ l₁ ∧ x ∈ l₂ := by
  set idx := max p₁.length p₂.length
  have hlt1 : idx - p₁.length < l₁.length := by omega
  have hlt2 : idx - p₂.length < l₂.length := by omega
  have hidx1 : idx < (p₁ ++ l₁ ++ q₁).length := by simp only [List.length_append]; omega
  have hidx2 : idx < (p₂ ++ l₂ ++ q₂).length := by simp only [List.length_append]; omega
  have hget : (p₁ ++ l₁ ++ q₁)[idx]'hidx1 = (p₂ ++ l₂ ++ q₂)[idx]'hidx2 := by
    congr 1
  have hg1 : (p₁ ++ l₁ ++ q₁)[idx]'hidx1 = l₁[idx - p₁.length]'hlt1 := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
  have hg2 : (p₂ ++ l₂ ++ q₂)[idx]'hidx2 = l₂[idx - p₂.length]'hlt2 := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
  refine ⟨l₁[idx - p₁.length]'hlt1, List.getElem_mem hlt1, ?_⟩
  rw [← hg1, hget, hg2]
  exact List.getElem_mem hlt2

/-! ## Part B: Abstract Perturbation Equivalence Theorem -/

structure BaseSystem (Γ : Type*) [Fintype Γ] [DecidableEq Γ] where
  d : Γ
  dollar : Γ
  z : Γ
  hd_dollar : d ≠ dollar
  hd_z : d ≠ z
  hdollar_z : dollar ≠ z
  U : SRS Γ
  U_lr : StrictlyLengthReducing U
  U_lhs_no_z : ∀ r ∈ U, z ∉ r.1
  U_lhs_no_d_head : ∀ r ∈ U, r.1.head? ≠ some d
  U_lhs_no_dollar_head : ∀ r ∈ U, r.1.head? ≠ some dollar
  T_confluent : Confluent (U ++ zeroRules Γ z)

inductive Ext (Γ : Type*)
  | base : Γ → Ext Γ
  | A : Ext Γ
  | B : Ext Γ
  deriving DecidableEq

theorem Step.iff {α : Type*} {R : SRS α} {u v : List α} :
    Step R u v ↔ ∃ p q l r, (l, r) ∈ R ∧ u = p ++ l ++ q ∧ v = p ++ r ++ q := by
  constructor
  · intro h; cases h with | mk hmem => exact ⟨_, _, _, _, hmem, rfl, rfl⟩
  · rintro ⟨p, q, l, r, hmem, rfl, rfl⟩; exact Step.mk hmem

instance {Γ : Type*} [Fintype Γ] [DecidableEq Γ] : Fintype (Ext Γ) where
  elems := (Finset.univ.map ⟨Ext.base, fun _ _ h => by injection h⟩) ∪ {Ext.A, Ext.B}
  complete x := by
    cases x with
    | base g => exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨g, Finset.mem_univ g, rfl⟩)
    | A => simp
    | B => simp

def liftSRS {Γ : Type*} (R : SRS Γ) : SRS (Ext Γ) :=
  R.map fun r => (r.1.map Ext.base, r.2.map Ext.base)

theorem mem_liftSRS_iff {Γ : Type*} {R : SRS Γ} {l r : List (Ext Γ)} :
    (l, r) ∈ liftSRS R ↔ ∃ l' r', (l', r') ∈ R ∧ l = l'.map Ext.base ∧ r = r'.map Ext.base := by
  simp only [liftSRS, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨l', r', hmem, rfl, rfl⟩
    exact ⟨l', r', hmem, rfl, rfl⟩
  · rintro ⟨l', r', hmem, rfl, rfl⟩
    exact ⟨l', r', hmem, rfl, rfl⟩

noncomputable def R_y {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : BaseSystem Γ) (y : List Γ) : SRS (Ext Γ) :=
  liftSRS B.U ++ zeroRules (Ext Γ) (Ext.base B.z) ++
    [(List.replicate y.length Ext.A ++ [Ext.B], y.map Ext.base),
     ([Ext.B, Ext.base B.dollar], [Ext.base B.z])]

theorem R_y_strictlyLengthReducing {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : BaseSystem Γ) (y : List Γ) :
    StrictlyLengthReducing (R_y B y) := by
  intro r hr
  simp only [R_y, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (hU | hZ) | (rfl | rfl)
  · rcases (mem_liftSRS_iff.1 (by simpa using hU)) with ⟨l', r', hmem, h1, h2⟩
    have hlt := B.U_lr _ hmem
    dsimp at hlt
    rw [h1, h2]
    simp [hlt]
  · exact zeroRules_strictlyLengthReducing (Ext Γ) (Ext.base B.z) r hZ
  · simp
  · simp

theorem Step.lift_base {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {B : BaseSystem Γ} {y : List Γ} {u v : List Γ}
    (h : Step (B.U ++ zeroRules Γ B.z) u v) :
    Step (R_y B y) (u.map Ext.base) (v.map Ext.base) := by
  cases h with
  | @mk p q l r hmem =>
    simp only [List.map_append]
    rw [List.mem_append] at hmem
    rcases hmem with hU | hZ
    · apply Step.mk (p := p.map Ext.base) (q := q.map Ext.base)
      simp only [R_y, List.mem_append]
      left; left
      exact mem_liftSRS_iff.2 ⟨l, r, hU, rfl, rfl⟩
    · rw [mem_zeroRules_iff] at hZ
      rcases hZ with ⟨c, h1 | h1, h2⟩
      · dsimp at h1 h2; subst h1; subst h2
        apply Step.mk (p := p.map Ext.base) (q := q.map Ext.base)
        simp only [R_y, List.mem_append]
        left; right
        exact (mem_zeroRules_iff (Ext.base B.z) _).2 ⟨Ext.base c, Or.inl rfl, rfl⟩
      · dsimp at h1 h2; subst h1; subst h2
        apply Step.mk (p := p.map Ext.base) (q := q.map Ext.base)
        simp only [R_y, List.mem_append]
        left; right
        exact (mem_zeroRules_iff (Ext.base B.z) _).2 ⟨Ext.base c, Or.inr rfl, rfl⟩

theorem Reduces.lift_base {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {B : BaseSystem Γ} {y : List Γ} {u v : List Γ}
    (h : Reduces (B.U ++ zeroRules Γ B.z) u v) :
    Reduces (R_y B y) (u.map Ext.base) (v.map Ext.base) := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail hst.lift_base

theorem R_y_zeroRules_sub {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : BaseSystem Γ) (y : List Γ) :
    ∀ r ∈ zeroRules (Ext Γ) (Ext.base B.z), r ∈ R_y B y := by
  intro r hr
  simp [R_y, hr]

theorem R_y_preserves_z {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {B : BaseSystem Γ} {y : List Γ} {u v : List (Ext Γ)}
    (h : Step (R_y B y) u v) (hz : Ext.base B.z ∈ u) : Ext.base B.z ∈ v := by
  cases h with
  | @mk p q l r hmem =>
    simp only [R_y, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hU | hZ) | (hX | hE)
    · rcases mem_liftSRS_iff.1 hU with ⟨l', r', hU', rfl, rfl⟩
      simp only [List.mem_append] at hz ⊢
      rcases hz with (hp | hl) | hq
      · exact Or.inl (Or.inl hp)
      · exfalso
        rw [List.mem_map] at hl
        rcases hl with ⟨g, hg, hge⟩
        injection hge with hgz
        subst hgz
        exact B.U_lhs_no_z _ hU' hg
      · exact Or.inr hq
    · rw [mem_zeroRules_iff] at hZ
      rcases hZ with ⟨c, _, hr⟩
      dsimp at hr; subst hr
      simp
    · cases hX
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hz ⊢
      rcases hz with (hp | (⟨_, hA⟩ | hB)) | hq
      · exact Or.inl (Or.inl hp)
      · cases hA
      · cases hB
      · exact Or.inr hq
    · cases hE
      simp

theorem list_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} (h : l₁.map f = l₂.map f) : l₁ = l₂ :=
  List.map_injective_iff.2 hf h

/-- If two lifted-`U` redexes overlap in `w`, they join in `R_y`. -/
theorem overlap_U_U_join {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {B : BaseSystem Γ} {y : List Γ}
    {p₁ q₁ p₂ q₂ : List (Ext Γ)} {l₁ r₁ l₂ r₂ : List Γ}
    (hU₁ : (l₁, r₁) ∈ B.U) (hU₂ : (l₂, r₂) ∈ B.U)
    (heq : p₁ ++ l₁.map Ext.base ++ q₁ = p₂ ++ l₂.map Ext.base ++ q₂)
    (h1 : p₁.length < p₂.length + (l₂.map Ext.base).length)
    (h2 : p₂.length < p₁.length + (l₁.map Ext.base).length) :
    ∃ z, Reduces (R_y B y) (p₁ ++ r₁.map Ext.base ++ q₁) z ∧
         Reduces (R_y B y) (p₂ ++ r₂.map Ext.base ++ q₂) z := by
  -- Extract the minimal overlap window `[min p₁.length p₂.length, max (p₁+l₁) (p₂+l₂))`
  -- Since `l₁.map Ext.base` and `l₂.map Ext.base` overlap, the entire window is `w₀.map Ext.base`!
  wlog hle : p₁.length ≤ p₂.length generalizing p₁ q₁ p₂ q₂ l₁ r₁ l₂ r₂
  · obtain ⟨z, hz1, hz2⟩ := this hU₂ hU₁ heq.symm h2 h1 (by omega)
    exact ⟨z, hz2, hz1⟩
  -- Now `p₁.length ≤ p₂.length < p₁.length + l₁.length`
  have hp : ∃ a, p₂ = p₁ ++ a := by
    have h' : p₁ ++ (l₁.map Ext.base ++ q₁) = p₂ ++ (l₂.map Ext.base ++ q₂) := by
      simpa [List.append_assoc] using heq
    rw [List.append_eq_append_iff] at h'
    rcases h' with ⟨a, ha, _⟩ | ⟨a, ha, _⟩
    · exact ⟨a, ha⟩
    · have : a = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length ha; simp at this; omega)
      subst this
      exact ⟨[], by simpa using ha.symm⟩
  rcases hp with ⟨a, rfl⟩
  have heq' : l₁.map Ext.base ++ q₁ = a ++ l₂.map Ext.base ++ q₂ := by
    have h' : p₁ ++ (l₁.map Ext.base ++ q₁) = p₁ ++ (a ++ l₂.map Ext.base ++ q₂) := by
      simpa [List.append_assoc] using heq
    exact List.append_cancel_left h'
  -- `a` is a prefix of `l₁.map Ext.base`
  have ha_len : a.length < l₁.length := by simp at h2; omega
  have ha_eq : a = (l₁.take a.length).map Ext.base := by
    have htake := congrArg (List.take a.length) heq'
    rw [List.take_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by simp),
        List.take_append_of_le_length (by omega), List.take_length] at htake
    simpa [List.map_take] using htake.symm
  set a' := l₁.take a.length
  -- Compare `l₁.length` vs `a.length + l₂.length`
  by_cases hcontain : a.length + l₂.length ≤ l₁.length
  · -- `l₂` is contained inside `l₁`
    have htake : l₁.map Ext.base = a ++ l₂.map Ext.base ++ (l₁.drop (a.length + l₂.length)).map Ext.base := by
      have hsub := congrArg (List.take l₁.length) heq'
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at hsub
      have hrhs : (a ++ l₂.map Ext.base ++ q₂).take l₁.length =
          a ++ l₂.map Ext.base ++ q₂.take (l₁.length - (a.length + l₂.length)) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]
        simp [List.length_append]
      rw [hrhs] at hsub
      have hdrop : q₂.take (l₁.length - (a.length + l₂.length)) =
          (l₁.drop (a.length + l₂.length)).map Ext.base := by
        have hd := congrArg (List.drop (a.length + l₂.length)) hsub
        rw [List.drop_append_of_le_length (by simp)] at hd
        have hd0 : (a ++ l₂.map Ext.base).drop (a.length + l₂.length) = [] :=
          List.drop_eq_nil_of_le (by simp)
        rw [hd0, List.nil_append] at hd
        simpa [List.map_drop] using hd.symm
      rw [← hdrop]
      exact hsub
    set c' := l₁.drop (a.length + l₂.length)
    have hl1_eq : l₁ = a' ++ l₂ ++ c' := by
      apply list_map_inj (f := Ext.base) (fun _ _ h => by injection h)
      simpa [List.map_append, ha_eq] using htake
    have hq2_eq : q₂ = c'.map Ext.base ++ q₁ := by
      have h' : (a ++ l₂.map Ext.base) ++ (c'.map Ext.base ++ q₁) = (a ++ l₂.map Ext.base) ++ q₂ := by
        rw [htake] at heq'
        simpa [List.append_assoc] using heq'
      exact (List.append_cancel_left h').symm
    have hs1 : Step (B.U ++ zeroRules Γ B.z) l₁ r₁ := by
      simpa using Step.mk (p := []) (q := []) (List.mem_append_left _ hU₁)
    have hs2 : Step (B.U ++ zeroRules Γ B.z) l₁ (a' ++ r₂ ++ c') := by
      rw [hl1_eq]
      exact Step.mk (p := a') (q := c') (List.mem_append_left _ hU₂)
    obtain ⟨w, hw1, hw2⟩ := B.T_confluent l₁ r₁ (a' ++ r₂ ++ c')
      (Relation.ReflTransGen.single hs1) (Relation.ReflTransGen.single hs2)
    refine ⟨p₁ ++ w.map Ext.base ++ q₁, ?_, ?_⟩
    · simpa [List.append_assoc] using (hw1.lift_base (y := y).append_right q₁).append_left p₁
    · rw [hq2_eq, ha_eq]
      have h2' := (hw2.lift_base (y := y).append_right q₁).append_left p₁
      simpa [List.map_append, List.append_assoc] using h2'
  · -- `l₂` extends past `l₁`: `l₁.length < a.length + l₂.length`
    set k := l₁.length - a.length
    set c' := l₂.drop k
    have hq1_eq : q₁ = c'.map Ext.base ++ q₂ := by
      have hd := congrArg (List.drop l₁.length) heq'
      rw [List.drop_append_of_le_length (by simp)] at hd
      have hlhs : (l₁.map Ext.base).drop l₁.length ++ q₁ = q₁ := by simp
      rw [hlhs] at hd
      have hrhs : (a ++ l₂.map Ext.base ++ q₂).drop l₁.length = c'.map Ext.base ++ q₂ := by
        rw [List.append_assoc, List.drop_append]
        have ha_le : a.length ≤ l₁.length := by omega
        have hdrop_a : a.drop l₁.length = [] := List.drop_eq_nil_of_le ha_le
        rw [hdrop_a, List.nil_append, List.drop_append_of_le_length (by simp; omega)]
        simp [c', k, List.map_drop]
      rw [hrhs] at hd
      exact hd
    have hw_eq : l₁ ++ c' = a' ++ l₂ := by
      apply list_map_inj (f := Ext.base) (fun _ _ h => by injection h)
      have h1' : (l₁ ++ c').map Ext.base ++ q₂ = (a' ++ l₂).map Ext.base ++ q₂ := by
        simpa [List.map_append, List.append_assoc, ha_eq, hq1_eq] using heq'
      exact List.append_cancel_right h1'
    have hs1 : Step (B.U ++ zeroRules Γ B.z) (l₁ ++ c') (r₁ ++ c') := by
      simpa using Step.mk (p := []) (q := c') (List.mem_append_left _ hU₁)
    have hs2 : Step (B.U ++ zeroRules Γ B.z) (l₁ ++ c') (a' ++ r₂) := by
      rw [hw_eq]
      simpa using Step.mk (p := a') (q := []) (List.mem_append_left _ hU₂)
    obtain ⟨w, hw1, hw2⟩ := B.T_confluent (l₁ ++ c') (r₁ ++ c') (a' ++ r₂)
      (Relation.ReflTransGen.single hs1) (Relation.ReflTransGen.single hs2)
    refine ⟨p₁ ++ w.map Ext.base ++ q₂, ?_, ?_⟩
    · rw [hq1_eq]
      have h1' := (hw1.lift_base (y := y).append_right q₂).append_left p₁
      simpa [List.map_append, List.append_assoc] using h1'
    · rw [ha_eq]
      have h2' := (hw2.lift_base (y := y).append_right q₂).append_left p₁
      simpa [List.map_append, List.append_assoc] using h2'

/-- Ordinary confluence of `R_y` (before adding commutation `C`). -/
theorem R_y_confluent {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : BaseSystem Γ) (y : List Γ)
    (hy_dollar : Reduces (B.U ++ zeroRules Γ B.z) (y ++ [B.dollar]) [B.z]) :
    Confluent (R_y B y) := by
  apply newman_step (R_y_strictlyLengthReducing B y)
  intro w u v hu hv
  by_cases hz : Ext.base B.z ∈ w
  · exact ⟨[Ext.base B.z],
      reduces_to_z_of_mem (R_y_zeroRules_sub B y) (R_y_preserves_z hu hz),
      reduces_to_z_of_mem (R_y_zeroRules_sub B y) (R_y_preserves_z hv hz)⟩
  · rcases Step.iff.1 hu with ⟨p₁, q₁, l₁, r₁, hr₁, rfl, rfl⟩
    rcases Step.iff.1 hv with ⟨p₂, q₂, l₂, r₂, hr₂, heq, rfl⟩
    have hl₁_no_z : Ext.base B.z ∉ l₁ := fun h => hz (by simp [h])
    have hl₂_no_z : Ext.base B.z ∉ l₂ := fun h => hz (by rw [heq]; simp [h])
    have hlen₁ : 0 < l₁.length := by have := R_y_strictlyLengthReducing B y _ hr₁; dsimp at this; omega
    have hlen₂ : 0 < l₂.length := by have := R_y_strictlyLengthReducing B y _ hr₂; dsimp at this; omega
    rcases two_occurrences_cases heq with ⟨m, hp₂, hq₁⟩ | ⟨m, hp₁, hq₂⟩ | ⟨hov₁, hov₂⟩
    · exact disjoint_join_lr hr₁ hr₂ hp₂ hq₁
    · obtain ⟨z, hz1, hz2⟩ := disjoint_join_lr hr₂ hr₁ hp₁ hq₂
      exact ⟨z, hz2, hz1⟩
    · -- Overlapping, and neither rule is a zeroRule!
      have not_zero : ∀ l r, (l, r) ∈ R_y B y → Ext.base B.z ∉ l →
          (l, r) ∈ liftSRS B.U ∨
          (l = List.replicate y.length Ext.A ++ [Ext.B] ∧ r = y.map Ext.base) ∨
          (l = [Ext.B, Ext.base B.dollar] ∧ r = [Ext.base B.z]) := by
        intro l r hmem hnz
        simp only [R_y, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (hU | hZ) | (hX | hE)
        · exact Or.inl hU
        · exfalso
          rw [mem_zeroRules_iff] at hZ
          rcases hZ with ⟨c, h1 | h1, _⟩ <;> dsimp at h1 <;> subst h1 <;> exact hnz (by simp)
        · exact Or.inr (Or.inl (Prod.mk.inj hX))
        · exact Or.inr (Or.inr (Prod.mk.inj hE))
      -- Helper: impossible overlap between `liftSRS B.U` and `X`
      have no_U_X : ∀ l' r', (l', r') ∈ B.U →
          ∀ x, x ∈ l'.map Ext.base → x ∈ List.replicate y.length Ext.A ++ [Ext.B] → False := by
        intro l' r' _ x hx1 hx2
        rw [List.mem_map] at hx1
        rcases hx1 with ⟨g, _, rfl⟩
        simp at hx2
      -- Helper: impossible overlap between `liftSRS B.U` and `E`
      have no_U_E : ∀ pa qa pb qb l' r', (l', r') ∈ B.U →
          pa ++ l'.map Ext.base ++ qa = pb ++ [Ext.B, Ext.base B.dollar] ++ qb →
          pa.length < pb.length + 2 → pb.length < pa.length + (l'.map Ext.base).length → False := by
        intro pa qa pb qb l' r' hU' h' hlt1 hlt2
        simp only [List.length_map] at hlt2
        have hl'_pos : 0 < l'.length := by have := B.U_lr _ hU'; dsimp at this; omega
        -- `pb.length` has `Ext.B`, which is not in `l'.map Ext.base`, so `pb.length < pa.length`!
        have hlt_pb : pb.length < pa.length := by
          by_contra hge
          have hle' : pa.length ≤ pb.length := by omega
          have hget := congrArg (fun s => s[pb.length]?) h'
          rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right hle',
              List.getElem?_append_left (by simp),
              List.getElem?_append_right (le_refl _)] at hget
          simp only [Nat.sub_self, List.getElem?_cons_zero] at hget
          have hmemB : Ext.B ∈ l'.map Ext.base := List.mem_of_getElem? hget
          simp at hmemB
        -- Hence `pa.length = pb.length + 1`, so `l'.head? = some B.dollar`!
        have hpa_eq : pa.length = pb.length + 1 := by omega
        have hget := congrArg (fun s => s[pa.length]?) h'
        rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (le_refl _),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by omega)] at hget
        simp only [Nat.sub_self, hpa_eq, Nat.add_sub_cancel_left,
          List.getElem?_cons_succ, List.getElem?_cons_zero] at hget
        cases hl' : l' with
        | nil =>
          have := B.U_lr _ hU'; dsimp at this; rw [hl'] at this; simp at this
        | cons g gs =>
          rw [hl'] at hget
          simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hget
          injection hget with hgd
          exact B.U_lhs_no_dollar_head _ hU' (by simp [hl', hgd])
      -- Helper: `X` and `E` overlap joins at `[Ext.base B.z]`
      have join_X_E : ∀ pa qa pb qb,
          pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa =
            pb ++ [Ext.B, Ext.base B.dollar] ++ qb →
          pa.length < pb.length + 2 →
          pb.length < pa.length + (List.replicate y.length (Ext.A : Ext Γ) ++ [Ext.B]).length →
          ∃ z, Reduces (R_y B y) (pa ++ y.map Ext.base ++ qa) z ∧
               Reduces (R_y B y) (pb ++ [Ext.base B.z] ++ qb) z := by
        intro pa qa pb qb h' hlt1 hlt2
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hlt2
        -- `pb.length` must equal `pa.length + y.length`
        have hpb_eq : pb.length = pa.length + y.length := by
          by_contra hne
          by_cases hlt_pb : pb.length < pa.length
          · have hpa1 : pa.length = pb.length + 1 := by omega
            have hget := congrArg (fun s => s[pa.length]?) h'
            have hl : (pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa)[pa.length]? =
                (List.replicate y.length Ext.A ++ [Ext.B])[0]? := by
              rw [List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _), Nat.sub_self]
            have hr : (pb ++ [Ext.B, Ext.base B.dollar] ++ qb)[pa.length]? = some (Ext.base B.dollar) := by
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
              simp [hpa1]
            rw [hl, hr] at hget
            have hmem := List.mem_of_getElem? hget
            simp at hmem
          · have hget := congrArg (fun s => s[pb.length]?) h'
            have hl : (pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa)[pb.length]? = some Ext.A := by
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                  List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
              simp [show pb.length - pa.length < y.length by omega]
            have hr : (pb ++ [Ext.B, Ext.base B.dollar] ++ qb)[pb.length]? = some Ext.B := by
              rw [List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]
              simp
            rw [hl, hr] at hget
            cases hget
        have hqa : qa = Ext.base B.dollar :: qb := by
          have hd := congrArg (List.drop (pb.length + 1)) h'
          have hlhs : (pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa).drop (pb.length + 1) = qa := by
            rw [List.drop_append_of_le_length (by simp; omega)]
            have hd0 : (pa ++ (List.replicate y.length (Ext.A : Ext Γ) ++ [Ext.B])).drop (pb.length + 1) = [] :=
              List.drop_eq_nil_of_le (by simp; omega)
            rw [hd0, List.nil_append]
          have hrhs : (pb ++ [Ext.B, Ext.base B.dollar] ++ qb).drop (pb.length + 1) =
              Ext.base B.dollar :: qb := by
            rw [List.append_assoc, List.drop_append]
            have hd0 : pb.drop (pb.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hd0, List.nil_append]
            simp
          rw [hlhs, hrhs] at hd
          exact hd
        refine ⟨[Ext.base B.z], ?_, reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)⟩
        rw [hqa]
        have hstep : Reduces (R_y B y) ((y ++ [B.dollar]).map Ext.base) [Ext.base B.z] :=
          hy_dollar.lift_base
        have h1' : Reduces (R_y B y) (pa ++ (y ++ [B.dollar]).map Ext.base ++ qb)
            (pa ++ [Ext.base B.z] ++ qb) := by
          simpa [List.append_assoc] using (hstep.append_right qb).append_left pa
        have h2' : Reduces (R_y B y) (pa ++ [Ext.base B.z] ++ qb) [Ext.base B.z] :=
          reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)
        simpa [List.map_append, List.append_assoc] using h1'.trans h2'
      -- Now dispatch on the 3 × 3 cases
      rcases not_zero l₁ r₁ hr₁ hl₁_no_z with h1U | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases not_zero l₂ r₂ hr₂ hl₂_no_z with h2U | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases mem_liftSRS_iff.1 h1U with ⟨l₁', r₁', hU₁', rfl, rfl⟩
        rcases mem_liftSRS_iff.1 h2U with ⟨l₂', r₂', hU₂', rfl, rfl⟩
        exact overlap_U_U_join hU₁' hU₂' heq hov₁ hov₂
      · rcases mem_liftSRS_iff.1 h1U with ⟨l₁', r₁', hU₁', rfl, rfl⟩
        obtain ⟨x, hx1, hx2⟩ := overlap_exists_common heq hlen₁ hlen₂ hov₁ hov₂
        exact False.elim (no_U_X l₁' r₁' hU₁' x hx1 hx2)
      · rcases mem_liftSRS_iff.1 h1U with ⟨l₁', r₁', hU₁', rfl, rfl⟩
        exact False.elim (no_U_E p₁ q₁ p₂ q₂ l₁' r₁' hU₁' heq hov₁ hov₂)
      · rcases mem_liftSRS_iff.1 h2U with ⟨l₂', r₂', hU₂', rfl, rfl⟩
        obtain ⟨x, hx1, hx2⟩ := overlap_exists_common heq hlen₁ hlen₂ hov₁ hov₂
        exact False.elim (no_U_X l₂' r₂' hU₂' x hx2 hx1)
      · -- `(X, X)` overlap must have `p₁ = p₂` since `Ext.B` is at the end and `Ext.A` elsewhere
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hov₁ hov₂
        have hp_eq : p₁.length = p₂.length := by
          have aux : ∀ pa qa pb qb : List (Ext Γ),
              pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa =
              pb ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qb →
              pa.length < pb.length → pb.length < pa.length + (y.length + 1) → False := by
            intro pa qa pb qb h' hlt hlt'
            have hget := congrArg (fun s => s[pa.length + y.length]?) h'
            have hl : (pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa)[pa.length + y.length]? = some Ext.B := by
              rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
              simp [List.getElem?_append_right]
            have hr : (pb ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qb)[pa.length + y.length]? = some Ext.A := by
              rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by omega),
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_replicate]
              simp [show pa.length + y.length - pb.length < y.length by omega]
            rw [hl, hr] at hget
            cases hget
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact aux p₁ q₁ p₂ q₂ heq hlt hov₂
          · exact aux p₂ q₂ p₁ q₁ heq.symm hgt hov₁
        have hpeq : p₁ = p₂ := by
          have := congrArg (List.take p₁.length) heq
          rw [List.take_append_of_le_length (by simp), List.take_append_of_le_length (by omega),
              List.take_length, hp_eq,
              List.take_append_of_le_length (by simp), List.take_append_of_le_length (by omega),
              List.take_length] at this
          exact this
        subst hpeq
        have hqeq : q₁ = q₂ := by
          have h' : p₁ ++ ((List.replicate y.length Ext.A ++ [Ext.B]) ++ q₁) =
              p₁ ++ ((List.replicate y.length Ext.A ++ [Ext.B]) ++ q₂) := by
            simpa [List.append_assoc] using heq
          exact List.append_cancel_left (List.append_cancel_left h')
        subst hqeq
        exact ⟨_, .refl, .refl⟩
      · exact join_X_E p₁ q₁ p₂ q₂ heq hov₁ hov₂
      · rcases mem_liftSRS_iff.1 h2U with ⟨l₂', r₂', hU₂', rfl, rfl⟩
        exact False.elim (no_U_E p₂ q₂ p₁ q₁ l₂' r₂' hU₂' heq.symm hov₂ hov₁)
      · obtain ⟨z, hz1, hz2⟩ := join_X_E p₂ q₂ p₁ q₁ heq.symm hov₂ hov₁
        exact ⟨z, hz2, hz1⟩
      · -- `(E, E)` both have `Ext.base B.z` in RHS!
        exact ⟨[Ext.base B.z],
          reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp),
          reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)⟩

/-! ### Canonical Commutation Sorting (`canonR`) and `R_y_confluentModC_iff` -/

def insertR {α : Type*} [DecidableEq α] (a b : α) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if x = b ∧ y = a then a :: insertR a b b ys else x :: y :: ys

def canonR {α : Type*} [DecidableEq α] (a b : α) : List α → List α
  | [] => []
  | x :: xs => insertR a b x (canonR a b xs)

theorem insertR_ne_b {α : Type*} [DecidableEq α] {a b x : α} (hx : x ≠ b) (ys : List α) :
    insertR a b x ys = x :: ys := by
  cases ys with
  | nil => rfl
  | cons y ys => simp [insertR, hx]

theorem insertR_b_cons_ne_a {α : Type*} [DecidableEq α] {a b y : α} (hy : y ≠ a) (ys : List α) :
    insertR a b b (y :: ys) = b :: y :: ys := by
  simp [insertR, hy]

theorem insertR_commEq {α : Type*} [DecidableEq α] (a b x : α) (ys : List α) :
    CommEq a b (x :: ys) (insertR a b x ys) := by
  induction ys generalizing x with
  | nil => exact .refl
  | cons y ys ih =>
    unfold insertR
    split_ifs with h
    · rcases h with ⟨hxb, hya⟩
      rw [hxb, hya]
      have h1 : CommStep a b (b :: a :: ys) (a :: b :: ys) := by
        simpa using CommStep.ba ([] : List α) ys
      have h2 : CommEq a b (a :: b :: ys) (a :: insertR a b b ys) := by
        simpa using (ih b).append_left [a]
      exact (Relation.ReflTransGen.single h1).trans h2
    · exact .refl

theorem commEq_canonR {α : Type*} [DecidableEq α] (a b : α) (w : List α) :
    CommEq a b w (canonR a b w) := by
  induction w with
  | nil => exact .refl
  | cons x xs ih =>
    have h1 : CommEq a b (x :: xs) (x :: canonR a b xs) := by
      simpa using ih.append_left [x]
    exact h1.trans (insertR_commEq a b x (canonR a b xs))

theorem insertR_swap {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) (ys : List α) :
    insertR a b a (insertR a b b ys) = insertR a b b (insertR a b a ys) := by
  rw [insertR_ne_b hab, insertR_ne_b hab]
  simp [insertR]

theorem canonR_commStep {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {u v : List α}
    (h : CommStep a b u v) : canonR a b u = canonR a b v := by
  cases h with
  | ab p q =>
    induction p with
    | nil =>
      simp only [List.nil_append, List.cons_append, canonR]
      exact insertR_swap a b hab (canonR a b q)
    | cons x xs ih =>
      simp only [List.cons_append, canonR] at ih ⊢
      rw [ih]
  | ba p q =>
    induction p with
    | nil =>
      simp only [List.nil_append, List.cons_append, canonR]
      exact (insertR_swap a b hab (canonR a b q)).symm
    | cons x xs ih =>
      simp only [List.cons_append, canonR] at ih ⊢
      rw [ih]

theorem canonR_commEq {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {u v : List α}
    (h : CommEq a b u v) : canonR a b u = canonR a b v := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (canonR_commStep hab hstep)

theorem canonR_append_no_b {α : Type*} [DecidableEq α] {a b : α} {l q : List α} (hl : b ∉ l) :
    canonR a b (l ++ q) = l ++ canonR a b q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hl
    simp only [List.cons_append, canonR, ih hl.2, insertR_ne_b (Ne.symm hl.1)]

theorem insertR_head_ne_a {α : Type*} [DecidableEq α] {a b x c : α} (hc : c ≠ a) (s : List α) :
    insertR a b x (c :: s) = x :: c :: s := by
  unfold insertR
  simp [hc]

theorem CommEq.middle {α : Type*} {a b : α} {p₁ p₂ q₁ q₂ : List α} (r : List α)
    (hp : CommEq a b p₁ p₂) (hq : CommEq a b q₁ q₂) :
    CommEq a b (p₁ ++ r ++ q₁) (p₂ ++ r ++ q₂) :=
  ((hp.append_right r).append_right q₁).trans (hq.append_left (p₂ ++ r))

theorem insertR_append_cons_ne_a {α : Type*} [DecidableEq α] {a b x c : α} (hc : c ≠ a)
    (s t : List α) :
    insertR a b x (s ++ c :: t) = insertR a b x s ++ c :: t := by
  induction s generalizing x with
  | nil =>
    simp [insertR, hc]
  | cons y ys ih =>
    unfold insertR
    split_ifs with h
    · rcases h with ⟨hxb, hya⟩
      rw [hxb, hya]
      simp [ih]
    · simp [insertR, h]

theorem canonR_append_cons_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hc_a : c ≠ a) (hc_b : c ≠ b) (p q : List α) :
    canonR a b (p ++ c :: q) = canonR a b p ++ c :: canonR a b q := by
  induction p with
  | nil =>
    simp [canonR, insertR_ne_b hc_b]
  | cons x xs ih =>
    simp only [List.cons_append, canonR] at ih ⊢
    rw [ih, insertR_append_cons_ne_a hc_a]

theorem insertR_append_b {α : Type*} [DecidableEq α] {a b x : α} (hab : a ≠ b) (s : List α) :
    insertR a b x (s ++ [b]) = insertR a b x s ++ [b] := by
  induction s generalizing x with
  | nil =>
    by_cases hxb : x = b
    · subst hxb; simp [insertR, hab.symm]
    · simp [insertR_ne_b hxb]
  | cons y ys ih =>
    unfold insertR
    split_ifs with h
    · rcases h with ⟨hxb, hya⟩
      rw [hxb, hya]
      simp [ih]
    · simp [insertR, h]

theorem canonR_append_b {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (p : List α) :
    canonR a b (p ++ [b]) = canonR a b p ++ [b] := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, canonR] at ih ⊢
    rw [ih, insertR_append_b hab]

theorem canonR_append_b_cons_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hc_a : c ≠ a) (hc_b : c ≠ b) (p q : List α) :
    canonR a b (p ++ [b, c] ++ q) = canonR a b p ++ [b, c] ++ canonR a b q := by
  have h1 : p ++ [b, c] ++ q = (p ++ [b]) ++ c :: q := by simp [List.append_assoc]
  rw [h1, canonR_append_cons_ne hc_a hc_b, canonR_append_b hab]
  simp [List.append_assoc]

theorem insertR_b_replicate_a {α : Type*} [DecidableEq α] (a b : α) (n : ℕ) (t : List α)
    (ht : t.head? ≠ some a) :
    insertR a b b (List.replicate n a ++ t) = List.replicate n a ++ b :: t := by
  induction n with
  | zero =>
    cases t with
    | nil => rfl
    | cons c cs =>
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at ht
      simp [insertR, ht]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    simp [insertR, ih]

/-- Decompose any list into leading `a`'s and a tail not starting with `a`. -/
theorem split_leading_a {α : Type*} [DecidableEq α] (a : α) (s : List α) :
    ∃ n t, s = List.replicate n a ++ t ∧ t.head? ≠ some a := by
  induction s with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      rcases ih with ⟨n, t, rfl, ht⟩
      exact ⟨n + 1, t, by simp [List.replicate_succ], ht⟩
    · exact ⟨0, x :: xs, rfl, by simp [hxa]⟩

theorem commStep_swap {α : Type*} {a b : α} {u v : List α} (h : CommStep a b u v) :
    CommStep b a u v := by
  cases h with
  | ab p q => exact .ba p q
  | ba p q => exact .ab p q

theorem commEq_swap {α : Type*} {a b : α} {u v : List α} (h : CommEq a b u v) :
    CommEq b a u v := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail (commStep_swap hst)

theorem commEq_of_pure_base {Γ : Type*} {d : Γ} {u v : List (Ext Γ)}
    (hu : ∀ x ∈ u, ∃ g, x = Ext.base g) (h : CommEq (Ext.base d) Ext.B u v) : u = v := by
  induction h with
  | refl => rfl
  | @tail b c _ hst ih =>
    subst ih
    cases hst with
    | ab p q =>
      exfalso
      obtain ⟨g, hg⟩ := hu Ext.B (by simp)
      cases hg
    | ba p q =>
      exfalso
      obtain ⟨g, hg⟩ := hu Ext.B (by simp)
      cases hg

theorem step_R_y_of_pure_base {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {B : BaseSystem Γ} {y : List Γ} {u : List Γ} {v : List (Ext Γ)}
    (h : Step (R_y B y) (u.map Ext.base) v) :
    ∃ v' : List Γ, v = v'.map Ext.base ∧ Step (B.U ++ zeroRules Γ B.z) u v' := by
  rcases Step.iff.1 h with ⟨p, q, l, r, hmem, heq, rfl⟩
  have hp : ∃ p' : List Γ, p = p'.map Ext.base := by
    have htake := congrArg (List.take p.length) heq
    rw [List.take_append_of_le_length (by simp), List.take_append_of_le_length (le_refl _),
        List.take_length] at htake
    exact ⟨u.take p.length, by simpa [List.map_take] using htake.symm⟩
  have hq : ∃ q' : List Γ, q = q'.map Ext.base := by
    have hdrop := congrArg (List.drop (p.length + l.length)) heq
    rw [List.drop_append_of_le_length (by simp)] at hdrop
    have hd0 : (p ++ l).drop (p.length + l.length) = [] := List.drop_eq_nil_of_le (by simp)
    rw [hd0, List.nil_append] at hdrop
    exact ⟨u.drop (p.length + l.length), by simpa [List.map_drop] using hdrop.symm⟩
  rcases hp with ⟨p', rfl⟩
  rcases hq with ⟨q', rfl⟩
  simp only [R_y, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (hU | hZ) | (hX | hE)
  · rcases mem_liftSRS_iff.1 hU with ⟨l', r', hU', rfl, rfl⟩
    have hu_eq : u = p' ++ l' ++ q' := by
      apply list_map_inj (f := Ext.base) (fun _ _ h => by injection h)
      simpa [List.map_append] using heq
    refine ⟨p' ++ r' ++ q', by simp [List.map_append], ?_⟩
    rw [hu_eq]
    exact Step.mk (List.mem_append_left _ hU')
  · rw [mem_zeroRules_iff] at hZ
    rcases hZ with ⟨c, h1 | h1, h2⟩ <;> dsimp at h1 h2 <;> subst h1 <;> subst h2
    · have hc : ∃ c' : Γ, c = Ext.base c' := by
        have hmem_u : c ∈ u.map Ext.base := by rw [heq]; simp
        rw [List.mem_map] at hmem_u
        rcases hmem_u with ⟨c', _, rfl⟩
        exact ⟨c', rfl⟩
      rcases hc with ⟨c', rfl⟩
      have hu_eq : u = p' ++ [c', B.z] ++ q' := by
        apply list_map_inj (f := Ext.base) (fun _ _ h => by injection h)
        simpa [List.map_append] using heq
      refine ⟨p' ++ [B.z] ++ q', by simp [List.map_append], ?_⟩
      rw [hu_eq]
      exact Step.mk (List.mem_append_right _ ((mem_zeroRules_iff B.z _).2 ⟨c', Or.inl rfl, rfl⟩))
    · have hc : ∃ c' : Γ, c = Ext.base c' := by
        have hmem_u : c ∈ u.map Ext.base := by rw [heq]; simp
        rw [List.mem_map] at hmem_u
        rcases hmem_u with ⟨c', _, rfl⟩
        exact ⟨c', rfl⟩
      rcases hc with ⟨c', rfl⟩
      have hu_eq : u = p' ++ [B.z, c'] ++ q' := by
        apply list_map_inj (f := Ext.base) (fun _ _ h => by injection h)
        simpa [List.map_append] using heq
      refine ⟨p' ++ [B.z] ++ q', by simp [List.map_append], ?_⟩
      rw [hu_eq]
      exact Step.mk (List.mem_append_right _ ((mem_zeroRules_iff B.z _).2 ⟨c', Or.inr rfl, rfl⟩))
  · cases hX
    exfalso
    have hB : Ext.B ∈ u.map Ext.base := by rw [heq]; simp
    simp at hB
  · cases hE
    exfalso
    have hB : Ext.B ∈ u.map Ext.base := by rw [heq]; simp
    simp at hB

theorem quotReduces_R_y_of_pure_base {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {B : BaseSystem Γ} {y : List Γ} {u : List Γ} {v : List (Ext Γ)}
    (h : QuotReduces (R_y B y) (Ext.base B.d) Ext.B (u.map Ext.base) v) :
    ∃ v' : List Γ, v = v'.map Ext.base ∧ Reduces (B.U ++ zeroRules Γ B.z) u v' := by
  induction h with
  | refl => exact ⟨u, rfl, .refl⟩
  | @tail b c _ hq ih =>
    rcases ih with ⟨b', rfl, hub'⟩
    rcases hq with ⟨u', v', hc1, hst, hc2⟩
    have hu' : b'.map Ext.base = u' :=
      commEq_of_pure_base (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨g, _, rfl⟩; exact ⟨g, rfl⟩) hc1
    subst hu'
    obtain ⟨v'', rfl, hst'⟩ := step_R_y_of_pure_base hst
    have hv' : v''.map Ext.base = c :=
      commEq_of_pure_base (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨g, _, rfl⟩; exact ⟨g, rfl⟩) hc2
    subst hv'
    exact ⟨v'', rfl, hub'.tail hst'⟩

theorem R_y_z_irreducible {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {B : BaseSystem Γ} {y : List Γ} {v : List (Ext Γ)}
    (h : QuotStep (R_y B y) (Ext.base B.d) Ext.B [Ext.base B.z] v) : False := by
  rcases h with ⟨u', v', hc1, hst, _⟩
  have hu' : [Ext.base B.z] = u' :=
    commEq_of_pure_base (fun x hx => by simp at hx; subst hx; exact ⟨B.z, rfl⟩) hc1
  subst hu'
  obtain ⟨v'', _, hst'⟩ := step_R_y_of_pure_base (u := [B.z]) hst
  rcases Step.iff.1 hst' with ⟨p, q, l, r, hmem, heq, _⟩
  rw [List.mem_append] at hmem
  rcases hmem with hU | hZ
  · have hl_pos : 0 < l.length := by have := B.U_lr _ hU; dsimp at this; omega
    have hlen := congrArg List.length heq
    simp only [List.length_singleton, List.length_append] at hlen
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0; subst hq0
    simp only [List.nil_append, List.append_nil] at heq
    exact B.U_lhs_no_z _ hU (by rw [← heq]; simp)
  · rw [mem_zeroRules_iff] at hZ
    rcases hZ with ⟨c, h1 | h1, _⟩ <;> dsimp at h1 <;> subst h1 <;>
    · have hlen := congrArg List.length heq; simp at hlen; omega

/-- Main Theorem of Part B: Perturbation Equivalence Modulo `C = {d B ↔ B d}`. -/
theorem R_y_confluentModC_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : BaseSystem Γ) (y : List Γ) (hy_ne : y ≠ [])
    (hy_dollar : Reduces (B.U ++ zeroRules Γ B.z) (y ++ [B.dollar]) [B.z]) :
    ConfluentModC (R_y B y) (Ext.base B.d) Ext.B ↔
      ∀ n : ℕ, Reduces (B.U ++ zeroRules Γ B.z) (y ++ List.replicate n B.d ++ [B.dollar]) [B.z] := by
  have hdB : (Ext.base B.d : Ext Γ) ≠ Ext.B := by intro h; cases h
  have hdollar_d : (Ext.base B.dollar : Ext Γ) ≠ Ext.base B.d := fun h => by
    injection h with h'; exact B.hd_dollar h'.symm
  have hdollar_B : (Ext.base B.dollar : Ext Γ) ≠ Ext.B := by intro h; cases h
  have hA_d : (Ext.A : Ext Γ) ≠ Ext.base B.d := by intro h; cases h
  have hA_B : (Ext.A : Ext Γ) ≠ Ext.B := by intro h; cases h
  have hconf : Confluent (R_y B y) := R_y_confluent B y hy_dollar
  constructor
  · -- `(→)` direction
    intro hmod n
    let w : List (Ext Γ) :=
      List.replicate y.length Ext.A ++ [Ext.B] ++ List.replicate n (Ext.base B.d) ++ [Ext.base B.dollar]
    have hstep1 : Step (R_y B y) w
        (y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ [Ext.base B.dollar]) := by
      have hr : (List.replicate y.length Ext.A ++ [Ext.B], y.map Ext.base) ∈ R_y B y := by
        simp [R_y]
      simpa [w, List.append_assoc] using
        Step.mk (p := []) (q := List.replicate n (Ext.base B.d) ++ [Ext.base B.dollar]) hr
    have hcomm2 : CommEq (Ext.base B.d) Ext.B w
        (List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B, Ext.base B.dollar]) := by
      have h1 := commEq_b_replicate_a (Ext.base B.d) Ext.B n
      have h2 := (h1.append_right [Ext.base B.dollar]).append_left (List.replicate y.length Ext.A)
      simpa [w, List.append_assoc] using h2
    have hstep2 : Step (R_y B y)
        (List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B, Ext.base B.dollar])
        (List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.base B.z]) := by
      have hr : ([Ext.B, Ext.base B.dollar], [Ext.base B.z]) ∈ R_y B y := by simp [R_y]
      simpa only [List.append_nil] using
        Step.mk (p := List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d)) (q := []) hr
    have hred2 : QuotReduces (R_y B y) (Ext.base B.d) Ext.B w [Ext.base B.z] :=
      Relation.ReflTransGen.head ⟨_, _, hcomm2, hstep2, .refl⟩
        (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)).to_quotReduces
    obtain ⟨z₁, z₂, hz₁, hz₂, hzeq⟩ :=
      hmod w _ [Ext.base B.z] (Relation.ReflTransGen.single hstep1.to_quotStep) hred2
    have hz₂_eq : z₂ = [Ext.base B.z] := by
      cases Relation.ReflTransGen.cases_head hz₂ with
      | inl heq => exact heq.symm
      | inr h => rcases h with ⟨v, hv, _⟩; exact False.elim (R_y_z_irreducible hv)
    subst hz₂_eq
    have hz₁_eq : z₁ = [Ext.base B.z] :=
      (commEq_of_pure_base (fun x hx => by simp at hx; subst hx; exact ⟨B.z, rfl⟩) hzeq.symm).symm
    subst hz₁_eq
    have hmap : y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ [Ext.base B.dollar] =
        (y ++ List.replicate n B.d ++ [B.dollar]).map Ext.base := by
      simp [List.map_append, List.map_replicate]
    rw [hmap] at hz₁
    obtain ⟨v', hv', hred⟩ := quotReduces_R_y_of_pure_base hz₁
    have hv'' : v' = [B.z] := by
      apply list_map_inj (f := Ext.base) (fun _ _ h => by injection h)
      simpa using hv'.symm
    subst hv''
    exact hred
  · -- `(←)` direction
    intro hall
    apply newman_quot (R_y_strictlyLengthReducing B y)
    intro w u v hu hv
    rcases hu with ⟨w₁, u', hcw₁, hsu, hcu⟩
    rcases hv with ⟨w₂, v', hcw₂, hsv, hcv⟩
    -- Reduce to joining `u'` and `v'` from `CommEq w₁ w₂`, `Step w₁ u'`, `Step w₂ v'`
    suffices hjoin : ∃ z₁ z₂, QuotReduces (R_y B y) (Ext.base B.d) Ext.B u' z₁ ∧
        QuotReduces (R_y B y) (Ext.base B.d) Ext.B v' z₂ ∧ CommEq (Ext.base B.d) Ext.B z₁ z₂ by
      rcases hjoin with ⟨z₁, z₂, hu'z₁, hv'z₂, hzz⟩
      obtain ⟨z₁', huz₁', hz₁'⟩ := QuotReduces.of_comm_left hcu.symm hu'z₁
      obtain ⟨z₂', hvz₂', hz₂'⟩ := QuotReduces.of_comm_left hcv.symm hv'z₂
      exact ⟨z₁', z₂', huz₁', hvz₂', (hz₁'.trans hzz).trans hz₂'.symm⟩
    have hc12 : CommEq (Ext.base B.d) Ext.B w₁ w₂ := hcw₁.symm.trans hcw₂
    by_cases hz : Ext.base B.z ∈ w₁
    · have hz2 : Ext.base B.z ∈ w₂ := (hc12.mem_iff _).1 hz
      exact ⟨[Ext.base B.z], [Ext.base B.z],
        (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (R_y_preserves_z hsu hz)).to_quotReduces,
        (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (R_y_preserves_z hsv hz2)).to_quotReduces,
        .refl⟩
    · have hz2 : Ext.base B.z ∉ w₂ := fun h => hz ((hc12.mem_iff _).2 h)
      rcases Step.iff.1 hsu with ⟨p₁, q₁, l₁, r₁, hr₁, hw₁_eq, rfl⟩
      rcases Step.iff.1 hsv with ⟨p₂, q₂, l₂, r₂, hr₂, hw₂_eq, rfl⟩
      subst hw₁_eq; subst hw₂_eq
      have hl₁_nz : Ext.base B.z ∉ l₁ := fun h => hz (by simp [h])
      have hl₂_nz : Ext.base B.z ∉ l₂ := fun h => hz2 (by simp [h])
      have classify : ∀ l r, (l, r) ∈ R_y B y → Ext.base B.z ∉ l →
          (l, r) ∈ liftSRS B.U ∨
          (l = List.replicate y.length Ext.A ++ [Ext.B] ∧ r = y.map Ext.base) ∨
          (l = [Ext.B, Ext.base B.dollar] ∧ r = [Ext.base B.z]) := by
        intro l r hmem hnz
        simp only [R_y, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (hU | hZ) | (hX | hE)
        · exact Or.inl hU
        · exfalso
          rw [mem_zeroRules_iff] at hZ
          rcases hZ with ⟨c, h1 | h1, _⟩ <;> dsimp at h1 <;> subst h1 <;> exact hnz (by simp)
        · exact Or.inr (Or.inl (Prod.mk.inj hX))
        · exact Or.inr (Or.inr (Prod.mk.inj hE))
      -- Helper: if both `u_act` and `v_act` arise from `Step R_y W _` for a common `W`, they join by `hconf`!
      have join_via_common : ∀ W u_act v_act,
          Step (R_y B y) W u_act → Step (R_y B y) W v_act →
          CommEq (Ext.base B.d) Ext.B (p₁ ++ r₁ ++ q₁) u_act →
          CommEq (Ext.base B.d) Ext.B (p₂ ++ r₂ ++ q₂) v_act →
          ∃ z₁ z₂, QuotReduces (R_y B y) (Ext.base B.d) Ext.B (p₁ ++ r₁ ++ q₁) z₁ ∧
            QuotReduces (R_y B y) (Ext.base B.d) Ext.B (p₂ ++ r₂ ++ q₂) z₂ ∧
            CommEq (Ext.base B.d) Ext.B z₁ z₂ := by
        intro W u_act v_act hW1 hW2 hcu' hcv'
        obtain ⟨z, hz1, hz2⟩ := hconf W u_act v_act
          (Relation.ReflTransGen.single hW1) (Relation.ReflTransGen.single hW2)
        obtain ⟨z₁, huz₁, hz₁z⟩ := QuotReduces.of_comm_left hcu' hz1.to_quotReduces
        obtain ⟨z₂, hvz₂, hz₂z⟩ := QuotReduces.of_comm_left hcv' hz2.to_quotReduces
        exact ⟨z₁, z₂, huz₁, hvz₂, hz₁z.trans hz₂z.symm⟩
      -- Helper: `U`-step transfers to `canonR (Ext.base B.d) Ext.B`
      have U_canonR : ∀ p q l' r', (l', r') ∈ B.U →
          canonR (Ext.base B.d) Ext.B (p ++ l'.map Ext.base ++ q) =
            canonR (Ext.base B.d) Ext.B p ++ l'.map Ext.base ++ canonR (Ext.base B.d) Ext.B q := by
        intro p q l' r' hU'
        cases hl' : l' with
        | nil =>
          have := B.U_lr _ hU'; dsimp at this; rw [hl'] at this; simp at this
        | cons g gs =>
          have hgd : Ext.base g ≠ Ext.base B.d := fun h => by
            injection h with h'; exact B.U_lhs_no_d_head _ hU' (by simp [hl', h'])
          have hgB : Ext.base g ≠ Ext.B := by intro h; cases h
          have hgsB : Ext.B ∉ gs.map Ext.base := by simp
          rw [List.map_cons, List.append_assoc, List.cons_append,
              canonR_append_cons_ne hgd hgB, canonR_append_no_b hgsB]
          simp [List.append_assoc]
      -- Helper: `X`-step transfers to `canonR Ext.B (Ext.base B.d)` (which is `canonL`)
      have X_canonL : ∀ p q,
          canonR Ext.B (Ext.base B.d) (p ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ q) =
            canonR Ext.B (Ext.base B.d) p ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++
            canonR Ext.B (Ext.base B.d) q := by
        intro p q
        cases hy : y with
        | nil => exact False.elim (hy_ne hy)
        | cons g gs =>
          have h1 : p ++ (List.replicate (g :: gs).length Ext.A ++ [Ext.B]) ++ q =
              p ++ Ext.A :: (List.replicate gs.length Ext.A ++ [Ext.B] ++ q) := by
            simp [List.replicate_succ, List.append_assoc]
          have h2 : Ext.base B.d ∉ List.replicate gs.length (Ext.A : Ext Γ) ++ [Ext.B] := by
            simp [hA_d.symm, hdB]
          rw [h1, canonR_append_cons_ne hA_B hA_d,
              show List.replicate gs.length Ext.A ++ [Ext.B] ++ q =
                   (List.replicate gs.length Ext.A ++ [Ext.B]) ++ q by rfl,
              canonR_append_no_b h2]
          simp [List.replicate_succ, List.append_assoc]
      -- Helper: `(X, U)` case (symmetric for `(U, X)`)
      have join_X_U : ∀ pa qa pb qb l' r',
          (l', r') ∈ B.U →
          CommEq (Ext.base B.d) Ext.B
            (pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa)
            (pb ++ l'.map Ext.base ++ qb) →
          ∃ z₁ z₂,
            QuotReduces (R_y B y) (Ext.base B.d) Ext.B (pa ++ y.map Ext.base ++ qa) z₁ ∧
            QuotReduces (R_y B y) (Ext.base B.d) Ext.B (pb ++ r'.map Ext.base ++ qb) z₂ ∧
            CommEq (Ext.base B.d) Ext.B z₁ z₂ := by
        intro pa qa pb qb l' r' hU' hcXU
        let P := canonR (Ext.base B.d) Ext.B pa
        let Q := canonR (Ext.base B.d) Ext.B qa
        obtain ⟨n, t, hQ, ht⟩ := split_leading_a (Ext.base B.d) Q
        -- `W* = P ++ A^m ++ [B] ++ d^n ++ t`
        let Wstar : List (Ext Γ) := P ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ List.replicate n (Ext.base B.d) ++ t
        -- Compute `canonR d B (pa ++ A^m B ++ qa) = P ++ A^m ++ d^n ++ [B] ++ t`
        have hcan1 : canonR (Ext.base B.d) Ext.B (pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa) =
            P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t := by
          cases hy : y with
          | nil => exact False.elim (hy_ne hy)
          | cons g gs =>
            have h1 : pa ++ (List.replicate (g :: gs).length Ext.A ++ [Ext.B]) ++ qa =
                pa ++ Ext.A :: (List.replicate gs.length Ext.A ++ (Ext.B :: qa)) := by
              simp [List.replicate_succ, List.append_assoc]
            rw [h1, canonR_append_cons_ne hA_d hA_B,
                canonR_append_no_b (by simp [hA_B])]
            simp only [canonR, P]
            rw [show canonR (Ext.base B.d) Ext.B qa = Q from rfl, hQ,
                insertR_b_replicate_a (Ext.base B.d) Ext.B n t ht]
            simp [List.replicate_succ, List.append_assoc]
        have hcan2 : canonR (Ext.base B.d) Ext.B (pb ++ l'.map Ext.base ++ qb) =
            canonR (Ext.base B.d) Ext.B pb ++ l'.map Ext.base ++ canonR (Ext.base B.d) Ext.B qb :=
          U_canonR pb qb l' r' hU'
        have hcan_eq : P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t =
            canonR (Ext.base B.d) Ext.B pb ++ l'.map Ext.base ++ canonR (Ext.base B.d) Ext.B qb := by
          rw [← hcan1, ← hcan2]
          exact canonR_commEq hdB hcXU
        -- `l'.map Ext.base` contains no `A`, no `B`, and doesn't start with `d`,
        -- so it must lie entirely inside `P` or entirely inside `t`!
        let Pb := canonR (Ext.base B.d) Ext.B pb
        let Qb := canonR (Ext.base B.d) Ext.B qb
        have hcan_eq' : P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t =
            Pb ++ l'.map Ext.base ++ Qb := hcan_eq
        have hl'_pos : 0 < l'.length := by have := B.U_lr _ hU'; dsimp at this; omega
        have hdisj : Pb.length + l'.length ≤ P.length ∨
            P.length + y.length + n + 1 ≤ Pb.length := by
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hgtP, hltMid⟩
          by_cases hleP : Pb.length < P.length
          · -- Then `P.length` lies inside `l'.map Ext.base`, giving `Ext.A ∈ l'.map Ext.base`!
            have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy_ne
            have hget := congrArg (fun s => s[P.length]?) hcan_eq'
            have hl : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t)[P.length]? =
                some Ext.A := by
              rw [List.getElem?_append_left (by simp),
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_replicate]
              simp [hy_pos]
            have hr : (Pb ++ l'.map Ext.base ++ Qb)[P.length]? =
                (l'.map Ext.base)[P.length - Pb.length]? := by
              rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by omega)]
            rw [hl, hr] at hget
            have hmemA : Ext.A ∈ l'.map Ext.base := List.mem_of_getElem? hget.symm
            simp at hmemA
          · -- `P.length ≤ Pb.length < P.length + y.length + n + 1`:
            -- position `Pb.length` is the FIRST element of `l'.map Ext.base`!
            have hget := congrArg (fun s => s[Pb.length]?) hcan_eq'
            have hr : (Pb ++ l'.map Ext.base ++ Qb)[Pb.length]? = (l'.map Ext.base)[0]? := by
              rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (le_refl _), Nat.sub_self]
            cases hl' : l' with
            | nil => simp [hl'] at hl'_pos
            | cons g gs =>
              rw [hl'] at hr hget
              simp only [List.map_cons, List.getElem?_cons_zero] at hr
              simp only [List.map_cons] at hget
              rw [hr] at hget
              by_cases h1 : Pb.length < P.length + y.length
              · have hl : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t)[Pb.length]? =
                    some Ext.A := by
                  rw [List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_right (by omega), List.getElem?_replicate]
                  simp [show Pb.length - P.length < y.length by omega]
                rw [hl] at hget; cases hget
              · by_cases h2 : Pb.length < P.length + y.length + n
                · have hl : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t)[Pb.length]? =
                      some (Ext.base B.d) := by
                    rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
                    simp [show Pb.length - (P.length + y.length) < n by omega]
                  rw [hl] at hget
                  injection hget with hg'
                  injection hg' with hgd
                  exact B.U_lhs_no_d_head _ hU' (by simp [hl', hgd.symm])
                · have hpb_eq : Pb.length = P.length + y.length + n := by omega
                  have hl : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t)[Pb.length]? =
                      some Ext.B := by
                    rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_right (by simp; omega)]
                    simp [hpb_eq, Nat.add_assoc]
                  rw [hl] at hget; cases hget
        -- In either disjoint case, `U` fires directly in `Wstar`!
        have hW_X : Step (R_y B y) Wstar (P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ t) := by
          have hr : (List.replicate y.length Ext.A ++ [Ext.B], y.map Ext.base) ∈ R_y B y := by simp [R_y]
          simpa [Wstar, List.append_assoc] using
            Step.mk (p := P) (q := List.replicate n (Ext.base B.d) ++ t) hr
        have hcX_res : CommEq (Ext.base B.d) Ext.B (pa ++ y.map Ext.base ++ qa)
            (P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ t) := by
          have h1 : CommEq (Ext.base B.d) Ext.B (pa ++ y.map Ext.base ++ qa)
              (P ++ y.map Ext.base ++ Q) :=
            CommEq.middle _ (commEq_canonR _ _ pa) (commEq_canonR _ _ qa)
          simpa [hQ, List.append_assoc] using h1
        rcases hdisj with hInP | hInT
        · -- `l'.map Ext.base` lies inside `P`: write `P = Pb ++ l'.map Ext.base ++ m`
          have hP_eq : P = Pb ++ l'.map Ext.base ++ P.drop (Pb.length + l'.length) := by
            have htk := congrArg (List.take P.length) hcan_eq
            rw [List.take_append_of_le_length (by simp),
                List.take_append_of_le_length (by simp),
                List.take_append_of_le_length (by simp),
                List.take_append_of_le_length (le_refl _), List.take_length] at htk
            have hrhs : (Pb ++ l'.map Ext.base ++ Qb).take P.length =
                Pb ++ l'.map Ext.base ++ Qb.take (P.length - (Pb.length + l'.length)) := by
              rw [List.take_append, List.take_of_length_le (by simp; omega)]
              simp [List.length_append]
            rw [hrhs] at htk
            have hdrop : Qb.take (P.length - (Pb.length + l'.length)) = P.drop (Pb.length + l'.length) := by
              have hd := congrArg (List.drop (Pb.length + l'.length)) htk
              rw [List.drop_append_of_le_length (by simp)] at hd
              have hd0 : (Pb ++ l'.map Ext.base).drop (Pb.length + l'.length) = [] :=
                List.drop_eq_nil_of_le (by simp)
              rw [hd0, List.nil_append] at hd
              exact hd.symm
            rw [← hdrop]
            exact htk
          set m := P.drop (Pb.length + l'.length)
          have hQb_eq : Qb = m ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t := by
            have h' : (Pb ++ l'.map Ext.base) ++ (m ++ List.replicate y.length Ext.A ++
                List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t) = (Pb ++ l'.map Ext.base) ++ Qb := by
              rw [hP_eq] at hcan_eq'
              simpa only [List.append_assoc] using hcan_eq'
            exact (List.append_cancel_left h').symm
          have hW_U : Step (R_y B y) Wstar
              (Pb ++ r'.map Ext.base ++ m ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++
                List.replicate n (Ext.base B.d) ++ t) := by
            have hr : (l'.map Ext.base, r'.map Ext.base) ∈ R_y B y := by
              simp only [R_y, List.mem_append]; left; left
              exact mem_liftSRS_iff.2 ⟨l', r', hU', rfl, rfl⟩
            have hWeq : Wstar = Pb ++ l'.map Ext.base ++
                (m ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ List.replicate n (Ext.base B.d) ++ t) := by
              simp only [Wstar]; rw [hP_eq]; simp only [List.append_assoc]
            rw [hWeq]
            have hst := Step.mk (p := Pb)
              (q := m ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ List.replicate n (Ext.base B.d) ++ t) hr
            convert hst using 1 <;> simp only [List.append_assoc]
          have hcU_res : CommEq (Ext.base B.d) Ext.B (pb ++ r'.map Ext.base ++ qb)
              (Pb ++ r'.map Ext.base ++ m ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++
                List.replicate n (Ext.base B.d) ++ t) := by
            have h1 : CommEq (Ext.base B.d) Ext.B (pb ++ r'.map Ext.base ++ qb)
                (Pb ++ r'.map Ext.base ++ Qb) :=
              CommEq.middle _ (commEq_canonR _ _ pb) (commEq_canonR _ _ qb)
            rw [hQb_eq] at h1
            have h2 := (commEq_b_replicate_a (Ext.base B.d) Ext.B n).symm
            have h3 : CommEq (Ext.base B.d) Ext.B
                (Pb ++ r'.map Ext.base ++ m ++ List.replicate y.length Ext.A ++
                  (List.replicate n (Ext.base B.d) ++ [Ext.B]) ++ t)
                (Pb ++ r'.map Ext.base ++ m ++ List.replicate y.length Ext.A ++
                  (Ext.B :: List.replicate n (Ext.base B.d)) ++ t) := by
              convert (h2.append_right t).append_left (Pb ++ r'.map Ext.base ++ m ++ List.replicate y.length Ext.A) using 1 <;>
                simp only [List.append_assoc]
            exact h1.trans (by simpa [List.append_assoc] using h3)
          obtain ⟨z, hz1, hz2⟩ := hconf Wstar _ _
            (Relation.ReflTransGen.single hW_X) (Relation.ReflTransGen.single hW_U)
          obtain ⟨z₁, huz₁, hz₁z⟩ := QuotReduces.of_comm_left hcX_res hz1.to_quotReduces
          obtain ⟨z₂, hvz₂, hz₂z⟩ := QuotReduces.of_comm_left hcU_res hz2.to_quotReduces
          exact ⟨z₁, z₂, huz₁, hvz₂, hz₁z.trans hz₂z.symm⟩
        · -- `l'.map Ext.base` lies inside `t`: write `t = m ++ l'.map Ext.base ++ Qb`
          set k := P.length + y.length + n + 1
          have hPb_eq : Pb = P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ Pb.drop k := by
            have htk := congrArg (List.take Pb.length) hcan_eq
            have hrhs : (canonR (Ext.base B.d) Ext.B pb ++ l'.map Ext.base ++ canonR (Ext.base B.d) Ext.B qb).take Pb.length = Pb := by
              rw [List.take_append_of_le_length (by simp [Pb]),
                  List.take_append_of_le_length (le_refl _), List.take_length]
            rw [hrhs] at htk
            have hlhs : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t).take Pb.length =
                P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t.take (Pb.length - k) := by
              rw [List.take_append, List.take_of_length_le (by simp [k]; omega)]
              simp [k, List.length_append, Nat.add_assoc]
            rw [hlhs] at htk
            have hdrop : t.take (Pb.length - k) = Pb.drop k := by
              have hd := congrArg (List.drop k) htk
              rw [List.drop_append_of_le_length (by simp [k]; omega)] at hd
              have hd0 : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B]).drop k = [] :=
                List.drop_eq_nil_of_le (by simp [k]; omega)
              rw [hd0, List.nil_append] at hd
              exact hd
            rw [← hdrop]
            exact htk.symm
          set m := Pb.drop k
          have ht_eq : t = m ++ l'.map Ext.base ++ Qb := by
            have h' : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B]) ++ t =
                (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B]) ++
                (m ++ l'.map Ext.base ++ Qb) := by
              rw [hPb_eq] at hcan_eq'
              simpa only [List.append_assoc] using hcan_eq'
            exact List.append_cancel_left h'
          have hW_U : Step (R_y B y) Wstar
              (P ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ List.replicate n (Ext.base B.d) ++
                m ++ r'.map Ext.base ++ Qb) := by
            have hr : (l'.map Ext.base, r'.map Ext.base) ∈ R_y B y := by
              simp only [R_y, List.mem_append]; left; left
              exact mem_liftSRS_iff.2 ⟨l', r', hU', rfl, rfl⟩
            have hWeq : Wstar = (P ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++
                List.replicate n (Ext.base B.d) ++ m) ++ l'.map Ext.base ++ Qb := by
              simp only [Wstar]; rw [ht_eq]; simp only [List.append_assoc]
            rw [hWeq]
            have hst := Step.mk
              (p := P ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ List.replicate n (Ext.base B.d) ++ m)
              (q := Qb) hr
            convert hst using 1 <;> simp only [List.append_assoc]
          have hcU_res : CommEq (Ext.base B.d) Ext.B (pb ++ r'.map Ext.base ++ qb)
              (P ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ List.replicate n (Ext.base B.d) ++
                m ++ r'.map Ext.base ++ Qb) := by
            have h1 : CommEq (Ext.base B.d) Ext.B (pb ++ r'.map Ext.base ++ qb)
                (Pb ++ r'.map Ext.base ++ Qb) :=
              CommEq.middle _ (commEq_canonR _ _ pb) (commEq_canonR _ _ qb)
            rw [hPb_eq] at h1
            have h2 := (commEq_b_replicate_a (Ext.base B.d) Ext.B n).symm
            have h3 : CommEq (Ext.base B.d) Ext.B
                (P ++ List.replicate y.length Ext.A ++ (List.replicate n (Ext.base B.d) ++ [Ext.B]) ++
                  (m ++ r'.map Ext.base ++ Qb))
                (P ++ List.replicate y.length Ext.A ++ (Ext.B :: List.replicate n (Ext.base B.d)) ++
                  (m ++ r'.map Ext.base ++ Qb)) := by
              convert (h2.append_right (m ++ r'.map Ext.base ++ Qb)).append_left (P ++ List.replicate y.length Ext.A) using 1 <;>
                simp only [List.append_assoc]
            exact h1.trans (by simpa [List.append_assoc] using h3)
          obtain ⟨z, hz1, hz2⟩ := hconf Wstar _ _
            (Relation.ReflTransGen.single hW_X) (Relation.ReflTransGen.single hW_U)
          obtain ⟨z₁, huz₁, hz₁z⟩ := QuotReduces.of_comm_left hcX_res hz1.to_quotReduces
          obtain ⟨z₂, hvz₂, hz₂z⟩ := QuotReduces.of_comm_left hcU_res hz2.to_quotReduces
          exact ⟨z₁, z₂, huz₁, hvz₂, hz₁z.trans hz₂z.symm⟩
      -- Helper: `(X, E)` case (symmetric for `(E, X)`)
      have join_X_E_mod : ∀ pa qa pb qb,
          CommEq (Ext.base B.d) Ext.B
            (pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa)
            (pb ++ [Ext.B, Ext.base B.dollar] ++ qb) →
          ∃ z₁ z₂,
            QuotReduces (R_y B y) (Ext.base B.d) Ext.B (pa ++ y.map Ext.base ++ qa) z₁ ∧
            QuotReduces (R_y B y) (Ext.base B.d) Ext.B (pb ++ [Ext.base B.z] ++ qb) z₂ ∧
            CommEq (Ext.base B.d) Ext.B z₁ z₂ := by
        intro pa qa pb qb hcXE
        let P := canonR (Ext.base B.d) Ext.B pa
        let Q := canonR (Ext.base B.d) Ext.B qa
        obtain ⟨n, t, hQ, ht⟩ := split_leading_a (Ext.base B.d) Q
        let Wstar : List (Ext Γ) := P ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ List.replicate n (Ext.base B.d) ++ t
        have hcan1 : canonR (Ext.base B.d) Ext.B (pa ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ qa) =
            P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t := by
          cases hy : y with
          | nil => exact False.elim (hy_ne hy)
          | cons g gs =>
            have h1 : pa ++ (List.replicate (g :: gs).length Ext.A ++ [Ext.B]) ++ qa =
                pa ++ Ext.A :: (List.replicate gs.length Ext.A ++ (Ext.B :: qa)) := by
              simp [List.replicate_succ, List.append_assoc]
            rw [h1, canonR_append_cons_ne hA_d hA_B, canonR_append_no_b (by simp [hA_B])]
            simp only [canonR, P]
            rw [show canonR (Ext.base B.d) Ext.B qa = Q from rfl, hQ,
                insertR_b_replicate_a (Ext.base B.d) Ext.B n t ht]
            simp [List.replicate_succ, List.append_assoc]
        have hcan2 : canonR (Ext.base B.d) Ext.B (pb ++ [Ext.B, Ext.base B.dollar] ++ qb) =
            canonR (Ext.base B.d) Ext.B pb ++ [Ext.B, Ext.base B.dollar] ++ canonR (Ext.base B.d) Ext.B qb :=
          canonR_append_b_cons_ne hdB hdollar_d hdollar_B pb qb
        have hcan_eq : P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t =
            canonR (Ext.base B.d) Ext.B pb ++ [Ext.B, Ext.base B.dollar] ++ canonR (Ext.base B.d) Ext.B qb := by
          rw [← hcan1, ← hcan2]
          exact canonR_commEq hdB hcXE
        let Pb := canonR (Ext.base B.d) Ext.B pb
        let Qb := canonR (Ext.base B.d) Ext.B qb
        have hW_X : Step (R_y B y) Wstar (P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ t) := by
          have hr : (List.replicate y.length Ext.A ++ [Ext.B], y.map Ext.base) ∈ R_y B y := by simp [R_y]
          simpa [Wstar, List.append_assoc] using
            Step.mk (p := P) (q := List.replicate n (Ext.base B.d) ++ t) hr
        have hcX_res : CommEq (Ext.base B.d) Ext.B (pa ++ y.map Ext.base ++ qa)
            (P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ t) := by
          have h1 : CommEq (Ext.base B.d) Ext.B (pa ++ y.map Ext.base ++ qa)
              (P ++ y.map Ext.base ++ Q) :=
            CommEq.middle _ (commEq_canonR _ _ pa) (commEq_canonR _ _ qa)
          simpa [hQ, List.append_assoc] using h1
        -- Position of `[Ext.B, Ext.base B.dollar]` in `hcan_eq`:
        -- Either `Pb.length + 2 ≤ P.length`, or `Pb.length = P.length + y.length + n`, or `P.length + y.length + n + 1 ≤ Pb.length`!
        have hcases : Pb.length + 2 ≤ P.length ∨
            Pb.length = P.length + y.length + n ∨
            P.length + y.length + n + 1 ≤ Pb.length := by
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hgtP, hneB, hltMid⟩
          have hcan_eq' : P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t =
              Pb ++ [Ext.B, Ext.base B.dollar] ++ Qb := hcan_eq
          by_cases hlt1 : Pb.length < P.length
          · -- Then `Pb.length + 1 = P.length`, so position `P.length` has `Ext.base B.dollar = Ext.A`!
            have hP_eq : P.length = Pb.length + 1 := by omega
            have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy_ne
            have hget := congrArg (fun s => s[P.length]?) hcan_eq'
            have hl : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t)[P.length]? =
                some Ext.A := by
              rw [List.getElem?_append_left (by simp),
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_replicate]
              simp [hy_pos]
            have hr : (Pb ++ [Ext.B, Ext.base B.dollar] ++ Qb)[P.length]? = some (Ext.base B.dollar) := by
              rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by omega)]
              simp [hP_eq]
            rw [hl, hr] at hget; cases hget
          · -- `P.length ≤ Pb.length < P.length + y.length + n`, so position `Pb.length` has `Ext.B ∈ {A, d}`!
            have hget := congrArg (fun s => s[Pb.length]?) hcan_eq'
            have hr : (Pb ++ [Ext.B, Ext.base B.dollar] ++ Qb)[Pb.length]? = some Ext.B := by
              rw [List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]
              simp
            by_cases hA : Pb.length < P.length + y.length
            · have hl : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t)[Pb.length]? =
                  some Ext.A := by
                rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by omega), List.getElem?_replicate]
                simp [show Pb.length - P.length < y.length by omega]
              rw [hl, hr] at hget; cases hget
            · have hl : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t)[Pb.length]? =
                  some (Ext.base B.d) := by
                rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
                simp [show Pb.length - (P.length + y.length) < n by omega]
              rw [hl, hr] at hget; cases hget
        rcases hcases with hInP | hAtB | hInT
        · -- `[B, $]` lies inside `P`, so `P` contains `[B, $]`, hence `P ++ y ++ d^n ++ t` reduces to `[z]`!
          have hP_eq : P = Pb ++ [Ext.B, Ext.base B.dollar] ++ P.drop (Pb.length + 2) := by
            have htk := congrArg (List.take P.length) hcan_eq
            rw [List.take_append_of_le_length (by simp),
                List.take_append_of_le_length (by simp),
                List.take_append_of_le_length (by simp),
                List.take_append_of_le_length (le_refl _), List.take_length] at htk
            have hrhs : (Pb ++ [Ext.B, Ext.base B.dollar] ++ Qb).take P.length =
                Pb ++ [Ext.B, Ext.base B.dollar] ++ Qb.take (P.length - (Pb.length + 2)) := by
              rw [List.take_append, List.take_of_length_le (by simp; omega)]
              simp [List.length_append]
            rw [hrhs] at htk
            have hdrop : Qb.take (P.length - (Pb.length + 2)) = P.drop (Pb.length + 2) := by
              have hd := congrArg (List.drop (Pb.length + 2)) htk
              rw [List.drop_append_of_le_length (by simp)] at hd
              have hd0 : (Pb ++ [Ext.B, Ext.base B.dollar]).drop (Pb.length + 2) = [] :=
                List.drop_eq_nil_of_le (by simp)
              rw [hd0, List.nil_append] at hd
              exact hd.symm
            rw [← hdrop]
            exact htk
          have hredX : Reduces (R_y B y) (P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ t) [Ext.base B.z] := by
            rw [hP_eq]
            have hr : ([Ext.B, Ext.base B.dollar], [Ext.base B.z]) ∈ R_y B y := by simp [R_y]
            have hst : Step (R_y B y)
                (Pb ++ [Ext.B, Ext.base B.dollar] ++ P.drop (Pb.length + 2) ++ y.map Ext.base ++
                  List.replicate n (Ext.base B.d) ++ t)
                (Pb ++ [Ext.base B.z] ++ P.drop (Pb.length + 2) ++ y.map Ext.base ++
                  List.replicate n (Ext.base B.d) ++ t) := by
              simpa [List.append_assoc] using Step.mk (p := Pb)
                (q := P.drop (Pb.length + 2) ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ t) hr
            exact Relation.ReflTransGen.head hst (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp))
          obtain ⟨z₁, huz₁, hz₁z⟩ := QuotReduces.of_comm_left hcX_res hredX.to_quotReduces
          exact ⟨z₁, [Ext.base B.z], huz₁,
            (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)).to_quotReduces, hz₁z⟩
        · -- `Pb.length = P.length + y.length + n`: so `t = Ext.base B.dollar :: Qb`!
          have ht_eq : t = Ext.base B.dollar :: Qb := by
            have hd := congrArg (List.drop (Pb.length + 1)) hcan_eq
            have hlhs : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t).drop (Pb.length + 1) = t := by
              rw [List.drop_append_of_le_length (by simp [hAtB]; omega)]
              have hd0 : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B]).drop (Pb.length + 1) = [] :=
                List.drop_eq_nil_of_le (by simp [hAtB]; omega)
              rw [hd0, List.nil_append]
            have hrhs : (Pb ++ [Ext.B, Ext.base B.dollar] ++ Qb).drop (Pb.length + 1) = Ext.base B.dollar :: Qb := by
              rw [List.append_assoc, List.drop_append]
              have hd0 : Pb.drop (Pb.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
              rw [hd0, List.nil_append]
              simp
            rw [hlhs, hrhs] at hd
            exact hd
          have hredX : Reduces (R_y B y) (P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ t) [Ext.base B.z] := by
            rw [ht_eq]
            have h1 : Reduces (R_y B y) ((y ++ List.replicate n B.d ++ [B.dollar]).map Ext.base) [Ext.base B.z] :=
              (hall n).lift_base
            have h2 : Reduces (R_y B y) (P ++ (y ++ List.replicate n B.d ++ [B.dollar]).map Ext.base ++ Qb)
                (P ++ [Ext.base B.z] ++ Qb) := by
              simpa [List.append_assoc] using (h1.append_right Qb).append_left P
            have h3 : Reduces (R_y B y) (P ++ [Ext.base B.z] ++ Qb) [Ext.base B.z] :=
              reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)
            simpa [List.map_append, List.map_replicate, List.append_assoc] using h2.trans h3
          obtain ⟨z₁, huz₁, hz₁z⟩ := QuotReduces.of_comm_left hcX_res hredX.to_quotReduces
          exact ⟨z₁, [Ext.base B.z], huz₁,
            (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)).to_quotReduces, hz₁z⟩
        · -- `[B, $]` lies inside `t`, so `t` contains `[B, $]`, hence `P ++ y ++ d^n ++ t` reduces to `[z]`!
          set k := P.length + y.length + n + 1
          have ht_eq : t = Pb.drop k ++ [Ext.B, Ext.base B.dollar] ++ Qb := by
            have hd := congrArg (List.drop k) hcan_eq
            have hlhs : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B] ++ t).drop k = t := by
              rw [List.drop_append_of_le_length (by simp [k]; omega)]
              have hd0 : (P ++ List.replicate y.length Ext.A ++ List.replicate n (Ext.base B.d) ++ [Ext.B]).drop k = [] :=
                List.drop_eq_nil_of_le (by simp [k]; omega)
              rw [hd0, List.nil_append]
            have hrhs : (Pb ++ [Ext.B, Ext.base B.dollar] ++ Qb).drop k =
                Pb.drop k ++ [Ext.B, Ext.base B.dollar] ++ Qb := by
              rw [List.append_assoc, List.drop_append_of_le_length hInT, List.append_assoc]
            rw [hlhs, hrhs] at hd
            exact hd
          have hredX : Reduces (R_y B y) (P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ t) [Ext.base B.z] := by
            rw [ht_eq]
            have hr : ([Ext.B, Ext.base B.dollar], [Ext.base B.z]) ∈ R_y B y := by simp [R_y]
            have hst : Step (R_y B y)
                (P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++
                  Pb.drop k ++ [Ext.B, Ext.base B.dollar] ++ Qb)
                (P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++
                  Pb.drop k ++ [Ext.base B.z] ++ Qb) := by
              simpa [List.append_assoc] using Step.mk
                (p := P ++ y.map Ext.base ++ List.replicate n (Ext.base B.d) ++ Pb.drop k) (q := Qb) hr
            exact Relation.ReflTransGen.head (by simpa [List.append_assoc] using hst)
              (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp))
          obtain ⟨z₁, huz₁, hz₁z⟩ := QuotReduces.of_comm_left hcX_res hredX.to_quotReduces
          exact ⟨z₁, [Ext.base B.z], huz₁,
            (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)).to_quotReduces, hz₁z⟩
      -- Dispatch on the 3 × 3 rule classes!
      rcases classify l₁ r₁ hr₁ hl₁_nz with h1U | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases classify l₂ r₂ hr₂ hl₂_nz with h2U | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- `(U, U)`: both fire in `canonR d B w₁ = canonR d B w₂`
        rcases mem_liftSRS_iff.1 h1U with ⟨l₁', r₁', hU₁', rfl, rfl⟩
        rcases mem_liftSRS_iff.1 h2U with ⟨l₂', r₂', hU₂', rfl, rfl⟩
        have hW : canonR (Ext.base B.d) Ext.B (p₁ ++ l₁'.map Ext.base ++ q₁) =
            canonR (Ext.base B.d) Ext.B (p₂ ++ l₂'.map Ext.base ++ q₂) := canonR_commEq hdB hc12
        refine join_via_common (canonR (Ext.base B.d) Ext.B (p₁ ++ l₁'.map Ext.base ++ q₁))
          (canonR (Ext.base B.d) Ext.B p₁ ++ r₁'.map Ext.base ++ canonR (Ext.base B.d) Ext.B q₁)
          (canonR (Ext.base B.d) Ext.B p₂ ++ r₂'.map Ext.base ++ canonR (Ext.base B.d) Ext.B q₂) ?_ ?_ ?_ ?_
        · rw [U_canonR p₁ q₁ l₁' r₁' hU₁']; exact Step.mk hr₁
        · rw [hW, U_canonR p₂ q₂ l₂' r₂' hU₂']; exact Step.mk hr₂
        · exact CommEq.middle _ (commEq_canonR _ _ p₁) (commEq_canonR _ _ q₁)
        · exact CommEq.middle _ (commEq_canonR _ _ p₂) (commEq_canonR _ _ q₂)
      · -- `(U, X)`
        rcases mem_liftSRS_iff.1 h1U with ⟨l₁', r₁', hU₁', rfl, rfl⟩
        obtain ⟨z₁, z₂, hz1, hz2, hzz⟩ := join_X_U p₂ q₂ p₁ q₁ l₁' r₁' hU₁' hc12.symm
        exact ⟨z₂, z₁, hz2, hz1, hzz.symm⟩
      · -- `(U, E)`: both fire in `canonR d B w₁ = canonR d B w₂`
        rcases mem_liftSRS_iff.1 h1U with ⟨l₁', r₁', hU₁', rfl, rfl⟩
        have hW : canonR (Ext.base B.d) Ext.B (p₁ ++ l₁'.map Ext.base ++ q₁) =
            canonR (Ext.base B.d) Ext.B (p₂ ++ [Ext.B, Ext.base B.dollar] ++ q₂) := canonR_commEq hdB hc12
        refine join_via_common (canonR (Ext.base B.d) Ext.B (p₁ ++ l₁'.map Ext.base ++ q₁))
          (canonR (Ext.base B.d) Ext.B p₁ ++ r₁'.map Ext.base ++ canonR (Ext.base B.d) Ext.B q₁)
          (canonR (Ext.base B.d) Ext.B p₂ ++ [Ext.base B.z] ++ canonR (Ext.base B.d) Ext.B q₂) ?_ ?_ ?_ ?_
        · rw [U_canonR p₁ q₁ l₁' r₁' hU₁']; exact Step.mk hr₁
        · rw [hW, canonR_append_b_cons_ne hdB hdollar_d hdollar_B p₂ q₂]; exact Step.mk hr₂
        · exact CommEq.middle _ (commEq_canonR _ _ p₁) (commEq_canonR _ _ q₁)
        · exact CommEq.middle _ (commEq_canonR _ _ p₂) (commEq_canonR _ _ q₂)
      · -- `(X, U)`
        rcases mem_liftSRS_iff.1 h2U with ⟨l₂', r₂', hU₂', rfl, rfl⟩
        exact join_X_U p₁ q₁ p₂ q₂ l₂' r₂' hU₂' hc12
      · -- `(X, X)`: both fire in `canonL d B w₁ = canonL d B w₂`
        have hW : canonR Ext.B (Ext.base B.d) (p₁ ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ q₁) =
            canonR Ext.B (Ext.base B.d) (p₂ ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ q₂) :=
          canonR_commEq hdB.symm (commEq_swap hc12)
        refine join_via_common (canonR Ext.B (Ext.base B.d) (p₁ ++ (List.replicate y.length Ext.A ++ [Ext.B]) ++ q₁))
          (canonR Ext.B (Ext.base B.d) p₁ ++ y.map Ext.base ++ canonR Ext.B (Ext.base B.d) q₁)
          (canonR Ext.B (Ext.base B.d) p₂ ++ y.map Ext.base ++ canonR Ext.B (Ext.base B.d) q₂) ?_ ?_ ?_ ?_
        · rw [X_canonL p₁ q₁]; exact Step.mk hr₁
        · rw [hW, X_canonL p₂ q₂]; exact Step.mk hr₂
        · exact CommEq.middle _ (commEq_swap (commEq_canonR _ _ p₁)) (commEq_swap (commEq_canonR _ _ q₁))
        · exact CommEq.middle _ (commEq_swap (commEq_canonR _ _ p₂)) (commEq_swap (commEq_canonR _ _ q₂))
      · -- `(X, E)`
        exact join_X_E_mod p₁ q₁ p₂ q₂ hc12
      · -- `(E, U)`: both fire in `canonR d B w₁ = canonR d B w₂`
        rcases mem_liftSRS_iff.1 h2U with ⟨l₂', r₂', hU₂', rfl, rfl⟩
        have hW : canonR (Ext.base B.d) Ext.B (p₁ ++ [Ext.B, Ext.base B.dollar] ++ q₁) =
            canonR (Ext.base B.d) Ext.B (p₂ ++ l₂'.map Ext.base ++ q₂) := canonR_commEq hdB hc12
        refine join_via_common (canonR (Ext.base B.d) Ext.B (p₁ ++ [Ext.B, Ext.base B.dollar] ++ q₁))
          (canonR (Ext.base B.d) Ext.B p₁ ++ [Ext.base B.z] ++ canonR (Ext.base B.d) Ext.B q₁)
          (canonR (Ext.base B.d) Ext.B p₂ ++ r₂'.map Ext.base ++ canonR (Ext.base B.d) Ext.B q₂) ?_ ?_ ?_ ?_
        · rw [canonR_append_b_cons_ne hdB hdollar_d hdollar_B p₁ q₁]; exact Step.mk hr₁
        · rw [hW, U_canonR p₂ q₂ l₂' r₂' hU₂']; exact Step.mk hr₂
        · exact CommEq.middle _ (commEq_canonR _ _ p₁) (commEq_canonR _ _ q₁)
        · exact CommEq.middle _ (commEq_canonR _ _ p₂) (commEq_canonR _ _ q₂)
      · -- `(E, X)`
        obtain ⟨z₁, z₂, hz1, hz2, hzz⟩ := join_X_E_mod p₂ q₂ p₁ q₁ hc12.symm
        exact ⟨z₂, z₁, hz2, hz1, hzz.symm⟩
      · -- `(E, E)`: both contain `Ext.base B.z`!
        exact ⟨[Ext.base B.z], [Ext.base B.z],
          (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)).to_quotReduces,
          (reduces_to_z_of_mem (R_y_zeroRules_sub B y) (by simp)).to_quotReduces,
          .refl⟩

/-! ## Part C: Strictly Length-Reducing Confluent Micro-Step Turing Machine Compiler -/

inductive Action (Q S : Type*)
  | write (p : Q) (t : S)
  | moveL (p : Q)
  | moveR (p : Q)
  deriving DecidableEq

structure MicroTM (Q S : Type*) [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S] where
  blank : S
  start : Q
  halt : Q
  delta : Q → S → Action Q S

structure Config (Q S : Type*) where
  left : List S
  state : Q
  right : List S
  deriving DecidableEq

def tmStep {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (cfg : Config Q S) : Config Q S :=
  if cfg.state = M.halt then cfg
  else
    let scanned := cfg.right.headD M.blank
    match M.delta cfg.state scanned with
    | .write p t => ⟨cfg.left, p, t :: cfg.right.tail⟩
    | .moveR p => ⟨scanned :: cfg.left, p, cfg.right.tail⟩
    | .moveL p =>
      match cfg.left with
      | [] => ⟨[], p, M.blank :: cfg.right⟩
      | a :: ls => ⟨ls, p, a :: cfg.right⟩

def runTM {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) : ℕ → Config Q S
  | 0 => ⟨[], M.start, x⟩
  | t + 1 => tmStep M (runTM M x t)

def Halts {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) : Prop :=
  ∃ t : ℕ, (runTM M x t).state = M.halt

inductive Sym (Q S : Type*)
  | tape : S → Sym Q S
  | bar : S → Sym Q S
  | state : Q → Sym Q S
  | alpha : Sym Q S
  | beta : Sym Q S
  | d : Sym Q S
  | z : Sym Q S
  | dollar : Sym Q S
  deriving DecidableEq

instance {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S] :
    Fintype (Sym Q S) where
  elems :=
    (Finset.univ.map ⟨Sym.tape, fun _ _ h => by injection h⟩) ∪
    (Finset.univ.map ⟨Sym.bar, fun _ _ h => by injection h⟩) ∪
    (Finset.univ.map ⟨Sym.state, fun _ _ h => by injection h⟩) ∪
    {Sym.alpha, Sym.beta, Sym.d, Sym.z, Sym.dollar}
  complete x := by
    cases x with
    | tape s =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_map.2 ⟨s, Finset.mem_univ s, rfl⟩)))
    | bar s =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_map.2 ⟨s, Finset.mem_univ s, rfl⟩)))
    | state q =>
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_map.2 ⟨q, Finset.mem_univ q, rfl⟩))
    | alpha => simp
    | beta => simp
    | d => simp
    | z => simp
    | dollar => simp

/-- Clean relational characterization of the nonzero rules `U_M` of the TM compiler. -/
inductive IsUMRule {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : List (Sym Q S) → List (Sym Q S) → Prop
  | writeTape {q p : Q} {s t : S} :
      q ≠ M.halt → M.delta q s = .write p t →
      IsUMRule M [.state q, .tape s, .d, .d] [.state p, .tape t]
  | writeBeta {q p : Q} {t : S} :
      q ≠ M.halt → M.delta q M.blank = .write p t →
      IsUMRule M [.state q, .beta, .d, .d] [.state p, .tape t, .beta]
  | rightTape {q p : Q} {s : S} :
      q ≠ M.halt → M.delta q s = .moveR p →
      IsUMRule M [.state q, .tape s, .d, .d] [.bar s, .state p]
  | rightBeta {q p : Q} :
      q ≠ M.halt → M.delta q M.blank = .moveR p →
      IsUMRule M [.state q, .beta, .d, .d] [.bar M.blank, .state p, .beta]
  | leftBarTape {q p : Q} {a s : S} :
      q ≠ M.halt → M.delta q s = .moveL p →
      IsUMRule M [.bar a, .state q, .tape s, .d, .d] [.state p, .tape a, .tape s]
  | leftBarBeta {q p : Q} {a : S} :
      q ≠ M.halt → M.delta q M.blank = .moveL p →
      IsUMRule M [.bar a, .state q, .beta, .d, .d] [.state p, .tape a, .beta]
  | leftAlphaTape {q p : Q} {s : S} :
      q ≠ M.halt → M.delta q s = .moveL p →
      IsUMRule M [.alpha, .state q, .tape s, .d, .d] [.alpha, .state p, .tape M.blank, .tape s]
  | leftAlphaBeta {q p : Q} :
      q ≠ M.halt → M.delta q M.blank = .moveL p →
      IsUMRule M [.alpha, .state q, .beta, .d, .d] [.alpha, .state p, .tape M.blank, .beta]
  | pad0Tape {a s : S} :
      IsUMRule M [.tape a, .tape s, .d, .d] [.tape a, .d, .tape s]
  | pad0Beta {a : S} :
      IsUMRule M [.tape a, .beta, .d, .d] [.tape a, .d, .beta]
  | pad1Tape {a s : S} :
      IsUMRule M [.tape a, .d, .tape s, .d, .d] [.tape a, .d, .d, .tape s]
  | pad1Beta {a : S} :
      IsUMRule M [.tape a, .d, .beta, .d, .d] [.tape a, .d, .d, .beta]
  | clean0 :
      IsUMRule M [.beta, .dollar] [.z]
  | clean1 :
      IsUMRule M [.beta, .d, .dollar] [.z]

noncomputable def simRulesFor {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (q : Q) (s : S) : SRS (Sym Q S) :=
  if q = M.halt then []
  else
    match M.delta q s with
    | .write p t =>
      [([.state q, .tape s, .d, .d], [.state p, .tape t])] ++
      (if s = M.blank then [([.state q, .beta, .d, .d], [.state p, .tape t, .beta])] else [])
    | .moveR p =>
      [([.state q, .tape s, .d, .d], [.bar s, .state p])] ++
      (if s = M.blank then [([.state q, .beta, .d, .d], [.bar M.blank, .state p, .beta])] else [])
    | .moveL p =>
      (Finset.univ.toList.map fun a => ([.bar a, .state q, .tape s, .d, .d], [.state p, .tape a, .tape s])) ++
      [([.alpha, .state q, .tape s, .d, .d], [.alpha, .state p, .tape M.blank, .tape s])] ++
      (if s = M.blank then
        (Finset.univ.toList.map fun a => ([.bar a, .state q, .beta, .d, .d], [.state p, .tape a, .beta])) ++
        [([.alpha, .state q, .beta, .d, .d], [.alpha, .state p, .tape M.blank, .beta])]
       else [])

noncomputable def padRules {Q S : Type*} [Fintype S] : SRS (Sym Q S) :=
  Finset.univ.toList.flatMap fun a =>
    (Finset.univ.toList.flatMap fun s =>
      [([.tape a, .tape s, .d, .d], [.tape a, .d, .tape s]),
       ([.tape a, .d, .tape s, .d, .d], [.tape a, .d, .d, .tape s])]) ++
    [([.tape a, .beta, .d, .d], [.tape a, .d, .beta]),
     ([.tape a, .d, .beta, .d, .d], [.tape a, .d, .d, .beta])]

def cleanRules (Q S : Type*) : SRS (Sym Q S) :=
  [([.beta, .dollar], [.z]), ([.beta, .d, .dollar], [.z])]

noncomputable def U_M {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : SRS (Sym Q S) :=
  (Finset.univ.toList.flatMap fun q =>
    Finset.univ.toList.flatMap fun s => simRulesFor M q s) ++
  padRules ++ cleanRules Q S

theorem mem_U_M_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (l r : List (Sym Q S)) :
    (l, r) ∈ U_M M ↔ IsUMRule M l r := by
  constructor
  · intro h
    simp only [U_M, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and, cleanRules, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (⟨q, s, hsim⟩ | hpad) | (hc0 | hc1)
    · unfold simRulesFor at hsim
      by_cases hq : q = M.halt
      · simp [hq] at hsim
      · simp only [hq, ↓reduceIte] at hsim
        cases hδ : M.delta q s with
        | write p t =>
          rw [hδ] at hsim
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsim
          rcases hsim with h1 | h2
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact .writeTape hq hδ
          · by_cases hs : s = M.blank
            · simp only [hs, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl⟩; subst hs; exact .writeBeta hq hδ
            · simp [hs] at h2
        | moveR p =>
          rw [hδ] at hsim
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsim
          rcases hsim with h1 | h2
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact .rightTape hq hδ
          · by_cases hs : s = M.blank
            · simp only [hs, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl⟩; subst hs; exact .rightBeta hq hδ
            · simp [hs] at h2
        | moveL p =>
          rw [hδ] at hsim
          simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
            true_and, List.mem_cons, List.not_mem_nil, or_false] at hsim
          rcases hsim with (⟨a, h1⟩ | h2) | h3
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact .leftBarTape hq hδ
          · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact .leftAlphaTape hq hδ
          · by_cases hs : s = M.blank
            · simp only [hs, ↓reduceIte, List.mem_append, List.mem_map, Finset.mem_toList,
                Finset.mem_univ, true_and, List.mem_singleton, Prod.mk.injEq] at h3
              rcases h3 with ⟨a, rfl, rfl⟩ | ⟨rfl, rfl⟩
              · subst hs; exact .leftBarBeta hq hδ
              · subst hs; exact .leftAlphaBeta hq hδ
            · simp [hs] at h3
    · simp only [padRules, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpad
      rcases hpad with ⟨a, ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact .pad0Tape
      · exact .pad1Tape
      · exact .pad0Beta
      · exact .pad1Beta
    · rcases Prod.mk.inj hc0 with ⟨rfl, rfl⟩; exact .clean0
    · rcases Prod.mk.inj hc1 with ⟨rfl, rfl⟩; exact .clean1
  · intro h
    simp only [U_M, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and, cleanRules, List.mem_cons, List.not_mem_nil, or_false]
    cases h with
    | @writeTape q p s t hq hδ =>
      left; left; exact ⟨q, s, by simp [simRulesFor, hq, hδ]⟩
    | @writeBeta q p t hq hδ =>
      left; left; exact ⟨q, M.blank, by simp [simRulesFor, hq, hδ]⟩
    | @rightTape q p s hq hδ =>
      left; left; exact ⟨q, s, by simp [simRulesFor, hq, hδ]⟩
    | @rightBeta q p hq hδ =>
      left; left; exact ⟨q, M.blank, by simp [simRulesFor, hq, hδ]⟩
    | @leftBarTape q p a s hq hδ =>
      left; left; exact ⟨q, s, by simp [simRulesFor, hq, hδ]⟩
    | @leftBarBeta q p a hq hδ =>
      left; left; exact ⟨q, M.blank, by simp [simRulesFor, hq, hδ]⟩
    | @leftAlphaTape q p s hq hδ =>
      left; left; exact ⟨q, s, by simp [simRulesFor, hq, hδ]⟩
    | @leftAlphaBeta q p hq hδ =>
      left; left; exact ⟨q, M.blank, by simp [simRulesFor, hq, hδ]⟩
    | @pad0Tape a s =>
      left; right
      simp only [padRules, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨a, Or.inl ⟨s, Or.inl rfl⟩⟩
    | @pad0Beta a =>
      left; right
      simp only [padRules, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨a, Or.inr (Or.inl rfl)⟩
    | @pad1Tape a s =>
      left; right
      simp only [padRules, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨a, Or.inl ⟨s, Or.inr rfl⟩⟩
    | @pad1Beta a =>
      left; right
      simp only [padRules, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨a, Or.inr (Or.inr rfl)⟩
    | clean0 => exact Or.inr (Or.inl rfl)
    | clean1 => exact Or.inr (Or.inr rfl)

theorem U_M_strictlyLengthReducing {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : StrictlyLengthReducing (U_M M) := by
  intro ⟨l, r⟩ hr
  rw [mem_U_M_iff] at hr
  cases hr <;> simp

theorem U_M_lhs_no_z {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : ∀ r ∈ U_M M, Sym.z ∉ r.1 := by
  intro ⟨l, r⟩ hr
  rw [mem_U_M_iff] at hr
  cases hr <;> simp

theorem U_M_lhs_no_d_head {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : ∀ r ∈ U_M M, r.1.head? ≠ some Sym.d := by
  intro ⟨l, r⟩ hr
  rw [mem_U_M_iff] at hr
  cases hr <;> simp

theorem U_M_lhs_no_dollar_head {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : ∀ r ∈ U_M M, r.1.head? ≠ some Sym.dollar := by
  intro ⟨l, r⟩ hr
  rw [mem_U_M_iff] at hr
  cases hr <;> simp

/-- Helper: if `l₁` and `l₂` overlap at offset `k = p₂.length - p₁.length` with `p₁.length ≤ p₂.length`,
then for every `j`, if `k + j < l₁.length` and `j < l₂.length`, `l₁[k + j] = l₂[j]`. -/
theorem overlap_elem_eq {α : Type*} {p₁ l₁ q₁ p₂ l₂ q₂ : List α}
    (heq : p₁ ++ l₁ ++ q₁ = p₂ ++ l₂ ++ q₂) (hle : p₁.length ≤ p₂.length)
    (j : ℕ) (h1 : (p₂.length - p₁.length) + j < l₁.length) (h2 : j < l₂.length) :
    l₁[(p₂.length - p₁.length) + j]? = l₂[j]? := by
  have hget := congrArg (fun s => s[p₂.length + j]?) heq
  have hl : (p₁ ++ l₁ ++ q₁)[p₂.length + j]? = l₁[(p₂.length - p₁.length) + j]? := by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    congr 1; omega
  have hr : (p₂ ++ l₂ ++ q₂)[p₂.length + j]? = l₂[j]? := by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    congr 1; omega
  rw [← hl, hget, hr]

/-- Fast, structural proof that no two distinct occurrences of rules in `U_M` overlap. -/
theorem U_M_overlap_eq {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) {p₁ q₁ p₂ q₂ l₁ r₁ l₂ r₂ : List (Sym Q S)}
    (h1 : IsUMRule M l₁ r₁) (h2 : IsUMRule M l₂ r₂)
    (heq : p₁ ++ l₁ ++ q₁ = p₂ ++ l₂ ++ q₂)
    (hle : p₁.length ≤ p₂.length)
    (hov : p₂.length < p₁.length + l₁.length) :
    p₁ = p₂ ∧ l₁ = l₂ ∧ r₁ = r₂ ∧ q₁ = q₂ := by
  set k := p₂.length - p₁.length
  have hk : k < l₁.length := by omega
  have hget : ∀ j, k + j < l₁.length → j < l₂.length → l₁[k + j]? = l₂[j]? :=
    fun j hj1 hj2 => overlap_elem_eq heq hle j hj1 hj2
  have hl₂_pos : 0 < l₂.length := by cases h2 <;> simp
  -- Step 1: Rule out `k > 0` using `l₁[k]? = l₂[0]?` and the 2-step lookahead `[d, d]`!
  have hk0 : k = 0 := by
    by_contra hkpos
    have h0 := hget 0 (by omega) hl₂_pos
    have no_tape_or_beta_dd : ∀ c, (∃ a, c = Sym.tape a) ∨ c = Sym.beta →
        l₂[0]? = some c →
        (1 < l₂.length ∧ l₂[1]? ≠ some Sym.d) ∨ (2 < l₂.length ∧ l₂[2]? ≠ some Sym.d) := by
      rintro c (⟨a, rfl⟩ | rfl) hc <;> cases h2 <;> simp at hc ⊢
    have state_not_moveL : ∀ q s, l₂[0]? = some (Sym.state q) → l₂[1]? = some (Sym.tape s) →
        ∀ p, M.delta q s ≠ .moveL p := by
      intro q s hq hs p hδ; cases h2 <;> simp at hq hs <;> simp_all
    have state_beta_not_moveL : ∀ q, l₂[0]? = some (Sym.state q) → l₂[1]? = some Sym.beta →
        ∀ p, M.delta q M.blank ≠ .moveL p := by
      intro q hq hb p hδ; cases h2 <;> simp at hq hb <;> simp_all
    have head_ne_d : l₂[0]? ≠ some Sym.d := by cases h2 <;> simp
    have head_ne_dollar : l₂[0]? ≠ some Sym.dollar := by cases h2 <;> simp
    cases h1 with
    | writeTape hq hδ | writeBeta hq hδ | rightTape hq hδ | rightBeta hq hδ
    | pad0Tape | pad0Beta =>
      simp only [List.length_cons, List.length_nil] at hk
      have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk123 with hk' | hk' | hk'
      · rw [hk'] at h0 hget; simp at h0
        rcases no_tape_or_beta_dd _ (by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr rfl) h0.symm with
          ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
        · have e1 := hget 1 (by simp) hl1; simp at e1; exact hne1 e1.symm
        · have e2 := hget 2 (by simp) hl2; simp at e2; exact hne2 e2.symm
      · rw [hk'] at h0; simp at h0; exact head_ne_d h0.symm
      · rw [hk'] at h0; simp at h0; exact head_ne_d h0.symm
    | leftBarTape hq hδ | leftBarBeta hq hδ | leftAlphaTape hq hδ | leftAlphaBeta hq hδ =>
      simp only [List.length_cons, List.length_nil] at hk
      have hk1234 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk1234 with hk' | hk' | hk' | hk'
      · rw [hk'] at h0 hget; simp at h0
        have hl1 : 1 < l₂.length := by cases h2 <;> simp
        have e1 := hget 1 (by simp) hl1; simp at e1
        first
        | exact state_not_moveL _ _ h0.symm e1.symm _ hδ
        | exact state_beta_not_moveL _ h0.symm e1.symm _ hδ
      · rw [hk'] at h0 hget; simp at h0
        rcases no_tape_or_beta_dd _ (by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr rfl) h0.symm with
          ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
        · have e1 := hget 1 (by simp) hl1; simp at e1; exact hne1 e1.symm
        · have e2 := hget 2 (by simp) hl2; simp at e2; exact hne2 e2.symm
      · rw [hk'] at h0; simp at h0; exact head_ne_d h0.symm
      · rw [hk'] at h0; simp at h0; exact head_ne_d h0.symm
    | pad1Tape | pad1Beta =>
      simp only [List.length_cons, List.length_nil] at hk
      have hk1234 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk1234 with hk' | hk' | hk' | hk'
      · rw [hk'] at h0; simp at h0; exact head_ne_d h0.symm
      · rw [hk'] at h0 hget; simp at h0
        rcases no_tape_or_beta_dd _ (by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr rfl) h0.symm with
          ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
        · have e1 := hget 1 (by simp) hl1; simp at e1; exact hne1 e1.symm
        · have e2 := hget 2 (by simp) hl2; simp at e2; exact hne2 e2.symm
      · rw [hk'] at h0; simp at h0; exact head_ne_d h0.symm
      · rw [hk'] at h0; simp at h0; exact head_ne_d h0.symm
    | clean0 =>
      simp only [List.length_cons, List.length_nil] at hk
      have hk1 : k = 1 := by omega
      rw [hk1] at h0; simp at h0; exact head_ne_dollar h0.symm
    | clean1 =>
      simp only [List.length_cons, List.length_nil] at hk
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with hk' | hk'
      · rw [hk'] at h0; simp at h0; exact head_ne_d h0.symm
      · rw [hk'] at h0; simp at h0; exact head_ne_dollar h0.symm
  -- Step 2: Now `k = 0`, so `p₁ = p₂`, hence `l₁ ++ q₁ = l₂ ++ q₂`!
  have hplen : p₁.length = p₂.length := by omega
  have hpeq : p₁ = p₂ := by
    have htk := congrArg (List.take p₁.length) heq
    rw [List.take_append_of_le_length (by simp), List.take_append_of_le_length (le_refl _),
        List.take_length, hplen,
        List.take_append_of_le_length (by simp), List.take_append_of_le_length (le_refl _),
        List.take_length] at htk
    exact htk
  subst hpeq
  have hrest : l₁ ++ q₁ = l₂ ++ q₂ := by
    have h' : p₁ ++ (l₁ ++ q₁) = p₁ ++ (l₂ ++ q₂) := by simpa [List.append_assoc] using heq
    exact List.append_cancel_left h'
  have hlr : l₁ = l₂ ∧ r₁ = r₂ := by
    cases h1 <;> cases h2 <;> simp only [List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, false_and, and_false] at hrest
    all_goals simp_all
  rcases hlr with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, List.append_cancel_left hrest⟩

theorem T_M_confluent {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : Confluent (U_M M ++ zeroRules (Sym Q S) Sym.z) := by
  have hlr : StrictlyLengthReducing (U_M M ++ zeroRules (Sym Q S) Sym.z) := by
    intro r hr
    rw [List.mem_append] at hr
    rcases hr with hU | hZ
    · exact U_M_strictlyLengthReducing M r hU
    · exact zeroRules_strictlyLengthReducing (Sym Q S) Sym.z r hZ
  have hzsub : ∀ r ∈ zeroRules (Sym Q S) Sym.z, r ∈ U_M M ++ zeroRules (Sym Q S) Sym.z :=
    fun r hr => List.mem_append_right _ hr
  have hpres_z : ∀ {u v}, Step (U_M M ++ zeroRules (Sym Q S) Sym.z) u v → Sym.z ∈ u → Sym.z ∈ v := by
    intro u v hst hz
    rcases Step.iff.1 hst with ⟨p, q, l, r, hmem, rfl, rfl⟩
    rw [List.mem_append] at hmem
    rcases hmem with hU | hZ
    · simp only [List.mem_append] at hz ⊢
      rcases hz with (hp | hl) | hq
      · exact Or.inl (Or.inl hp)
      · exact False.elim (U_M_lhs_no_z M _ hU hl)
      · exact Or.inr hq
    · rw [mem_zeroRules_iff] at hZ
      rcases hZ with ⟨c, _, hr⟩; dsimp at hr; subst hr; simp
  apply newman_step hlr
  intro w u v hu hv
  by_cases hz : Sym.z ∈ w
  · exact ⟨[Sym.z], reduces_to_z_of_mem hzsub (hpres_z hu hz), reduces_to_z_of_mem hzsub (hpres_z hv hz)⟩
  · rcases Step.iff.1 hu with ⟨p₁, q₁, l₁, r₁, hr₁, rfl, rfl⟩
    rcases Step.iff.1 hv with ⟨p₂, q₂, l₂, r₂, hr₂, heq, rfl⟩
    have hl₁_nz : Sym.z ∉ l₁ := fun h => hz (by simp [h])
    have hl₂_nz : Sym.z ∉ l₂ := fun h => hz (by rw [heq]; simp [h])
    rcases two_occurrences_cases heq with ⟨m, hp₂, hq₁⟩ | ⟨m, hp₁, hq₂⟩ | ⟨hov₁, hov₂⟩
    · exact disjoint_join_lr hr₁ hr₂ hp₂ hq₁
    · obtain ⟨z, hz1, hz2⟩ := disjoint_join_lr hr₂ hr₁ hp₁ hq₂
      exact ⟨z, hz2, hz1⟩
    · have hU₁ : IsUMRule M l₁ r₁ := by
        rw [List.mem_append] at hr₁
        rcases hr₁ with hU | hZ
        · exact (mem_U_M_iff M l₁ r₁).1 hU
        · exfalso; rw [mem_zeroRules_iff] at hZ
          rcases hZ with ⟨c, h1 | h1, _⟩ <;> dsimp at h1 <;> subst h1 <;> exact hl₁_nz (by simp)
      have hU₂ : IsUMRule M l₂ r₂ := by
        rw [List.mem_append] at hr₂
        rcases hr₂ with hU | hZ
        · exact (mem_U_M_iff M l₂ r₂).1 hU
        · exfalso; rw [mem_zeroRules_iff] at hZ
          rcases hZ with ⟨c, h1 | h1, _⟩ <;> dsimp at h1 <;> subst h1 <;> exact hl₂_nz (by simp)
      by_cases hle : p₁.length ≤ p₂.length
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := U_M_overlap_eq M hU₁ hU₂ heq hle hov₂
        exact ⟨_, .refl, .refl⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := U_M_overlap_eq M hU₂ hU₁ heq.symm (by omega) hov₁
        exact ⟨_, .refl, .refl⟩

noncomputable def tmBaseSystem {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : BaseSystem (Sym Q S) where
  d := Sym.d
  dollar := Sym.dollar
  z := Sym.z
  hd_dollar := by intro h; cases h
  hd_z := by intro h; cases h
  hdollar_z := by intro h; cases h
  U := U_M M
  U_lr := U_M_strictlyLengthReducing M
  U_lhs_no_z := U_M_lhs_no_z M
  U_lhs_no_d_head := U_M_lhs_no_d_head M
  U_lhs_no_dollar_head := U_M_lhs_no_dollar_head M
  T_confluent := T_M_confluent M

/-! ### Part C (continued): Faithful Simulation & `tm_nonhalting_iff` -/

noncomputable abbrev T_M {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : SRS (Sym Q S) :=
  U_M M ++ zeroRules (Sym Q S) Sym.z

def encRight {Q S : Type*} : List (S × Fin 3) → List (Sym Q S)
  | [] => []
  | (s, e) :: rest => Sym.tape s :: List.replicate e.val Sym.d ++ encRight rest

def enc {Q S : Type*} (left : List S) (q : Q) (right : List (S × Fin 3)) (r : ℕ) : List (Sym Q S) :=
  [Sym.alpha] ++ left.reverse.map Sym.bar ++ [Sym.state q] ++ encRight right ++
  [Sym.beta] ++ List.replicate r Sym.d ++ [Sym.dollar]

def y_x {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) : List (Sym Q S) :=
  [Sym.alpha, Sym.state M.start] ++ x.map Sym.tape ++ [Sym.beta]

theorem encRight_zeros {Q S : Type*} (x : List S) :
    encRight (Q := Q) (x.map fun s => (s, (0 : Fin 3))) = x.map Sym.tape := by
  induction x with
  | nil => rfl
  | cons s xs ih => simp [encRight, ih]

theorem y_x_eq_enc {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) (n : ℕ) :
    y_x M x ++ List.replicate n Sym.d ++ [Sym.dollar] =
    enc [] M.start (x.map fun s => (s, (0 : Fin 3))) n := by
  simp [y_x, enc, encRight_zeros, List.append_assoc]

theorem y_x_ne_nil {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) : y_x M x ≠ [] := by
  simp [y_x]

theorem y_x_dollar_to_z {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) :
    Reduces (T_M M) (y_x M x ++ [Sym.dollar]) [Sym.z] := by
  have hr : ([Sym.beta, Sym.dollar], [Sym.z]) ∈ T_M M :=
    List.mem_append_left _ ((mem_U_M_iff M _ _).2 .clean0)
  have hst : Step (T_M M) (y_x M x ++ [Sym.dollar])
      ([Sym.alpha, Sym.state M.start] ++ x.map Sym.tape ++ [Sym.z]) := by
    have h1 := Step.mk (p := [Sym.alpha, Sym.state M.start] ++ x.map Sym.tape) (q := []) hr
    simpa [y_x, List.append_assoc] using h1
  exact Relation.ReflTransGen.head hst
    (reduces_to_z_of_mem (fun r hr => List.mem_append_right _ hr) (by simp))

theorem T_M_strictlyLengthReducing {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) : StrictlyLengthReducing (T_M M) := by
  intro r hr
  rw [List.mem_append] at hr
  rcases hr with hU | hZ
  · exact U_M_strictlyLengthReducing M r hU
  · exact zeroRules_strictlyLengthReducing (Sym Q S) Sym.z r hZ

def encTail {Q S : Type*} (right : List (S × Fin 3)) (r : ℕ) : List (Sym Q S) :=
  encRight right ++ [Sym.beta] ++ List.replicate r Sym.d ++ [Sym.dollar]

theorem enc_eq_append_tail {Q S : Type*} (left : List S) (q : Q) (right : List (S × Fin 3)) (r : ℕ) :
    enc left q right r = ([Sym.alpha] ++ left.reverse.map Sym.bar ++ [Sym.state q]) ++ encTail right r := by
  simp [enc, encTail, List.append_assoc]

/-- One padding transport step on `encTail right r` when `r ≥ 2` and some gap in `right` is `< 2`. -/
theorem exists_pad_step_tail {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) :
    ∀ (right : List (S × Fin 3)) (r : ℕ), 2 ≤ r → (∃ p ∈ right, p.2.val < 2) →
    ∃ right' r', right'.map Prod.fst = right.map Prod.fst ∧
      Step (T_M M) (encTail right r) (encTail right' r') := by
  intro right
  induction right with
  | nil => intro _ _ ⟨p, hp, _⟩; simp at hp
  | cons hd rest ih =>
    rcases hd with ⟨s, e⟩
    intro r hr hex
    by_cases hrest : ∃ p ∈ rest, p.2.val < 2
    · obtain ⟨rest', r', hmap, hst⟩ := ih r hr hrest
      refine ⟨(s, e) :: rest', r', by simp [hmap], ?_⟩
      have h1 := hst.append_left (Sym.tape s :: List.replicate e.val Sym.d)
      simpa [encTail, encRight, List.append_assoc] using h1
    · push Not at hrest
      have he_lt : e.val < 2 := by
        rcases hex with ⟨p, hp, hlt⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hpr
        · exact hlt
        · exact False.elim (Nat.not_lt.2 (hrest p hpr) hlt)
      have he01 : e = 0 ∨ e = 1 := by
        fin_cases e
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp at he_lt
      cases rest with
      | nil =>
        -- Right neighbor is `beta` with `r ≥ 2`: write `r = (r - 2) + 2`
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
        rcases he01 with rfl | rfl
        · refine ⟨[(s, 1)], r', by simp, ?_⟩
          have hrule : ([Sym.tape s, Sym.beta, Sym.d, Sym.d], [Sym.tape s, Sym.d, Sym.beta]) ∈ T_M M :=
            List.mem_append_left _ ((mem_U_M_iff M _ _).2 .pad0Beta)
          have hst := Step.mk (p := []) (q := List.replicate r' Sym.d ++ [Sym.dollar]) hrule
          simpa [encTail, encRight, List.replicate_succ, List.append_assoc] using hst
        · refine ⟨[(s, 2)], r', by simp, ?_⟩
          have hrule : ([Sym.tape s, Sym.d, Sym.beta, Sym.d, Sym.d], [Sym.tape s, Sym.d, Sym.d, Sym.beta]) ∈ T_M M :=
            List.mem_append_left _ ((mem_U_M_iff M _ _).2 .pad1Beta)
          have hst := Step.mk (p := []) (q := List.replicate r' Sym.d ++ [Sym.dollar]) hrule
          simpa [encTail, encRight, List.replicate_succ, List.append_assoc] using hst
      | cons hd2 rest2 =>
        rcases hd2 with ⟨s2, e2⟩
        have he2 : e2 = 2 := by
          have hge := hrest (s2, e2) (by simp)
          fin_cases e2 <;> simp at hge ⊢
        subst he2
        rcases he01 with rfl | rfl
        · refine ⟨(s, 1) :: (s2, 0) :: rest2, r, by simp, ?_⟩
          have hrule : ([Sym.tape s, Sym.tape s2, Sym.d, Sym.d], [Sym.tape s, Sym.d, Sym.tape s2]) ∈ T_M M :=
            List.mem_append_left _ ((mem_U_M_iff M _ _).2 .pad0Tape)
          have hst := Step.mk (p := []) (q := encRight rest2 ++ [Sym.beta] ++ List.replicate r Sym.d ++ [Sym.dollar]) hrule
          simpa [encTail, encRight, List.replicate_succ, List.append_assoc] using hst
        · refine ⟨(s, 2) :: (s2, 0) :: rest2, r, by simp, ?_⟩
          have hrule : ([Sym.tape s, Sym.d, Sym.tape s2, Sym.d, Sym.d], [Sym.tape s, Sym.d, Sym.d, Sym.tape s2]) ∈ T_M M :=
            List.mem_append_left _ ((mem_U_M_iff M _ _).2 .pad1Tape)
          have hst := Step.mk (p := []) (q := encRight rest2 ++ [Sym.beta] ++ List.replicate r Sym.d ++ [Sym.dollar]) hrule
          simpa [encTail, encRight, List.replicate_succ, List.append_assoc] using hst

/-- One simulation step from a fully-padded configuration `enc left q (right.map (_, 2)) (r + 2)` when `q ≠ M.halt`. -/
theorem sim_one_step {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (cfg : Config Q S) (hq : cfg.state ≠ M.halt) (r : ℕ) :
    ∃ right' r', r ≤ r' ∧ right'.map Prod.fst = (tmStep M cfg).right ∧
      Step (T_M M) (enc cfg.left cfg.state (cfg.right.map fun s => (s, (2 : Fin 3))) (r + 2))
                   (enc (tmStep M cfg).left (tmStep M cfg).state right' r') := by
  rcases cfg with ⟨left, q, right⟩
  dsimp at hq
  cases right with
  | nil =>
    cases hδ : M.delta q M.blank with
    | write p t =>
      refine ⟨[(t, 0)], r, le_refl _, by simp [tmStep, hq, hδ], ?_⟩
      have hrule : ([Sym.state q, Sym.beta, Sym.d, Sym.d], [Sym.state p, Sym.tape t, Sym.beta]) ∈ T_M M :=
        List.mem_append_left _ ((mem_U_M_iff M _ _).2 (.writeBeta hq hδ))
      have hst := Step.mk (p := [Sym.alpha] ++ left.reverse.map Sym.bar)
        (q := List.replicate r Sym.d ++ [Sym.dollar]) hrule
      simpa [tmStep, hq, hδ, enc, encRight, List.replicate_succ, List.append_assoc] using hst
    | moveR p =>
      refine ⟨[], r, le_refl _, by simp [tmStep, hq, hδ], ?_⟩
      have hrule : ([Sym.state q, Sym.beta, Sym.d, Sym.d], [Sym.bar M.blank, Sym.state p, Sym.beta]) ∈ T_M M :=
        List.mem_append_left _ ((mem_U_M_iff M _ _).2 (.rightBeta hq hδ))
      have hst := Step.mk (p := [Sym.alpha] ++ left.reverse.map Sym.bar)
        (q := List.replicate r Sym.d ++ [Sym.dollar]) hrule
      simpa [tmStep, hq, hδ, enc, encRight, List.replicate_succ, List.append_assoc] using hst
    | moveL p =>
      cases left with
      | nil =>
        refine ⟨[(M.blank, 0)], r, le_refl _, by simp [tmStep, hq, hδ], ?_⟩
        have hrule : ([Sym.alpha, Sym.state q, Sym.beta, Sym.d, Sym.d],
            [Sym.alpha, Sym.state p, Sym.tape M.blank, Sym.beta]) ∈ T_M M :=
          List.mem_append_left _ ((mem_U_M_iff M _ _).2 (.leftAlphaBeta hq hδ))
        have hst := Step.mk (p := []) (q := List.replicate r Sym.d ++ [Sym.dollar]) hrule
        simpa [tmStep, hq, hδ, enc, encRight, List.replicate_succ, List.append_assoc] using hst
      | cons a ls =>
        refine ⟨[(a, 0)], r, le_refl _, by simp [tmStep, hq, hδ], ?_⟩
        have hrule : ([Sym.bar a, Sym.state q, Sym.beta, Sym.d, Sym.d],
            [Sym.state p, Sym.tape a, Sym.beta]) ∈ T_M M :=
          List.mem_append_left _ ((mem_U_M_iff M _ _).2 (.leftBarBeta hq hδ))
        have hst := Step.mk (p := [Sym.alpha] ++ ls.reverse.map Sym.bar)
          (q := List.replicate r Sym.d ++ [Sym.dollar]) hrule
        simpa [tmStep, hq, hδ, enc, encRight, List.replicate_succ, List.append_assoc] using hst
  | cons s rest =>
    cases hδ : M.delta q s with
    | write p t =>
      refine ⟨(t, 0) :: rest.map fun c => (c, (2 : Fin 3)), r + 2, by omega, by simp [tmStep, hq, hδ, Function.comp_def], ?_⟩
      have hrule : ([Sym.state q, Sym.tape s, Sym.d, Sym.d], [Sym.state p, Sym.tape t]) ∈ T_M M :=
        List.mem_append_left _ ((mem_U_M_iff M _ _).2 (.writeTape hq hδ))
      have hst := Step.mk (p := [Sym.alpha] ++ left.reverse.map Sym.bar)
        (q := encRight (rest.map fun c => (c, (2 : Fin 3))) ++ [Sym.beta] ++ List.replicate (r + 2) Sym.d ++ [Sym.dollar]) hrule
      simpa [tmStep, hq, hδ, enc, encRight, List.replicate_succ, List.append_assoc] using hst
    | moveR p =>
      refine ⟨rest.map fun c => (c, (2 : Fin 3)), r + 2, by omega, by simp [tmStep, hq, hδ, Function.comp_def], ?_⟩
      have hrule : ([Sym.state q, Sym.tape s, Sym.d, Sym.d], [Sym.bar s, Sym.state p]) ∈ T_M M :=
        List.mem_append_left _ ((mem_U_M_iff M _ _).2 (.rightTape hq hδ))
      have hst := Step.mk (p := [Sym.alpha] ++ left.reverse.map Sym.bar)
        (q := encRight (rest.map fun c => (c, (2 : Fin 3))) ++ [Sym.beta] ++ List.replicate (r + 2) Sym.d ++ [Sym.dollar]) hrule
      simpa [tmStep, hq, hδ, enc, encRight, List.replicate_succ, List.append_assoc] using hst
    | moveL p =>
      cases left with
      | nil =>
        refine ⟨(M.blank, 0) :: (s, 0) :: rest.map fun c => (c, (2 : Fin 3)), r + 2,
          by omega, by simp [tmStep, hq, hδ, Function.comp_def], ?_⟩
        have hrule : ([Sym.alpha, Sym.state q, Sym.tape s, Sym.d, Sym.d],
            [Sym.alpha, Sym.state p, Sym.tape M.blank, Sym.tape s]) ∈ T_M M :=
          List.mem_append_left _ ((mem_U_M_iff M _ _).2 (.leftAlphaTape hq hδ))
        have hst := Step.mk (p := [])
          (q := encRight (rest.map fun c => (c, (2 : Fin 3))) ++ [Sym.beta] ++ List.replicate (r + 2) Sym.d ++ [Sym.dollar]) hrule
        simpa [tmStep, hq, hδ, enc, encRight, List.replicate_succ, List.append_assoc] using hst
      | cons a ls =>
        refine ⟨(a, 0) :: (s, 0) :: rest.map fun c => (c, (2 : Fin 3)), r + 2,
          by omega, by simp [tmStep, hq, hδ, Function.comp_def], ?_⟩
        have hrule : ([Sym.bar a, Sym.state q, Sym.tape s, Sym.d, Sym.d],
            [Sym.state p, Sym.tape a, Sym.tape s]) ∈ T_M M :=
          List.mem_append_left _ ((mem_U_M_iff M _ _).2 (.leftBarTape hq hδ))
        have hst := Step.mk (p := [Sym.alpha] ++ ls.reverse.map Sym.bar)
          (q := encRight (rest.map fun c => (c, (2 : Fin 3))) ++ [Sym.beta] ++ List.replicate (r + 2) Sym.d ++ [Sym.dollar]) hrule
        simpa [tmStep, hq, hδ, enc, encRight, List.replicate_succ, List.append_assoc] using hst

/-- Direction 1: If `M` does not halt on `x`, then `y_x d^n $ →_{T_M}* z` for EVERY `n : ℕ`. -/
theorem nonhalting_reduces_to_z {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) (hnh : ¬ Halts M x) :
    ∀ n : ℕ, Reduces (T_M M) (y_x M x ++ List.replicate n Sym.d ++ [Sym.dollar]) [Sym.z] := by
  have hmain : ∀ (m : ℕ) (t : ℕ) (right : List (S × Fin 3)) (r : ℕ),
      (enc (runTM M x t).left (runTM M x t).state right r).length = m →
      right.map Prod.fst = (runTM M x t).right →
      Reduces (T_M M) (enc (runTM M x t).left (runTM M x t).state right r) [Sym.z] := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro t right r hlen hmap
      by_cases hr2 : r < 2
      · -- Cleanup fires immediately!
        have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl
        · have hrule : ([Sym.beta, Sym.dollar], [Sym.z]) ∈ T_M M :=
            List.mem_append_left _ ((mem_U_M_iff M _ _).2 .clean0)
          have hst : Step (T_M M) (enc (runTM M x t).left (runTM M x t).state right 0)
              ([Sym.alpha] ++ (runTM M x t).left.reverse.map Sym.bar ++
                [Sym.state (runTM M x t).state] ++ encRight right ++ [Sym.z]) := by
            have h1 := Step.mk (p := [Sym.alpha] ++ (runTM M x t).left.reverse.map Sym.bar ++
                [Sym.state (runTM M x t).state] ++ encRight right) (q := []) hrule
            simpa [enc, List.append_assoc] using h1
          exact Relation.ReflTransGen.head hst
            (reduces_to_z_of_mem (fun r hr => List.mem_append_right _ hr) (by simp))
        · have hrule : ([Sym.beta, Sym.d, Sym.dollar], [Sym.z]) ∈ T_M M :=
            List.mem_append_left _ ((mem_U_M_iff M _ _).2 .clean1)
          have hst : Step (T_M M) (enc (runTM M x t).left (runTM M x t).state right 1)
              ([Sym.alpha] ++ (runTM M x t).left.reverse.map Sym.bar ++
                [Sym.state (runTM M x t).state] ++ encRight right ++ [Sym.z]) := by
            have h1 := Step.mk (p := [Sym.alpha] ++ (runTM M x t).left.reverse.map Sym.bar ++
                [Sym.state (runTM M x t).state] ++ encRight right) (q := []) hrule
            simpa [enc, List.append_assoc] using h1
          exact Relation.ReflTransGen.head hst
            (reduces_to_z_of_mem (fun r hr => List.mem_append_right _ hr) (by simp))
      · have hr_ge : 2 ≤ r := by omega
        by_cases hgap : ∃ p ∈ right, p.2.val < 2
        · -- Transport step fires!
          obtain ⟨right', r', hmap', hst_tail⟩ := exists_pad_step_tail M right r hr_ge hgap
          have hst : Step (T_M M) (enc (runTM M x t).left (runTM M x t).state right r)
              (enc (runTM M x t).left (runTM M x t).state right' r') := by
            rw [enc_eq_append_tail, enc_eq_append_tail]
            exact hst_tail.append_left _
          have hlt : (enc (runTM M x t).left (runTM M x t).state right' r').length < m :=
            hlen ▸ hst.length_lt (T_M_strictlyLengthReducing M)
          exact Relation.ReflTransGen.head hst (ih _ hlt t right' r' rfl (hmap'.trans hmap))
        · -- Every gap in `right` is `2`!
          push Not at hgap
          have hright_eq : right = (runTM M x t).right.map fun s => (s, (2 : Fin 3)) := by
            rw [← hmap]
            clear hlen hmap
            induction right with
            | nil => rfl
            | cons hd rest ih_r =>
              rcases hd with ⟨s, e⟩
              have he2 : e = 2 := by
                have := hgap (s, e) (by simp)
                fin_cases e <;> simp at this ⊢
              subst he2
              rw [List.map_cons, List.map_cons]
              congr 1
              exact ih_r (fun p hp => hgap p (by simp [hp]))
          have hq : (runTM M x t).state ≠ M.halt := fun h => hnh ⟨t, h⟩
          obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
          rw [hright_eq] at hlen ⊢
          obtain ⟨right', r'', _, hmap', hst⟩ := sim_one_step M (runTM M x t) hq r'
          have hlt : (enc (runTM M x (t + 1)).left (runTM M x (t + 1)).state right' r'').length < m :=
            hlen ▸ hst.length_lt (T_M_strictlyLengthReducing M)
          exact Relation.ReflTransGen.head hst (ih _ hlt (t + 1) right' r'' rfl hmap')
  intro n
  rw [y_x_eq_enc]
  exact hmain _ 0 (x.map fun s => (s, (0 : Fin 3))) n rfl (by simp [runTM, Function.comp_def])

/-- Constructive uniform padding: for every length `k`, there exists a uniform budget `N` filling
ANY `right` of length `k` to all `2`'s while leaving at least `r` tail `d`'s. -/
theorem fill_right_gaps_uniform {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ (right : List (S × Fin 3)), right.length = k → ∀ r : ℕ,
      ∃ r' : ℕ, r ≤ r' ∧
        Reduces (T_M M) (encTail right (r + N)) (encTail (right.map fun p => (p.1, (2 : Fin 3))) r') := by
  intro k
  induction k with
  | zero =>
    refine ⟨0, fun right hlen r => ?_⟩
    cases right with
    | nil => exact ⟨r, le_refl _, .refl⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    refine ⟨3 * N₁ + 4, fun right hlen r => ?_⟩
    cases right with
    | nil => simp at hlen
    | cons hd rest =>
      rcases hd with ⟨s, e⟩
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have lift_cons : ∀ (s' : S) (e' : Fin 3) {u v : List (S × Fin 3)} {r₁ r₂ : ℕ},
          Reduces (T_M M) (encTail u r₁) (encTail v r₂) →
          Reduces (T_M M) (encTail ((s', e') :: u) r₁) (encTail ((s', e') :: v) r₂) := by
        intro s' e' u v r₁ r₂ hred
        simpa [encTail, encRight, List.append_assoc] using
          hred.append_left (Sym.tape s' :: List.replicate e'.val Sym.d)
      -- One increment `(s, e₀) → (s, e₁)` on a filled `rest`, consuming at most `N₁ + 2` tail `d`'s:
      have inc_step : ∀ (e₀ e₁ : Fin 3), (e₀ = 0 ∧ e₁ = 1) ∨ (e₀ = 1 ∧ e₁ = 2) →
          ∀ r₀ : ℕ, ∃ r₁ : ℕ, r₀ ≤ r₁ ∧
            Reduces (T_M M)
              (encTail ((s, e₀) :: rest.map fun p => (p.1, (2 : Fin 3))) (r₀ + (N₁ + 2)))
              (encTail ((s, e₁) :: rest.map fun p => (p.1, (2 : Fin 3))) r₁) := by
        intro e₀ e₁ he01 r₀
        cases hrest : rest with
        | nil =>
          refine ⟨r₀ + N₁, by omega, ?_⟩
          have hr_eq : r₀ + (N₁ + 2) = (r₀ + N₁) + 2 := by omega
          rw [hr_eq]
          rcases he01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hrule : ([Sym.tape s, Sym.beta, Sym.d, Sym.d], [Sym.tape s, Sym.d, Sym.beta]) ∈ T_M M :=
              List.mem_append_left _ ((mem_U_M_iff M _ _).2 .pad0Beta)
            exact Relation.ReflTransGen.single (by
              simpa [encTail, encRight, List.replicate_succ, List.append_assoc] using
                Step.mk (p := []) (q := List.replicate (r₀ + N₁) Sym.d ++ [Sym.dollar]) hrule)
          · have hrule : ([Sym.tape s, Sym.d, Sym.beta, Sym.d, Sym.d], [Sym.tape s, Sym.d, Sym.d, Sym.beta]) ∈ T_M M :=
              List.mem_append_left _ ((mem_U_M_iff M _ _).2 .pad1Beta)
            exact Relation.ReflTransGen.single (by
              simpa [encTail, encRight, List.replicate_succ, List.append_assoc] using
                Step.mk (p := []) (q := List.replicate (r₀ + N₁) Sym.d ++ [Sym.dollar]) hrule)
        | cons hd2 rest2 =>
          rcases hd2 with ⟨s2, _⟩
          have hlen' : ((s2, (0 : Fin 3)) :: rest2.map fun p => (p.1, (2 : Fin 3))).length = k := by
            rw [hrest] at hlen; simpa using hlen
          obtain ⟨r₁, hr₁, hred₁⟩ := hN₁ ((s2, (0 : Fin 3)) :: rest2.map fun p => (p.1, (2 : Fin 3))) hlen' (r₀ + 2)
          refine ⟨r₁, by omega, ?_⟩
          have hstep : Step (T_M M)
              (encTail ((s, e₀) :: (s2, (2 : Fin 3)) :: rest2.map fun p => (p.1, (2 : Fin 3))) ((r₀ + 2) + N₁))
              (encTail ((s, e₁) :: (s2, (0 : Fin 3)) :: rest2.map fun p => (p.1, (2 : Fin 3))) ((r₀ + 2) + N₁)) := by
            rcases he01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hrule : ([Sym.tape s, Sym.tape s2, Sym.d, Sym.d], [Sym.tape s, Sym.d, Sym.tape s2]) ∈ T_M M :=
                List.mem_append_left _ ((mem_U_M_iff M _ _).2 .pad0Tape)
              have hst := Step.mk (p := []) (q := encRight (rest2.map fun p => (p.1, (2 : Fin 3))) ++
                [Sym.beta] ++ List.replicate ((r₀ + 2) + N₁) Sym.d ++ [Sym.dollar]) hrule
              convert hst using 1 <;> simp [encTail, encRight, List.replicate_succ, List.append_assoc]
            · have hrule : ([Sym.tape s, Sym.d, Sym.tape s2, Sym.d, Sym.d], [Sym.tape s, Sym.d, Sym.d, Sym.tape s2]) ∈ T_M M :=
                List.mem_append_left _ ((mem_U_M_iff M _ _).2 .pad1Tape)
              have hst := Step.mk (p := []) (q := encRight (rest2.map fun p => (p.1, (2 : Fin 3))) ++
                [Sym.beta] ++ List.replicate ((r₀ + 2) + N₁) Sym.d ++ [Sym.dollar]) hrule
              convert hst using 1 <;> simp [encTail, encRight, List.replicate_succ, List.append_assoc]
          have hrefill := lift_cons s e₁ hred₁
          have hmap2 : ((s2, (0 : Fin 3)) :: rest2.map fun p => (p.1, (2 : Fin 3))).map (fun p => (p.1, (2 : Fin 3))) =
              (s2, (2 : Fin 3)) :: rest2.map fun p => (p.1, (2 : Fin 3)) := by
            simp [List.map_map]
          rw [hmap2] at hrefill
          have heq_r : r₀ + (N₁ + 2) = (r₀ + 2) + N₁ := by omega
          rw [heq_r]
          simpa [List.map_cons] using Relation.ReflTransGen.head hstep hrefill
      -- Now fill `rest` first from `(r + (2 * N₁ + 4)) + N₁ = r + (3 * N₁ + 4)`
      obtain ⟨r₁, hr₁, hfill1⟩ := hN₁ rest hlen (r + (2 * N₁ + 4))
      have h1 : Reduces (T_M M) (encTail ((s, e) :: rest) (r + (3 * N₁ + 4)))
          (encTail ((s, e) :: rest.map fun p => (p.1, (2 : Fin 3))) r₁) := by
        have heq_r : r + (3 * N₁ + 4) = (r + (2 * N₁ + 4)) + N₁ := by omega
        rw [heq_r]
        exact lift_cons s e hfill1
      fin_cases e
      · -- `e = 0`: apply `inc_step 0 1`, then `inc_step 1 2`
        obtain ⟨r₂, hr₂, h2⟩ := inc_step 0 1 (Or.inl ⟨rfl, rfl⟩) (r₁ - (N₁ + 2))
        have hr1_eq : (r₁ - (N₁ + 2)) + (N₁ + 2) = r₁ := by omega
        rw [hr1_eq] at h2
        obtain ⟨r₃, hr₃, h3⟩ := inc_step 1 2 (Or.inr ⟨rfl, rfl⟩) (r₂ - (N₁ + 2))
        have hr2_eq : (r₂ - (N₁ + 2)) + (N₁ + 2) = r₂ := by omega
        rw [hr2_eq] at h3
        exact ⟨r₃, by omega, (h1.trans h2).trans h3⟩
      · -- `e = 1`: apply `inc_step 1 2`
        obtain ⟨r₂, hr₂, h2⟩ := inc_step 1 2 (Or.inr ⟨rfl, rfl⟩) (r₁ - (N₁ + 2))
        have hr1_eq : (r₁ - (N₁ + 2)) + (N₁ + 2) = r₁ := by omega
        rw [hr1_eq] at h2
        exact ⟨r₂, by omega, h1.trans h2⟩
      · -- `e = 2`: already filled!
        exact ⟨r₁, by omega, h1⟩

/-- Simulate `t` steps of `M` on `x` inside `T_M`, leaving at least `r_min` tail `d`'s. -/
theorem sim_t_steps {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) :
    ∀ (t r_min : ℕ), ∃ (N r_out : ℕ), r_min ≤ r_out ∧
      Reduces (T_M M)
        (enc [] M.start (x.map fun s => (s, (0 : Fin 3))) N)
        (enc (runTM M x t).left (runTM M x t).state ((runTM M x t).right.map fun s => (s, (2 : Fin 3))) r_out) := by
  intro t
  induction t with
  | zero =>
    intro r_min
    obtain ⟨N, hN⟩ := fill_right_gaps_uniform M (x.map fun s => (s, (0 : Fin 3))).length
    obtain ⟨r_out, hr_out, hred⟩ := hN (x.map fun s => (s, (0 : Fin 3))) rfl r_min
    refine ⟨r_min + N, r_out, hr_out, ?_⟩
    have h1 := hred.append_left ([Sym.alpha] ++ ([] : List S).reverse.map Sym.bar ++ [Sym.state M.start])
    simpa [runTM, enc_eq_append_tail, List.map_map, Function.comp_def] using h1
  | succ t ih =>
    intro r_min
    by_cases hq : (runTM M x t).state = M.halt
    · obtain ⟨N, r_out, hr_out, hred⟩ := ih r_min
      refine ⟨N, r_out, hr_out, ?_⟩
      simpa [runTM, tmStep, hq] using hred
    · obtain ⟨N_fill, hfill⟩ := fill_right_gaps_uniform M (runTM M x (t + 1)).right.length
      obtain ⟨N, r_mid, hr_mid, hred1⟩ := ih (r_min + N_fill + 2)
      obtain ⟨r_sub, hr_sub⟩ : ∃ r_sub, r_mid = r_sub + 2 := ⟨r_mid - 2, by omega⟩
      rw [hr_sub] at hred1
      obtain ⟨right', r', hr'_ge, hmap', hst⟩ := sim_one_step M (runTM M x t) hq r_sub
      have hlen' : right'.length = (runTM M x (t + 1)).right.length := by
        have := congrArg List.length hmap'
        simpa [runTM] using this
      obtain ⟨r_out, hr_out, hred_tail⟩ := hfill right' hlen' (r' - N_fill)
      have hr'_eq : (r' - N_fill) + N_fill = r' := by omega
      rw [hr'_eq] at hred_tail
      have hred2 : Reduces (T_M M)
          (enc (runTM M x (t + 1)).left (runTM M x (t + 1)).state right' r')
          (enc (runTM M x (t + 1)).left (runTM M x (t + 1)).state
            ((runTM M x (t + 1)).right.map fun s => (s, (2 : Fin 3))) r_out) := by
        rw [enc_eq_append_tail, enc_eq_append_tail]
        have hmap2 : right'.map (fun p => (p.1, (2 : Fin 3))) =
            (runTM M x (t + 1)).right.map fun s => (s, (2 : Fin 3)) := by
          rw [runTM, ← hmap', List.map_map]; rfl
        rw [← hmap2]
        exact hred_tail.append_left _
      exact ⟨N, r_out, by omega, (hred1.tail hst).trans hred2⟩

theorem sym_z_not_mem_enc {Q S : Type*} (left : List S) (q : Q) (right : List (S × Fin 3)) (r : ℕ) :
    Sym.z ∉ enc left q right r := by
  have hz_right : ∀ xs : List (S × Fin 3), Sym.z ∉ encRight (Q := Q) xs := by
    intro xs; induction xs with
    | nil => simp [encRight]
    | cons hd rest ih => rcases hd with ⟨s, e⟩; simp [encRight, ih]
  simp [enc, hz_right]

theorem sym_state_mem_enc {Q S : Type*} {left : List S} {q q' : Q} {right : List (S × Fin 3)} {r : ℕ}
    (h : Sym.state q' ∈ enc left q right r) : q' = q := by
  have hs_right : ∀ xs : List (S × Fin 3), Sym.state q' ∉ encRight xs := by
    intro xs; induction xs with
    | nil => simp [encRight]
    | cons hd rest ih => rcases hd with ⟨s, e⟩; simp [encRight, ih]
  simp [enc, hs_right] at h
  exact h

/-- Every occurrence of `Sym.tape a` in `enc left q (right.map (_, 2)) r` is followed by `[d, d]`,
and `Sym.beta` is followed by `d^r ++ [dollar]` (with `r ≥ 2`). Hence a halting padded word is `T_M`-irreducible! -/
theorem enc_halt_irreducible {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (left right : List S) (r : ℕ) (hr : 2 ≤ r) :
    ∀ v, ¬ Step (T_M M) (enc left M.halt (right.map fun s => (s, (2 : Fin 3))) r) v := by
  intro v hst
  rcases Step.iff.1 hst with ⟨p, q, l, rhs, hmem, heq, _⟩
  have hnz : Sym.z ∉ enc left M.halt (right.map fun s => (s, (2 : Fin 3))) r :=
    sym_z_not_mem_enc _ _ _ _
  have hU : IsUMRule M l rhs := by
    rw [List.mem_append] at hmem
    rcases hmem with hU | hZ
    · exact (mem_U_M_iff M l rhs).1 hU
    · exfalso; rw [mem_zeroRules_iff] at hZ
      rcases hZ with ⟨c, h1 | h1, _⟩ <;> dsimp at h1 <;> subst h1 <;> exact hnz (by rw [heq]; simp)
  -- Helper: in `encRight (xs.map (_, 2)) ++ [beta] ++ d^r ++ [dollar]`,
  -- (a) any `tape a` is immediately followed by `d, d` (so no `padRule` can match)
  -- (b) any `beta` is immediately followed by `d, d` (so no `cleanRule` can match)
  have hno_sub : ∀ (xs : List S),
      (∀ (a : S) (c : Sym Q S), (c ≠ Sym.d) →
        ∀ pa qa, encRight (Q := Q) (xs.map fun s => (s, (2 : Fin 3))) ++ [Sym.beta] ++
          List.replicate r Sym.d ++ [Sym.dollar] ≠ pa ++ [Sym.tape a, c] ++ qa) ∧
      (∀ (a : S) (c : Sym Q S), (c ≠ Sym.d) →
        ∀ pa qa, encRight (Q := Q) (xs.map fun s => (s, (2 : Fin 3))) ++ [Sym.beta] ++
          List.replicate r Sym.d ++ [Sym.dollar] ≠ pa ++ [Sym.tape a, Sym.d, c] ++ qa) ∧
      (∀ (pa qa : List (Sym Q S)),
        encRight (Q := Q) (xs.map fun s => (s, (2 : Fin 3))) ++ [Sym.beta] ++
          List.replicate r Sym.d ++ [Sym.dollar] ≠ pa ++ [Sym.beta, Sym.dollar] ++ qa) ∧
      (∀ (pa qa : List (Sym Q S)),
        encRight (Q := Q) (xs.map fun s => (s, (2 : Fin 3))) ++ [Sym.beta] ++
          List.replicate r Sym.d ++ [Sym.dollar] ≠ pa ++ [Sym.beta, Sym.d, Sym.dollar] ++ qa) := by
    intro xs
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    induction xs with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a c _ pa qa h
        have : (Sym.tape a : Sym Q S) ∈ [Sym.beta] ++ List.replicate (r' + 2) Sym.d ++ [Sym.dollar] := by
          simp only [List.map_nil, encRight, List.nil_append] at h; rw [h]; simp
        simp at this
      · intro a c _ pa qa h
        have : (Sym.tape a : Sym Q S) ∈ [Sym.beta] ++ List.replicate (r' + 2) Sym.d ++ [Sym.dollar] := by
          simp only [List.map_nil, encRight, List.nil_append] at h; rw [h]; simp
        simp at this
      · intro pa qa h
        simp only [List.map_nil, encRight, List.nil_append, List.replicate_succ, List.cons_append] at h
        cases pa with
        | nil => simp at h
        | cons x pa' =>
          simp only [List.cons_append, List.cons.injEq] at h
          have : (Sym.beta : Sym Q S) ∈ Sym.d :: (Sym.d :: (List.replicate r' Sym.d ++ [Sym.dollar])) := by
            rw [h.2]; simp
          simp at this
      · intro pa qa h
        simp only [List.map_nil, encRight, List.nil_append, List.replicate_succ, List.cons_append] at h
        cases pa with
        | nil => simp at h
        | cons x pa' =>
          simp only [List.cons_append, List.cons.injEq] at h
          have : (Sym.beta : Sym Q S) ∈ Sym.d :: (Sym.d :: (List.replicate r' Sym.d ++ [Sym.dollar])) := by
            rw [h.2]; simp
          simp at this
    | cons s xs ih =>
      rcases ih with ⟨ih1, ih2, ih3, ih4⟩
      have h2rep : List.replicate ((2 : Fin 3) : ℕ) (Sym.d : Sym Q S) = [Sym.d, Sym.d] := rfl
      have step_pa : ∀ (pat : List (Sym Q S)), pat ≠ [] →
          (pat.head? ≠ some Sym.d) →
          (∀ pa qa, encRight (Q := Q) (xs.map fun s => (s, (2 : Fin 3))) ++ [Sym.beta] ++
            List.replicate (r' + 2) Sym.d ++ [Sym.dollar] ≠ pa ++ pat ++ qa) →
          (∀ qa, Sym.tape s :: Sym.d :: Sym.d ::
            (encRight (Q := Q) (xs.map fun s => (s, (2 : Fin 3))) ++ [Sym.beta] ++
              List.replicate (r' + 2) Sym.d ++ [Sym.dollar]) ≠ pat ++ qa) →
          ∀ pa qa, encRight (Q := Q) ((s :: xs).map fun s => (s, (2 : Fin 3))) ++ [Sym.beta] ++
            List.replicate (r' + 2) Sym.d ++ [Sym.dollar] ≠ pa ++ pat ++ qa := by
        intro pat hne hhd hrec h0 pa qa h
        simp only [List.map_cons, encRight, h2rep, List.cons_append, List.nil_append, List.append_assoc] at h
        cases pa with
        | nil => exact h0 qa (by simpa [List.append_assoc] using h)
        | cons x1 pa1 =>
          simp only [List.cons_append, List.cons.injEq] at h
          cases pa1 with
          | nil =>
            cases pat with
            | nil => exact hne rfl
            | cons p0 ps =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
              exact hhd (by simp [h.2.1])
          | cons x2 pa2 =>
            simp only [List.cons_append, List.cons.injEq] at h
            cases pa2 with
            | nil =>
              cases pat with
              | nil => exact hne rfl
              | cons p0 ps =>
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
                exact hhd (by simp [h.2.2.1])
            | cons x3 pa3 =>
              simp only [List.cons_append, List.cons.injEq] at h
              exact hrec pa3 qa (by simpa [List.append_assoc] using h.2.2.2)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a c hc
        exact step_pa [Sym.tape a, c] (by simp) (by simp) (ih1 a c hc) (fun qa h => by simp [hc.symm] at h)
      · intro a c hc
        exact step_pa [Sym.tape a, Sym.d, c] (by simp) (by simp) (ih2 a c hc) (fun qa h => by simp [hc.symm] at h)
      · exact step_pa [Sym.beta, Sym.dollar] (by simp) (by simp) ih3 (fun qa h => by simp at h)
      · exact step_pa [Sym.beta, Sym.d, Sym.dollar] (by simp) (by simp) ih4 (fun qa h => by simp at h)
  -- Strip the left prefix `[alpha] ++ left.reverse.map bar ++ [state M.halt]` when `pat` starts with `tape` or `beta`:
  have strip_prefix : ∀ (pat : List (Sym Q S)), pat ≠ [] →
      (∀ x ∈ [Sym.alpha] ++ left.reverse.map Sym.bar ++ [Sym.state M.halt], pat.head? ≠ some x) →
      ∀ pa qa, enc left M.halt (right.map fun s => (s, (2 : Fin 3))) r = pa ++ pat ++ qa →
      ∃ pa', encTail (right.map fun s => (s, (2 : Fin 3))) r = pa' ++ pat ++ qa := by
    intro pat hpat_ne hdisj pa qa h
    rw [enc_eq_append_tail] at h
    set pref := [Sym.alpha] ++ left.reverse.map Sym.bar ++ [Sym.state M.halt]
    by_cases hle : pref.length ≤ pa.length
    · have hd := congrArg (List.drop pref.length) h
      rw [List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append,
          List.append_assoc, List.drop_append_of_le_length hle, ← List.append_assoc] at hd
      exact ⟨pa.drop pref.length, hd⟩
    · exfalso
      cases hpat : pat with
      | nil => exact hpat_ne hpat
      | cons p0 ps =>
        have hget := congrArg (fun s => s[pa.length]?) h
        have hl : (pref ++ encTail (right.map fun s => (s, (2 : Fin 3))) r)[pa.length]? = pref[pa.length]? :=
          List.getElem?_append_left (by omega)
        have hr : (pa ++ pat ++ qa)[pa.length]? = some p0 := by
          rw [List.getElem?_append_left (by simp [hpat]),
              List.getElem?_append_right (le_refl _), Nat.sub_self, hpat]
          rfl
        rw [hl, hr] at hget
        exact hdisj p0 (List.mem_of_getElem? hget) (by simp [hpat])
  rcases hno_sub right with ⟨hno1, hno2, hno3, hno4⟩
  cases hU with
  | writeTape hq _ | writeBeta hq _ | rightTape hq _ | rightBeta hq _
  | leftBarTape hq _ | leftBarBeta hq _ | leftAlphaTape hq _ | leftAlphaBeta hq _ =>
    exact hq (sym_state_mem_enc (by rw [heq]; simp))
  | @pad0Tape a s =>
    have heq' : enc left M.halt (right.map fun s => (s, (2 : Fin 3))) r =
        p ++ [Sym.tape a, Sym.tape s] ++ ([Sym.d, Sym.d] ++ q) := by simpa [List.append_assoc] using heq
    obtain ⟨pa', hpa'⟩ := strip_prefix [Sym.tape a, Sym.tape s] (by simp) (by intro x hx; simp at hx; rcases hx with rfl | ⟨_, _, rfl⟩ | rfl <;> simp) p _ heq'
    exact hno1 a (Sym.tape s) (by simp) pa' _ (by simpa [encTail, List.append_assoc] using hpa')
  | @pad0Beta a =>
    have heq' : enc left M.halt (right.map fun s => (s, (2 : Fin 3))) r =
        p ++ [Sym.tape a, Sym.beta] ++ ([Sym.d, Sym.d] ++ q) := by simpa [List.append_assoc] using heq
    obtain ⟨pa', hpa'⟩ := strip_prefix [Sym.tape a, Sym.beta] (by simp) (by intro x hx; simp at hx; rcases hx with rfl | ⟨_, _, rfl⟩ | rfl <;> simp) p _ heq'
    exact hno1 a Sym.beta (by simp) pa' _ (by simpa [encTail, List.append_assoc] using hpa')
  | @pad1Tape a s =>
    have heq' : enc left M.halt (right.map fun s => (s, (2 : Fin 3))) r =
        p ++ [Sym.tape a, Sym.d, Sym.tape s] ++ ([Sym.d, Sym.d] ++ q) := by simpa [List.append_assoc] using heq
    obtain ⟨pa', hpa'⟩ := strip_prefix [Sym.tape a, Sym.d, Sym.tape s] (by simp) (by intro x hx; simp at hx; rcases hx with rfl | ⟨_, _, rfl⟩ | rfl <;> simp) p _ heq'
    exact hno2 a (Sym.tape s) (by simp) pa' _ (by simpa [encTail, List.append_assoc] using hpa')
  | @pad1Beta a =>
    have heq' : enc left M.halt (right.map fun s => (s, (2 : Fin 3))) r =
        p ++ [Sym.tape a, Sym.d, Sym.beta] ++ ([Sym.d, Sym.d] ++ q) := by simpa [List.append_assoc] using heq
    obtain ⟨pa', hpa'⟩ := strip_prefix [Sym.tape a, Sym.d, Sym.beta] (by simp) (by intro x hx; simp at hx; rcases hx with rfl | ⟨_, _, rfl⟩ | rfl <;> simp) p _ heq'
    exact hno2 a Sym.beta (by simp) pa' _ (by simpa [encTail, List.append_assoc] using hpa')
  | clean0 =>
    obtain ⟨pa', hpa'⟩ := strip_prefix [Sym.beta, Sym.dollar] (by simp) (by intro x hx; simp at hx; rcases hx with rfl | ⟨_, _, rfl⟩ | rfl <;> simp) p q heq
    exact hno3 pa' q (by simpa [encTail, List.append_assoc] using hpa')
  | clean1 =>
    obtain ⟨pa', hpa'⟩ := strip_prefix [Sym.beta, Sym.d, Sym.dollar] (by simp) (by intro x hx; simp at hx; rcases hx with rfl | ⟨_, _, rfl⟩ | rfl <;> simp) p q heq
    exact hno4 pa' q (by simpa [encTail, List.append_assoc] using hpa')

/-- Direction 2: If `M` halts on `x`, then there exists `n : ℕ` such that `y_x d^n $` does NOT reduce to `z`. -/
theorem halting_not_reduces_to_z {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) (hh : Halts M x) :
    ∃ n : ℕ, ¬ Reduces (T_M M) (y_x M x ++ List.replicate n Sym.d ++ [Sym.dollar]) [Sym.z] := by
  rcases hh with ⟨t, ht⟩
  obtain ⟨N, r_out, hr_out, hred⟩ := sim_t_steps M x t 2
  refine ⟨N, fun htoz => ?_⟩
  rw [y_x_eq_enc] at htoz
  rw [ht] at hred
  obtain ⟨w, hw1, hw2⟩ := T_M_confluent M _ _ _ hred htoz
  have hw1_eq : w = enc (runTM M x t).left M.halt ((runTM M x t).right.map fun s => (s, (2 : Fin 3))) r_out := by
    cases Relation.ReflTransGen.cases_head hw1 with
    | inl h => exact h.symm
    | inr h =>
      rcases h with ⟨v, hv, _⟩
      exact False.elim (enc_halt_irreducible M _ _ r_out hr_out v hv)
  have hw2_eq : w = [Sym.z] := by
    cases Relation.ReflTransGen.cases_head hw2 with
    | inl h => exact h.symm
    | inr h =>
      rcases h with ⟨v, hv, _⟩
      exfalso
      rcases Step.iff.1 hv with ⟨p, q, l, r, hmem, heq, _⟩
      rw [List.mem_append] at hmem
      rcases hmem with hU | hZ
      · have hlen := congrArg List.length heq
        have hlt := U_M_strictlyLengthReducing M _ hU
        dsimp at hlt
        simp only [List.length_singleton, List.length_append] at hlen
        have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp0; subst hq0
        simp only [List.nil_append, List.append_nil] at heq
        exact U_M_lhs_no_z M _ hU (by rw [← heq]; simp)
      · rw [mem_zeroRules_iff] at hZ
        rcases hZ with ⟨c, h1 | h1, _⟩ <;> dsimp at h1 <;> subst h1 <;>
        · have hlen := congrArg List.length heq; simp at hlen; omega
  have hmemz : Sym.z ∈ enc (runTM M x t).left M.halt ((runTM M x t).right.map fun s => (s, (2 : Fin 3))) r_out := by
    rw [← hw1_eq, hw2_eq]; simp
  exact sym_z_not_mem_enc _ _ _ _ hmemz

theorem tm_nonhalting_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) :
    (∀ n : ℕ, Reduces (T_M M) (y_x M x ++ List.replicate n Sym.d ++ [Sym.dollar]) [Sym.z]) ↔
      ¬ Halts M x := by
  constructor
  · intro hall hh
    obtain ⟨n, hn⟩ := halting_not_reduces_to_z M x hh
    exact hn (hall n)
  · exact nonhalting_reduces_to_z M x

/-! ## Part D: Main Theorem — Undecidability Reduction for ARXC-30100 Problem 18(1) -/

noncomputable def R_M_x {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) : SRS (Ext (Sym Q S)) :=
  R_y (tmBaseSystem M) (y_x M x)

/-- **Main Theorem (ARXC-30100, Kfoury 2026 Problem 18(1)):**
For every finite deterministic micro-step Turing machine `M` and every input word `x`,
the effectively constructed finite string-rewriting system `R_M_x M x` is:
1. Strictly length-reducing (`|r| < |l|` for every rule `l → r`),
2. Confluent (Church–Rosser) before adding any commutation rule,
3. Confluent modulo the single commutation rule `C = {d B ↔ B d}` if and only if `M` does NOT halt on `x`,
4. Equivalently, `R_M_x M x ∪ {d B → B d, B d → d B}` is confluent if and only if `M` does NOT halt on `x`.

Hence, deciding whether a finite, strictly length-reducing, confluent SRS remains confluent
modulo a single commutation rule `a b ↔ b a` is undecidable (co-RE-hard / reduces the
complement of the Halting Problem). -/
theorem problem18_main {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    (M : MicroTM Q S) (x : List S) :
    StrictlyLengthReducing (R_M_x M x) ∧
    Confluent (R_M_x M x) ∧
    (ConfluentModC (R_M_x M x) (Ext.base Sym.d) Ext.B ↔ ¬ Halts M x) ∧
    (Confluent (R_M_x M x ++ commRules (Ext.base Sym.d) Ext.B) ↔ ¬ Halts M x) := by
  have hlr : StrictlyLengthReducing (R_M_x M x) :=
    R_y_strictlyLengthReducing (tmBaseSystem M) (y_x M x)
  have hconf : Confluent (R_M_x M x) :=
    R_y_confluent (tmBaseSystem M) (y_x M x) (y_x_dollar_to_z M x)
  have hmod : ConfluentModC (R_M_x M x) (Ext.base Sym.d) Ext.B ↔ ¬ Halts M x :=
    (R_y_confluentModC_iff (tmBaseSystem M) (y_x M x) (y_x_ne_nil M x) (y_x_dollar_to_z M x)).trans
      (tm_nonhalting_iff M x)
  have hunion : Confluent (R_M_x M x ++ commRules (Ext.base Sym.d) Ext.B) ↔ ¬ Halts M x :=
    (confluent_union_iff_confluentModC (R_M_x M x) (Ext.base Sym.d) Ext.B).trans hmod
  exact ⟨hlr, hconf, hmod, hunion⟩

end ARXC30100

