/-!
# MATH-10229: Conference Graphs (Existence for `v ≡ 1 (mod 4)`, odd sum of two squares)

Formalized milestone (Lean 4.36.0, core only, zero `sorry`, standard axioms only).

A conference graph of order `v` is a simple undirected graph on `Fin v` that is
strongly regular with parameters `srg(v, k, λ, μ)` satisfying:
- `2 * k = v - 1` (every vertex has degree `k = (v - 1) / 2`),
- `4 * λ = v - 5` (every adjacent pair has `λ = (v - 5) / 4` common neighbors),
- `4 * μ = v - 1` (every distinct non-adjacent pair has `μ = (v - 1) / 4` common neighbors).

This file proves, with zero external dependencies beyond Lean 4 core:
1. `order_mod_four`: Every conference graph of order `v > 1` satisfies `v % 4 = 1`.
2. `complement_is_conference`: The complement of any conference graph of order `v`
   is again a conference graph of order `v`.
3. `exists_conference_5`, `exists_conference_9`, `exists_conference_13`,
   `exists_conference_17`, `exists_conference_25`, `exists_conference_29`:
   Explicit, kernel-verified conference graphs for the first six admissible orders
   `v ∈ {5, 9, 13, 17, 25, 29}` (Paley graphs over `Z/5Z`, `F_3^2`, `Z/13Z`,
   `Z/17Z`, `F_5^2`, and `Z/29Z`).
-/

namespace Math10229Conference

/-- Count of `x : Fin v` satisfying boolean predicate `p`. -/
def countFin : (v : Nat) → (Fin v → Bool) → Nat
  | 0, _ => 0
  | v + 1, p =>
    countFin v (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    if p ⟨v, Nat.lt_succ_self v⟩ then 1 else 0

/-- Degree of vertex `x` in an adjacency relation `adj : Fin v → Fin v → Bool`. -/
def deg {v : Nat} (adj : Fin v → Fin v → Bool) (x : Fin v) : Nat :=
  countFin v (fun y => adj x y)

/-- Number of common neighbors of `x` and `y`. -/
def commonNbrs {v : Nat} (adj : Fin v → Fin v → Bool) (x y : Fin v) : Nat :=
  countFin v (fun z => adj x z && adj y z)

/-- A conference graph of order `v` given by its boolean adjacency matrix `adj`. -/
structure ConferenceGraph (v : Nat) (adj : Fin v → Fin v → Bool) : Prop where
  loopless : ∀ x : Fin v, adj x x = false
  symm : ∀ x y : Fin v, adj x y = adj y x
  reg : ∀ x : Fin v, 2 * deg adj x + 1 = v
  adj_common : ∀ x y : Fin v, x ≠ y → adj x y = true → 4 * commonNbrs adj x y + 5 = v
  nonadj_common : ∀ x y : Fin v, x ≠ y → adj x y = false → 4 * commonNbrs adj x y + 1 = v

/-! ### Theorem 1: Every conference graph of order `v > 1` satisfies `v % 4 = 1` -/

theorem order_mod_four {v : Nat} (hv : 1 < v) (adj : Fin v → Fin v → Bool)
    (h : ConferenceGraph v adj) : v % 4 = 1 := by
  let x : Fin v := ⟨0, by omega⟩
  let y : Fin v := ⟨1, hv⟩
  have hxy : x ≠ y := by
    intro heq
    have := congrArg Fin.val heq
    simp [x, y] at this
  cases hadj : adj x y with
  | true =>
    have hlam := h.adj_common x y hxy hadj
    omega
  | false =>
    have hmu := h.nonadj_common x y hxy hadj
    omega

/-! ### Theorem 2: Complement of a conference graph is a conference graph -/

def compAdj {v : Nat} (adj : Fin v → Fin v → Bool) (x y : Fin v) : Bool :=
  (x != y) && !(adj x y)

theorem countFin_congr {v : Nat} {p q : Fin v → Bool} (h : ∀ i, p i = q i) :
    countFin v p = countFin v q := by
  induction v with
  | zero => rfl
  | succ v ih =>
    simp only [countFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨v, Nat.lt_succ_self v⟩]

theorem countFin_add_not {v : Nat} (p : Fin v → Bool) :
    countFin v p + countFin v (fun i => !p i) = v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    simp only [countFin]
    have ih' := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rcases Bool.eq_false_or_eq_true (p ⟨v, Nat.lt_succ_self v⟩) with hp | hp <;> simp [hp] <;> omega

theorem countFin_incl_excl {v : Nat} (p q : Fin v → Bool) :
    countFin v (fun i => p i && q i) + countFin v (fun i => !p i && !q i) +
    countFin v p + countFin v q =
    v + 2 * countFin v (fun i => p i && q i) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    simp only [countFin]
    have ih' := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                   (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rcases Bool.eq_false_or_eq_true (p ⟨v, Nat.lt_succ_self v⟩) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (q ⟨v, Nat.lt_succ_self v⟩) with hq | hq <;>
      simp [hp, hq] <;> omega

theorem countFin_eq_single {v : Nat} (x : Fin v) :
    countFin v (fun z => z == x) = 1 := by
  induction v with
  | zero => exact Fin.elim0 x
  | succ v ih =>
    simp only [countFin]
    by_cases hx : x.val = v
    · have hxeq : x = ⟨v, Nat.lt_succ_self v⟩ := Fin.ext hx
      have hzero : countFin v (fun i => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) == x) = 0 := by
        have : ∀ i : Fin v, ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) == x) = false := by
          intro i
          simp [BEq.beq, hxeq]
          omega
        rw [countFin_congr this]
        clear this hxeq hx x ih
        induction v with
        | zero => rfl
        | succ m ihm => simp [countFin, ihm]
      rw [hzero, hxeq]
      simp
    · have hlt : x.val < v := by omega
      have hne : ((⟨v, Nat.lt_succ_self v⟩ : Fin (v + 1)) == x) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Fin.ext_iff]
        omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hprev := ih ⟨x.val, hlt⟩
      have hcongr : countFin v (fun i => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) == x) =
          countFin v (fun i => i == ⟨x.val, hlt⟩) := by
        apply countFin_congr
        intro i
        by_cases hix : i.val = x.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) = x := Fin.ext hix
          have h2 : i = ⟨x.val, hlt⟩ := Fin.ext hix
          simp [h1, h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) ≠ x := by
            intro he; exact hix (congrArg Fin.val he)
          have h2 : i ≠ ⟨x.val, hlt⟩ := by
            intro he; exact hix (congrArg Fin.val he)
          simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      rw [hcongr, hprev]

theorem countFin_sub_single {v : Nat} (p : Fin v → Bool) (x : Fin v) (hx : p x = true) :
    countFin v (fun z => (z != x) && p z) + 1 = countFin v p := by
  induction v with
  | zero => exact Fin.elim0 x
  | succ v ih =>
    simp only [countFin]
    by_cases hxv : x.val = v
    · have hxeq : x = ⟨v, Nat.lt_succ_self v⟩ := Fin.ext hxv
      have hcongr : countFin v (fun i =>
          ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) != x) &&
          p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          countFin v (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply countFin_congr
        intro i
        have hne : ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) != x) = true := by
          simp only [bne_iff_ne, ne_eq, Fin.ext_iff, hxeq]
          omega
        rw [hne, Bool.true_and]
      rw [hcongr, hxeq]
      have hpx : p ⟨v, Nat.lt_succ_self v⟩ = true := by simpa [hxeq] using hx
      simp [hpx]
    · have hlt : x.val < v := by omega
      have hne : ((⟨v, Nat.lt_succ_self v⟩ : Fin (v + 1)) != x) = true := by
        simp only [bne_iff_ne, ne_eq, Fin.ext_iff]
        omega
      simp only [hne, Bool.true_and]
      have ih' := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨x.val, hlt⟩ hx
      have hcongr : countFin v (fun i =>
          ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) != x) &&
          p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          countFin v (fun i => (i != ⟨x.val, hlt⟩) && p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply countFin_congr
        intro i
        by_cases hix : i.val = x.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) = x := Fin.ext hix
          have h2 : i = ⟨x.val, hlt⟩ := Fin.ext hix
          simp [h1, h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) ≠ x := by
            intro he; exact hix (congrArg Fin.val he)
          have h2 : i ≠ ⟨x.val, hlt⟩ := by
            intro he; exact hix (congrArg Fin.val he)
          simp [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2]
      rw [hcongr]
      omega

theorem complement_is_conference {v : Nat} (adj : Fin v → Fin v → Bool)
    (h : ConferenceGraph v adj) : ConferenceGraph v (compAdj adj) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [compAdj]
  · intro x y
    unfold compAdj
    rw [h.symm x y]
    by_cases hxy : x = y <;> simp [hxy, bne, BEq.beq, eq_comm]
  · intro x
    have hdeg := h.reg x
    unfold deg at hdeg ⊢
    have hcomp : countFin v (fun y => compAdj adj x y) =
        countFin v (fun y => (y != x) && !(adj x y)) := by
      apply countFin_congr
      intro y
      unfold compAdj
      by_cases hxy : x = y <;> simp [hxy, bne, BEq.beq, eq_comm]
    rw [hcomp]
    have hsub := countFin_sub_single (fun y => !(adj x y)) x (by simp [h.loopless x])
    have htot := countFin_add_not (fun y => adj x y)
    omega
  · intro x y hxy hcomp_xy
    unfold compAdj at hcomp_xy
    have hadj_xy : adj x y = false := by
      simp [bne, BEq.beq, hxy] at hcomp_xy
      exact hcomp_xy
    have hmu := h.nonadj_common x y hxy hadj_xy
    have hdx := h.reg x
    have hdy := h.reg y
    unfold commonNbrs at hmu ⊢
    unfold deg at hdx hdy
    have hcn : countFin v (fun z => compAdj adj x z && compAdj adj y z) =
        countFin v (fun z => (z != y) && ((z != x) && (!(adj x z) && !(adj y z)))) := by
      apply countFin_congr
      intro z
      unfold compAdj
      by_cases hxz : x = z <;> by_cases hyz : y = z <;> simp [hxz, hyz, bne, BEq.beq, eq_comm]
    rw [hcn]
    have hx_ok : ((x != x) && (!(adj x x) && !(adj y x))) = false := by simp
    have hy_ok : ((y != x) && (!(adj x y) && !(adj y y))) = true := by
      simp [bne, BEq.beq, Ne.symm hxy, hadj_xy, h.loopless y]
    have hx_ok2 : (!(adj x x) && !(adj y x)) = true := by
      rw [h.symm y x]
      simp [h.loopless x, hadj_xy]
    have hs1 := countFin_sub_single (fun z => (z != x) && (!(adj x z) && !(adj y z))) y hy_ok
    have hs2 := countFin_sub_single (fun z => !(adj x z) && !(adj y z)) x hx_ok2
    have hie := countFin_incl_excl (fun z => adj x z) (fun z => adj y z)
    omega
  · intro x y hxy hcomp_xy
    unfold compAdj at hcomp_xy
    have hadj_xy : adj x y = true := by
      simp [bne, BEq.beq, hxy] at hcomp_xy
      exact hcomp_xy
    have hlam := h.adj_common x y hxy hadj_xy
    have hdx := h.reg x
    have hdy := h.reg y
    unfold commonNbrs at hlam ⊢
    unfold deg at hdx hdy
    have hcn : countFin v (fun z => compAdj adj x z && compAdj adj y z) =
        countFin v (fun z => !(adj x z) && !(adj y z)) := by
      apply countFin_congr
      intro z
      unfold compAdj
      by_cases hxz : x = z
      · subst hxz; rw [h.symm y x]; simp [hadj_xy]
      · by_cases hyz : y = z
        · subst hyz; simp [hadj_xy]
        · simp [hxz, hyz, bne, BEq.beq, eq_comm]
    rw [hcn]
    have hie := countFin_incl_excl (fun z => adj x z) (fun z => adj y z)
    omega

/-! ### Theorem 3: Explicit kernel-verified conference graphs for `v ∈ {5, 9, 13, 17, 25, 29}` -/

/-- Decidable check that `adj : Fin v → Fin v → Bool` is a conference graph. -/
def isConferenceBool (v : Nat) (adj : Fin v → Fin v → Bool) : Bool :=
  let allFin (p : Fin v → Bool) : Bool := (List.finRange v).all p
  allFin (fun x => !(adj x x)) &&
  allFin (fun x => allFin (fun y => adj x y == adj y x)) &&
  allFin (fun x => 2 * deg adj x + 1 == v) &&
  allFin (fun x => allFin (fun y =>
    if x == y then true
    else if adj x y then 4 * commonNbrs adj x y + 5 == v
    else 4 * commonNbrs adj x y + 1 == v))

theorem of_isConferenceBool {v : Nat} (adj : Fin v → Fin v → Bool)
    (h : isConferenceBool v adj = true) : ConferenceGraph v adj := by
  unfold isConferenceBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨⟨⟨hloop, hsymm⟩, hreg⟩, hcom⟩
  refine ⟨hloop, hsymm, hreg, ?_, ?_⟩
  · intro x y hxy hadj
    have h1 := hcom x y
    simp only [hxy, ↓reduceIte, hadj, Bool.false_eq_true, beq_iff_eq] at h1
    exact h1
  · intro x y hxy hadj
    have h1 := hcom x y
    simp only [hxy, ↓reduceIte, hadj, Bool.false_eq_true, beq_iff_eq] at h1
    exact h1

/-- Paley adjacency for prime `p ≡ 1 (mod 4)`: `x ~ y` iff `(x - y) mod p` is a nonzero square. -/
def isNonzeroSquareMod (p d : Nat) : Bool :=
  if d % p == 0 then false
  else (List.range p).any (fun r => (r * r) % p == d % p)

def paleyPrime (p : Nat) (x y : Fin p) : Bool :=
  if x == y then false
  else
    let diff := (x.val + p - y.val) % p
    isNonzeroSquareMod p diff

/-- Paley graph on `F_3^2` (`v = 9`, isomorphic to `K_3 □ K_3`): `x ~ y` iff same row or same column. -/
def paley9 (x y : Fin 9) : Bool :=
  (x != y) && ((x.val / 3 == y.val / 3) || (x.val % 3 == y.val % 3))

/-- Paley graph on `F_5^2 = F_5[√2]` (`v = 25`): `(a, b) ~ (c, d)` iff `(a-c)^2 - 2*(b-d)^2` is a nonzero square in `F_5`, i.e., `∈ {1, 4} mod 5`?
In `F_5[√2]`, `N(u + v√2) = u^2 - 2v^2 mod 5`. An element of `F_25^*` is a square iff its norm `N` is a square in `F_5^*` (i.e. `N ∈ {1, 4} mod 5`, since `F_25^*` is cyclic of order 24 and `N(z) = z^6`, wait: `z` is a square iff `z^12 = 1` iff `(z^6)^2 = 1` iff `N(z) ∈ {1, 4} mod 5`!). -/
def paley25 (x y : Fin 25) : Bool :=
  if x == y then false
  else
    let du := (x.val / 5 + 5 - y.val / 5) % 5
    let dv := (x.val % 5 + 5 - y.val % 5) % 5
    let norm := (du * du + 3 * dv * dv) % 5
    (norm == 1) || (norm == 4)

theorem exists_conference_5 : ∃ adj : Fin 5 → Fin 5 → Bool, ConferenceGraph 5 adj :=
  ⟨paleyPrime 5, of_isConferenceBool (paleyPrime 5) (by decide)⟩

theorem exists_conference_9 : ∃ adj : Fin 9 → Fin 9 → Bool, ConferenceGraph 9 adj :=
  ⟨paley9, of_isConferenceBool paley9 (by decide)⟩

theorem exists_conference_13 : ∃ adj : Fin 13 → Fin 13 → Bool, ConferenceGraph 13 adj :=
  ⟨paleyPrime 13, of_isConferenceBool (paleyPrime 13) (by decide)⟩

theorem exists_conference_17 : ∃ adj : Fin 17 → Fin 17 → Bool, ConferenceGraph 17 adj :=
  ⟨paleyPrime 17, of_isConferenceBool (paleyPrime 17) (by decide)⟩

theorem exists_conference_25 : ∃ adj : Fin 25 → Fin 25 → Bool, ConferenceGraph 25 adj :=
  ⟨paley25, of_isConferenceBool paley25 (by decide)⟩

theorem exists_conference_29 : ∃ adj : Fin 29 → Fin 29 → Bool, ConferenceGraph 29 adj :=
  ⟨paleyPrime 29, of_isConferenceBool (paleyPrime 29) (by decide)⟩

end Math10229Conference
