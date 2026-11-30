import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Abel

/-!
Arithmetic and face comparison for arXiv:2406.00790v3, Problem 1.

This file verifies the affine lift, its maximal-length boundary, downward
closure of the two families of faces, the incidence test for the
relative Koszul strand, and the chain-level cone/relative comparison. The identifications with the completed semigroup
ring and algebraic Tor are proved in SOLUTION.md.
-/

namespace ARXM30032

variable {e : ℕ}

/-- A word represents the factorization given by its multiplicities. -/
def weight (g : Fin e → ℤ) (a : List (Fin e)) : ℤ :=
  (a.map g).sum

/-- A degree of the affine lift has a word of at least that length. -/
def InLift (g : Fin e → ℤ) (s j : ℤ) : Prop :=
  ∃ a : List (Fin e), weight g a = s ∧ j ≤ (a.length : ℤ)

/-- The degrees left by killing the extra monomial of degree (0,-1). -/
def Survives (g : Fin e → ℤ) (s j : ℤ) : Prop :=
  InLift g s j ∧ ¬ InLift g s (j + 1)

theorem inLift_iff_generated (g : Fin e → ℤ) (s j : ℤ) :
    InLift g s j ↔ ∃ (a : List (Fin e)) (b : ℕ),
      weight g a = s ∧ (a.length : ℤ) - (b : ℤ) = j := by
  constructor
  · rintro ⟨a, ha, hj⟩
    refine ⟨a, ((a.length : ℤ) - j).toNat, ha, ?_⟩
    omega
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨a, ha, by omega⟩

theorem survives_iff_maximal (g : Fin e → ℤ) (s j : ℤ) :
    Survives g s j ↔
      (∃ a : List (Fin e), weight g a = s ∧ (a.length : ℤ) = j) ∧
      (∀ a : List (Fin e), weight g a = s → (a.length : ℤ) ≤ j) := by
  constructor
  · rintro ⟨⟨a, ha, haj⟩, hn⟩
    have hmax : ∀ b : List (Fin e), weight g b = s → (b.length : ℤ) ≤ j := by
      intro b hb
      by_contra! h
      exact hn ⟨b, hb, by omega⟩
    exact ⟨⟨a, ha, le_antisymm (hmax a ha) haj⟩, hmax⟩
  · rintro ⟨⟨a, ha, haj⟩, hmax⟩
    refine ⟨⟨a, ha, by omega⟩, ?_⟩
    rintro ⟨b, hb, hbj⟩
    have := hmax b hb
    omega

theorem inLift_add {g : Fin e → ℤ} {s t j l : ℤ}
    (hs : InLift g s j) (ht : InLift g t l) :
    InLift g (s + t) (j + l) := by
  obtain ⟨a, ha, hla⟩ := hs
  obtain ⟨b, hb, hlb⟩ := ht
  refine ⟨a ++ b, ?_, ?_⟩
  · simp [weight, List.sum_append, ← ha, ← hb]
  · simp only [List.length_append, Int.natCast_add]
    omega

theorem inLift_mono {g : Fin e → ℤ} {s j l : ℤ}
    (h : j ≤ l) : InLift g s l → InLift g s j := by
  rintro ⟨a, ha, hl⟩
  exact ⟨a, ha, le_trans h hl⟩

def faceWeight (g : Fin e → ℤ) (F : Finset (Fin e)) : ℤ :=
  ∑ u ∈ F, g u

/-- The first test defines old faces, the second test defines faces with the apex. -/
def Face (g : Fin e → ℤ) (s j : ℤ) (F : Finset (Fin e)) (apex : Bool) : Prop :=
  InLift g (s - faceWeight g F) (j - (F.card : ℤ) + if apex then 1 else 0)

theorem face_nested {g : Fin e → ℤ} {s j : ℤ} {F : Finset (Fin e)}
    (h : Face g s j F true) : Face g s j F false := by
  unfold Face at *
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at *
  exact inLift_mono (by omega) h

theorem face_downward {g : Fin e → ℤ} {s j : ℤ} {F H : Finset (Fin e)}
    {apex : Bool} (hs : H ⊆ F) (h : Face g s j F apex) : Face g s j H apex := by
  have hw : faceWeight g (F \ H) + faceWeight g H = faceWeight g F := by
    exact Finset.sum_sdiff hs
  have hc : ((F \ H).card : ℤ) + (H.card : ℤ) = (F.card : ℤ) := by
    have hh := Finset.card_le_card hs
    rw [Finset.card_sdiff_of_subset hs]
    omega
  have hadd : InLift g (faceWeight g (F \ H)) ((F \ H).card : ℤ) := by
    refine ⟨(F \ H).toList, ?_, ?_⟩
    · simp [weight, faceWeight]
    · simp
  unfold Face at *
  convert inLift_add h hadd using 1 <;> omega

/-- The old face is a basis index after regular specialization exactly
    when it is present without the apex and absent with the apex. -/
theorem relative_face_iff {g : Fin e → ℤ} {s j : ℤ} {F : Finset (Fin e)} :
    (Face g s j F false ∧ ¬ Face g s j F true) ↔
      Survives g (s - faceWeight g F) (j - (F.card : ℤ)) := by
  simp [Face, Survives]

/-- The weight and length shift when an original vertex is deleted. -/
theorem erase_residual (g : Fin e → ℤ) (s j : ℤ)
    {F : Finset (Fin e)} {u : Fin e} (hu : u ∈ F) :
    (s - faceWeight g (F.erase u), j - ((F.erase u).card : ℤ)) =
      (s - faceWeight g F + g u, j - (F.card : ℤ) + 1) := by
  have hw : faceWeight g (F.erase u) + g u = faceWeight g F :=
    Finset.sum_erase_add F g hu
  have hc : 1 ≤ F.card := Finset.card_pos.mpr ⟨u, hu⟩
  rw [Finset.card_erase_of_mem hu]
  congr 1 <;> omega

/-- A Koszul term for deleting an original vertex survives multiplication
    exactly when the incidence survives projection to the relative complex. -/
theorem koszul_incidence_iff {g : Fin e → ℤ} {s j : ℤ}
    {F : Finset (Fin e)} {u : Fin e} (hu : u ∈ F) :
    (Face g s j (F.erase u) false ∧ ¬ Face g s j (F.erase u) true) ↔
      Survives g (s - faceWeight g F + g u) (j - (F.card : ℤ) + 1) := by
  rw [relative_face_iff]
  exact congrArg (fun p : ℤ × ℤ => Survives g p.1 p.2) (erase_residual g s j hu) |>.to_iff

end ARXM30032

namespace ARXM30032

section ConeComparison

variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable (d : V →+ W) (B : AddSubgroup W)

/-- The cycle equation in the cone of the inclusion, with the apex first.
    The second cycle equation follows from the square-zero identity downstairs. -/
structure ConeCycle where
  base : V
  tip : B
  closed : d base + (tip : W) = 0

theorem ConeCycle.tip_eq (c : ConeCycle d B) : (c.tip : W) = -d c.base :=
  eq_neg_of_add_eq_zero_right c.closed

/-- A chain represents a relative cycle if its differential lies in the subcomplex. -/
abbrev RelativeCycle := {v : V // d v ∈ B}

/-- Projection off the cone coordinate and its unique inverse on cycles. -/
def coneCycleEquiv : ConeCycle d B ≃ RelativeCycle d B where
  toFun c := ⟨c.base, by
    have h := B.neg_mem c.tip.property
    rw [c.tip_eq, neg_neg] at h
    exact h⟩
  invFun v := ⟨v.val, ⟨-d v.val, B.neg_mem v.property⟩, add_neg_cancel _⟩
  left_inv c := by
    have hx := c.tip_eq.symm
    rcases c with ⟨base, ⟨tip, htip⟩, closed⟩
    change -d base = tip at hx
    subst tip
    rfl
  right_inv _ := rfl

/-- Projection preserves and reflects boundary equivalence of cone cycles.
    In the relative complex the second coordinate of a boundary is omitted. -/
theorem cone_boundary_iff (dPrev : U →+ V) (hd : ∀ u, d (dPrev u) = 0)
    (A : AddSubgroup V) (c c' : ConeCycle d B) :
    (∃ u : U, ∃ a : A,
      c.base - c'.base = dPrev u + (a : V) ∧
      (c.tip : W) - (c'.tip : W) = -d (a : V)) ↔
    (∃ u : U, ∃ a : A, c.base - c'.base = dPrev u + (a : V)) := by
  constructor
  · rintro ⟨u, a, hbase, _⟩
    exact ⟨u, a, hbase⟩
  · rintro ⟨u, a, hbase⟩
    refine ⟨u, a, hbase, ?_⟩
    calc
      (c.tip : W) - (c'.tip : W) = -(d (c.base - c'.base)) := by
        rw [c.tip_eq, c'.tip_eq, map_sub, neg_sub_neg]
        exact (neg_sub _ _).symm
      _ = -d (a : V) := by rw [hbase, map_add, hd, zero_add]

private def relativeBoundaries (dPrev : U →+ V) (A : AddSubgroup V) :
    Setoid (RelativeCycle d B) where
  r x y := ∃ u : U, ∃ a : A, x.val - y.val = dPrev u + (a : V)
  iseqv := {
    refl x := ⟨0, 0, by simp⟩
    symm := by
      rintro x y ⟨u, a, h⟩
      refine ⟨-u, -a, ?_⟩
      calc
        y.val - x.val = -(x.val - y.val) := by abel
        _ = dPrev (-u) + ((-a : A) : V) := by rw [h, map_neg]; simp [add_comm]
    trans := by
      rintro x y z ⟨u, a, h⟩ ⟨u', a', h'⟩
      refine ⟨u + u', a + a', ?_⟩
      calc
        x.val - z.val = (x.val - y.val) + (y.val - z.val) := by abel
        _ = dPrev (u + u') + ((a + a' : A) : V) := by
          rw [h, h', map_add]
          change dPrev u + (a : V) + (dPrev u' + (a' : V)) =
            dPrev u + dPrev u' + ((a : V) + (a' : V))
          abel
  }

/-- The equivalence descends to homology classes, with cone boundaries given
    by the two-coordinate boundary formula in the statement. -/
def coneHomologyEquiv (dPrev : U →+ V) (hd : ∀ u, d (dPrev u) = 0)
    (A : AddSubgroup V) :
    Quot (fun c c' : ConeCycle d B => ∃ u : U, ∃ a : A,
      c.base - c'.base = dPrev u + (a : V) ∧
      (c.tip : W) - (c'.tip : W) = -d (a : V)) ≃
    Quotient (relativeBoundaries d B dPrev A) :=
  Quot.congr (coneCycleEquiv d B) (fun c c' => cone_boundary_iff d B dPrev hd A c c')

end ConeComparison

end ARXM30032
