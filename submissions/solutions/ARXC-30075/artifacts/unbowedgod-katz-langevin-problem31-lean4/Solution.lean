import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace SpectrumInvariance

noncomputable section

private def fiberCount {X : Type*} [Fintype X] {p : ℕ} (g : X → Fin p) (t : Fin p) : ℤ :=
  ∑ x, if g x = t then 1 else 0

/-- Number of ordered pairs on which the two residue maps agree. -/
def collisions {X : Type*} [Fintype X] {p : ℕ} (g h : X → Fin p) : ℤ :=
  ∑ x, ∑ y, if g x = h y then 1 else 0

private theorem sum_fiberCount {X : Type*} [Fintype X] {p : ℕ} (g : X → Fin p) :
    ∑ t, fiberCount g t = Fintype.card X := by
  simp only [fiberCount]
  rw [Finset.sum_comm]
  simp

private theorem sum_root_fiberCount {X : Type*} [Fintype X] {p : ℕ}
    (g : X → Fin p) (z : ℂ) :
    (∑ x, z ^ (g x).val) = ∑ t, (fiberCount g t : ℂ) * z ^ t.val := by
  simp only [fiberCount, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, Finset.sum_mul,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem collisions_eq_sum {X : Type*} [Fintype X] {p : ℕ} (g h : X → Fin p) :
    collisions g h = ∑ t, fiberCount g t * fiberCount h t := by
  let term (t : Fin p) (x y : X) : ℤ :=
    (if g x = t then 1 else 0) * (if h y = t then 1 else 0)
  symm
  calc
    (∑ t, fiberCount g t * fiberCount h t) = ∑ t, ∑ x, ∑ y, term t x y := by
      simp only [fiberCount, Finset.sum_mul_sum, term]
    _ = ∑ x, ∑ y, ∑ t, term t x y := by
      rw [Finset.sum_comm (f := fun t x => ∑ y, term t x y)]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = collisions g h := by
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      simp [term, eq_comm]

/-- The collision counts give the squared distance between the fiber-size vectors. -/
def distance {X : Type*} [Fintype X] {p : ℕ} (g h : X → Fin p) : ℤ :=
  collisions g g + collisions h h - 2 * collisions g h

private theorem distance_eq_sum {X : Type*} [Fintype X] {p : ℕ} (g h : X → Fin p) :
    distance g h = ∑ t, (fiberCount g t - fiberCount h t) ^ 2 := by
  simp only [distance, collisions_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem distance_nonneg {X : Type*} [Fintype X] {p : ℕ} (g h : X → Fin p) :
    0 ≤ distance g h := by
  rw [distance_eq_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The collision distance detects equality of prime-order character sums on a common domain. -/
theorem distance_eq_zero_iff_character_sum {X : Type*} [Fintype X] {p : ℕ}
    (hp : p.Prime) {z : ℂ} (hz : IsPrimitiveRoot z p) (g h : X → Fin p) :
    distance g h = 0 ↔ (∑ x, z ^ (g x).val) = ∑ x, z ^ (h x).val := by
  have hdist : distance g h = 0 ↔ ∀ t, fiberCount g t = fiberCount h t := by
    rw [distance_eq_sum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp [sub_eq_zero]
  rw [hdist, sum_root_fiberCount, sum_root_fiberCount]
  constructor
  · intro hf
    simp only [hf]
  · intro hs
    let coefficients : Fin p → ℤ := fun t => fiberCount g t - fiberCount h t
    have hzero : ∑ t, (coefficients t : ℂ) * z ^ t.val = 0 := by
      simp only [coefficients, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hs, sub_self]
    have hequal := (hz.sum_eq_zero_iff_forall_eq_int hp coefficients).mp hzero
    let t₀ : Fin p := ⟨0, hp.pos⟩
    have htotal : ∑ t, coefficients t = 0 := by
      simp [coefficients, Finset.sum_sub_distrib, sum_fiberCount]
    have hprod : (p : ℤ) * coefficients t₀ = 0 := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_congr rfl (fun t (_ : t ∈ Finset.univ) => hequal t t₀)).symm.trans htotal
    have hbase : coefficients t₀ = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (by exact_mod_cast hp.ne_zero)
    intro t
    exact sub_eq_zero.mp ((hequal t t₀).trans hbase)

section FiniteField

variable (p : ℕ) [Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]

/-- Trace of the graph of `f` in the direction `(-a,b)`, represented in `Fin p`. -/
def traceResidue (f : K → K) (b a x : K) : Fin p :=
  let t := Algebra.trace (ZMod p) K (b * f x - a * x)
  ⟨t.val, ZMod.val_lt t⟩

/-- Fourier coefficient for the standard prime-order root used by the canonical character. -/
noncomputable def coefficient (f : K → K) (b a : K) : ℂ :=
  ∑ x, (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ (traceResidue p f b a x).val

/-- The full spectrum as a set of values, including the coefficient at zero frequency. -/
def spectrum (f : K → K) (b : K) : Set ℂ :=
  Set.range (coefficient p f b)

/-- Number of ordered graph-point pairs in the zero trace section for `(b,a,d,c)`. -/
def sectionCount (f : K → K) (b a d c : K) : ℤ :=
  collisions (traceResidue p f b a) (traceResidue p f d c)

theorem sectionCount_zero_trace (f : K → K) (b a d c : K) :
    sectionCount p f b a d c = ∑ x, ∑ y,
      if Algebra.trace (ZMod p) K (b * f x - a * x - (d * f y - c * y)) = 0 then 1 else 0 := by
  simp only [sectionCount, collisions]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  apply if_congr ?_ rfl rfl
  rw [map_sub, sub_eq_zero, Fin.ext_iff]
  exact (ZMod.val_injective p).eq_iff

/-- A directional obstruction to inclusion, computed entirely from integer section counts. -/
def obstruction (f : K → K) (b d : K) : ℤ :=
  ∑ a, ∏ c, (sectionCount p f b a b a + sectionCount p f d c d c - 2 * sectionCount p f b a d c)

private theorem obstruction_eq_sum_prod (f : K → K) (b d : K) :
    obstruction p f b d = ∑ a, ∏ c, distance (traceResidue p f b a) (traceResidue p f d c) := rfl

private theorem obstruction_nonneg (f : K → K) (b d : K) : 0 ≤ obstruction p f b d := by
  rw [obstruction_eq_sum_prod]
  exact Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => distance_nonneg _ _))

theorem obstruction_eq_zero_iff (f : K → K) (b d : K) :
    obstruction p f b d = 0 ↔ spectrum p f b ⊆ spectrum p f d := by
  have hp : p.Prime := Fact.out
  have hz := Complex.isPrimitiveRoot_exp p hp.ne_zero
  rw [obstruction_eq_sum_prod, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.prod_nonneg (fun _ _ => distance_nonneg _ _))]
  simp only [Finset.mem_univ, true_implies, Finset.prod_eq_zero_iff, true_and]
  constructor
  · rintro hs _ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hs a
    exact ⟨c, ((distance_eq_zero_iff_character_sum hp hz _ _).mp hc).symm⟩
  · intro hs a
    obtain ⟨c, hc⟩ := hs ⟨a, rfl⟩
    exact ⟨c, (distance_eq_zero_iff_character_sum hp hz _ _).mpr hc.symm⟩

/-- Katz–Langevin Problem 3.1. The full spectrum is unchanged under all nonzero output scalings
if and only if both directed integer obstructions vanish for each such scaling. -/
theorem problem_3_1 (f : K → K) :
    (∀ b : K, b ≠ 0 → spectrum p f b = spectrum p f 1) ↔
    (∀ b : K, b ≠ 0 → obstruction p f b 1 + obstruction p f 1 b = 0) := by
  constructor
  · intro hs b hb
    have h := hs b hb
    rw [(obstruction_eq_zero_iff p f b 1).mpr h.subset,
      (obstruction_eq_zero_iff p f 1 b).mpr h.symm.subset, add_zero]
  · intro hh b hb
    obtain ⟨hbd, hdb⟩ := (add_eq_zero_iff_of_nonneg
      (obstruction_nonneg p f b 1) (obstruction_nonneg p f 1 b)).mp (hh b hb)
    exact Set.Subset.antisymm ((obstruction_eq_zero_iff p f b 1).mp hbd)
      ((obstruction_eq_zero_iff p f 1 b).mp hdb)

end FiniteField

end

end SpectrumInvariance
