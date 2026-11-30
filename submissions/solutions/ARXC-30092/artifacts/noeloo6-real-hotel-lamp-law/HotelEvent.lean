import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set

namespace RealHotel

variable {I : Type*} [MeasurableSpace I]

def lamp (I : Type*) : Set (I → I) := {x | ∃ r, x r = r}

/-- Any product-measurable subset of the lamp event has probability zero
whenever the probability of a match in each named room is zero. -/
theorem measurable_inside_lamp_null (μ : Measure (I → I))
    (noAtoms : ∀ r : I, μ {x : I → I | x r = r} = 0)
    (move : I → I) (moves : ∀ r, move r ≠ r)
    {s : Set (I → I)} (hs : MeasurableSet s) (inside : s ⊆ lamp I) : μ s = 0 := by
  classical
  obtain ⟨J, t, hJ, ht⟩ := MeasureTheory.MeasurableSet.eq_preimage_restrict_countable hs
  apply measure_mono_null (t := ⋃ r ∈ J, {x : I → I | x r = r})
  · intro x hx
    by_contra habsent
    let y : I → I := fun r => if r ∈ J then x r else move r
    have heq : J.domRestrict y = J.domRestrict x := by
      funext r
      change (if (r : I) ∈ J then x r else move r) = x r
      simp [r.property]
    have hy : y ∈ s := by
      rw [ht] at hx ⊢
      change J.domRestrict y ∈ t
      rwa [heq]
    obtain ⟨r, hr⟩ := inside hy
    by_cases h : r ∈ J
    · have hmatch : x r = r := by simpa [y, h] using hr
      exact habsent (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨h, hmatch⟩⟩)
    · exact moves r (by simpa [y, h] using hr)
  · exact (measure_biUnion_null_iff hJ).2 (fun r _ => noAtoms r)

/-- Every nonempty product-measurable set on an uncountable hotel contains
a path on which the lamp lights. -/
theorem measurable_meets_lamp [Uncountable I] {s : Set (I → I)}
    (hs : MeasurableSet s) (hne : s.Nonempty) : (s ∩ lamp I).Nonempty := by
  classical
  obtain ⟨J, t, hJ, ht⟩ := MeasureTheory.MeasurableSet.eq_preimage_restrict_countable hs
  obtain ⟨x, hx⟩ := hne
  have hout : ∃ r : I, r ∉ J := by
    by_contra! h
    exact Set.not_countable_univ (hJ.mono (fun r _ => h r))
  obtain ⟨r, hr⟩ := hout
  let y : I → I := fun i => if i ∈ J then x i else i
  have heq : J.domRestrict y = J.domRestrict x := by
    funext i
    change (if (i : I) ∈ J then x i else i) = x i
    simp [i.property]
  refine ⟨y, ?_, ⟨r, ?_⟩⟩
  · rw [ht] at hx ⊢
    change J.domRestrict y ∈ t
    rwa [heq]
  · simp [y, hr]

end RealHotel
