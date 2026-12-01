import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset

namespace DifferenceSets

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Count the second entries of ordered pairs with difference g. -/
def multiplicity (D : Finset G) (g : G) : ℕ :=
  (D.filter fun y => g + y ∈ D).card

def IsDifferenceSet (D : Finset G) (k l : ℕ) : Prop :=
  D.card = k ∧ ∀ g : G, g ≠ 0 → multiplicity D g = l

def order (k l : ℕ) : ℕ := k - l

theorem multiplicity_eq_pair_count (D : Finset G) (g : G) :
    multiplicity D g = ((D ×ˢ D).filter fun xy => xy.1 - xy.2 = g).card := by
  apply Finset.card_bij (fun y _ => (g + y, y))
  · intro y hy
    obtain ⟨hyD, hgy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hgy, hyD⟩, add_sub_cancel_right ..⟩
  · intro a _ b _ hab
    exact congrArg Prod.snd hab
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    have h : x = g + y := sub_eq_iff_eq_add.mp heq
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, h ▸ hx⟩, Prod.ext h.symm rfl⟩

theorem translate (D : Finset G) (a : G) {k l : ℕ} (h : IsDifferenceSet D k l) :
    IsDifferenceSet (D.map (Equiv.addRight a).toEmbedding) k l := by
  refine ⟨(Finset.card_map _).trans h.1, ?_⟩
  intro g hg
  rw [← h.2 g hg]
  unfold multiplicity
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro y _
  change (g + (y + a) ∈ D.map (Equiv.addRight a).toEmbedding) ↔ _
  rw [← add_assoc]
  exact Finset.mem_map' ..

theorem cyclic7 : IsDifferenceSet ({0, 1, 3} : Finset (ZMod 7)) 3 1 := by
  unfold IsDifferenceSet
  decide

theorem cyclic13 : IsDifferenceSet ({0, 1, 3, 9} : Finset (ZMod 13)) 4 1 := by
  unfold IsDifferenceSet
  decide

theorem cyclic11 : IsDifferenceSet ({1, 3, 4, 5, 9} : Finset (ZMod 11)) 5 2 := by
  unfold IsDifferenceSet
  decide

theorem square4 : IsDifferenceSet
    ({(0,0), (0,1), (0,2), (1,0), (2,1), (3,2)} : Finset (ZMod 4 × ZMod 4)) 6 2 := by
  unfold IsDifferenceSet
  decide

abbrev Binary4 := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

theorem binary4 : IsDifferenceSet
    ({(0,0,0,0), (0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0), (1,1,1,1)} :
      Finset Binary4) 6 2 := by
  unfold IsDifferenceSet
  decide

theorem parameters16 : order 6 2 = 4 ∧ Nat.gcd 16 (order 6 2) = 4 := by decide

private def testShifts : List (ZMod 16) := [8, 4, 2, 1, 3, 5, 6, 7]

private def remaining := ((Finset.univ : Finset (ZMod 16)).erase 0).erase 8

/-- The available residues once an opposite pair has been translated to 0 and 8. -/
private def choices : List (ZMod 16) := [1,2,3,4,5,6,7,9,10,11,12,13,14,15]

private def failsTest (s : List (ZMod 16)) : Bool :=
  testShifts.any fun g => multiplicity (insert 0 (insert 8 s.toFinset)) g != 2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : (choices.sublistsLen 4).all failsTest = true := by decide

private theorem rejectNormalized {R : Finset (ZMod 16)} (hr : R ∈ remaining.powersetCard 4) :
    testShifts.any (fun g => multiplicity (insert 0 (insert 8 R)) g != 2) = true := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hr
  let s := choices.filter fun x => decide (x ∈ R)
  have hchoices : choices.toFinset = remaining := by decide
  have hs : s.toFinset = R := by
    ext x
    simp only [s, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hx
    exact List.mem_toFinset.mp (hchoices ▸ hsub hx)
  have hnd : choices.Nodup := by decide
  have hlen : s.length = 4 := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _), hs, hcard]
  have hm : s ∈ choices.sublistsLen 4 := List.mem_sublistsLen.mpr ⟨List.filter_sublist, hlen⟩
  simpa only [failsTest, hs] using List.all_eq_true.mp checked s hm

/-- Every six-subset of the cyclic group fails at least one required count. -/
theorem cyclic16 : ¬ ∃ D : Finset (ZMod 16), IsDifferenceSet D 6 2 := by
  rintro ⟨D, hD⟩
  have h8 := hD.2 8 (by decide)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < multiplicity D 8 by omega)
  obtain ⟨hyD, h8y⟩ := Finset.mem_filter.mp hy
  let E := D.map (Equiv.addRight (-y)).toEmbedding
  have hE : IsDifferenceSet E 6 2 := translate D (-y) hD
  have h0 : 0 ∈ E := Finset.mem_map.mpr ⟨y, hyD, by simp⟩
  have h8E : 8 ∈ E := Finset.mem_map.mpr ⟨8 + y, h8y, by simp⟩
  have h8' : 8 ∈ E.erase 0 := Finset.mem_erase.mpr ⟨by decide, h8E⟩
  let R := (E.erase 0).erase 8
  have hR : R ∈ remaining.powersetCard 4 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.subset_univ E)), ?_⟩
    simp [R, Finset.card_erase_of_mem h8', Finset.card_erase_of_mem h0, hE.1]
  have rebuild : insert 0 (insert 8 R) = E := by
    simp [R, Finset.insert_erase h8', Finset.insert_erase h0]
  obtain ⟨g, hg, hbad⟩ := List.any_eq_true.mp (rejectNormalized hR)
  have hn : (0 : ZMod 16) ∉ testShifts := by decide
  have hne : g ≠ 0 := fun he => hn (he ▸ hg)
  simp [rebuild, hE.2 g hne] at hbad

end DifferenceSets
