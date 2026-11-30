import Mathlib

/-! Levi, Problem 1, Question 1 of arXiv:2110.10750v2, fixed translation direction. -/

noncomputable section

namespace LatticeClicks

abbrev Point := ℝ × ℝ

def firstGraph (y : ℝ) : ℝ := min y (3 - 2 * y)

def secondGraph (y : ℝ) : ℝ :=
  firstGraph y + max (y - 3) 0 - max (-y - 3) 0

def arc (f : ℝ → ℝ) : Set Point :=
  (fun y => (f y, y)) '' Set.Icc (-5) 5

theorem firstGraph_continuous : Continuous firstGraph := by
  unfold firstGraph
  exact continuous_id.min (by fun_prop)

theorem secondGraph_continuous : Continuous secondGraph := by
  unfold secondGraph
  have first := firstGraph_continuous
  exact (first.add ((by fun_prop : Continuous fun y : ℝ => y - 3).max continuous_const)).sub
    ((by fun_prop : Continuous fun y : ℝ => -y - 3).max continuous_const)

theorem graphParam_injective (f : ℝ → ℝ) :
    Function.Injective (fun y => (f y, y)) :=
  fun _ _ h => congrArg Prod.snd h

def reflectOuter (y : ℝ) : ℝ := if |y| ≤ 3 then y else -y

theorem secondGraph_eq (y : ℝ) : secondGraph y = firstGraph (reflectOuter y) := by
  unfold secondGraph reflectOuter firstGraph
  by_cases h : |y| ≤ 3
  · have ⟨lo, hi⟩ := abs_le.mp h
    rw [if_pos h, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [if_neg h]
    by_cases lo : y < -3
    · rw [min_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
    · have hi : 3 < y := by
        by_contra! upper
        exact h (abs_le.mpr ⟨le_of_not_gt lo, upper⟩)
      rw [min_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), min_eq_left (by linarith)]
      ring

private theorem abs_reflectOuter (y : ℝ) : |reflectOuter y| = |y| := by
  unfold reflectOuter
  split <;> simp

/-- One hit at translation distance `t` for each integer lattice site in this set. -/
def hits (C : Set Point) (ε t : ℝ) : Set (ℤ × ℤ) :=
  {mn | (ε * (mn.1 : ℝ) - t, ε * (mn.2 : ℝ)) ∈ C}

private def rowSwap (ε : ℝ) (n : ℤ) : ℤ :=
  if |ε * (n : ℝ)| ≤ 3 then n else -n

private theorem rowSwap_involutive (ε : ℝ) : Function.Involutive (rowSwap ε) := by
  intro n
  change rowSwap ε (rowSwap ε n) = n
  by_cases h : |ε * (n : ℝ)| ≤ 3
  · have eq : rowSwap ε n = n := if_pos h
    exact (congrArg (rowSwap ε) eq).trans eq
  · have h' : ¬ |ε * ((-n : ℤ) : ℝ)| ≤ 3 := by simpa using h
    have eq : rowSwap ε n = -n := if_neg h
    have eq' : rowSwap ε (-n) = -(-n) := if_neg h'
    rw [eq, eq', neg_neg]

private theorem scaled_rowSwap (ε : ℝ) (n : ℤ) :
    ε * (rowSwap ε n : ℝ) = reflectOuter (ε * (n : ℝ)) := by
  by_cases h : |ε * (n : ℝ)| ≤ 3 <;> simp [rowSwap, reflectOuter, h]

private def siteSwap (ε : ℝ) : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  Equiv.prodCongr (Equiv.refl ℤ) (rowSwap_involutive ε).toPerm

private theorem mem_arc (f : ℝ → ℝ) (p : Point) :
    p ∈ arc f ↔ |p.2| ≤ 5 ∧ p.1 = f p.2 := by
  rcases p with ⟨x, y⟩
  constructor
  · rintro ⟨z, hz, heq⟩
    obtain rfl : z = y := congrArg Prod.snd heq
    exact ⟨abs_le.mpr hz, (congrArg Prod.fst heq).symm⟩
  · rintro ⟨hy, hx⟩
    exact ⟨y, abs_le.mp hy, Prod.ext hx.symm rfl⟩

/-- The bijection fixes the column and either fixes or negates the lattice row. -/
def hitEquiv (ε t : ℝ) : hits (arc secondGraph) ε t ≃ hits (arc firstGraph) ε t :=
  (siteSwap ε).subtypeEquiv fun mn => by
    change (ε * (mn.1 : ℝ) - t, ε * (mn.2 : ℝ)) ∈ arc secondGraph ↔
      (ε * (mn.1 : ℝ) - t, ε * (rowSwap ε mn.2 : ℝ)) ∈ arc firstGraph
    rw [mem_arc, mem_arc]
    simp only [scaled_rowSwap, abs_reflectOuter, secondGraph_eq]

theorem same_click_counts (ε t : ℝ) :
    (hits (arc secondGraph) ε t).ncard = (hits (arc firstGraph) ε t).ncard :=
  Set.ncard_congr' (hitEquiv ε t)

/-- All affine maps of the plane, including rotations, reflections and translations. -/
def affine (u v b p : Point) : Point :=
  (p.1 * u.1 + p.2 * v.1 + b.1, p.1 * u.2 + p.2 * v.2 + b.2)

private def area (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private theorem area_affine (u v b p q r : Point) :
    area (affine u v b p) (affine u v b q) (affine u v b r) =
      (u.1 * v.2 - u.2 * v.1) * area p q r := by
  unfold area affine
  dsimp
  ring

private def testPoint : Fin 5 → Point := ![(-7, -5), (-5, -4), (-2, -2), (0, 0), (-1, 2)]

private theorem testPoint_mem (i : Fin 5) : testPoint i ∈ arc secondGraph := by
  fin_cases i <;> norm_num [mem_arc, testPoint, secondGraph, firstGraph, min_def, max_def]

private theorem testPoint_noncollinear (i j k : Fin 5) (ij : i < j) (jk : j < k) :
    area (testPoint i) (testPoint j) (testPoint k) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [area, testPoint, Fin.lt_def] at *

private theorem three_same_color :
    ∀ c : Fin 5 → Bool, ∃ i j k : Fin 5, i < j ∧ j < k ∧ c i = c j ∧ c j = c k := by
  decide

private theorem firstGraph_eq_line (y : ℝ) :
    firstGraph y = if y ≤ 1 then y else 3 - 2 * y := by
  unfold firstGraph
  split_ifs with h
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

/-- The second arc cannot even lie in an affine image of the first. -/
theorem no_affine_containment (u v b : Point) :
    ¬ arc secondGraph ⊆ affine u v b '' arc firstGraph := by
  intro h
  have preimages (i : Fin 5) :
      ∃ y ∈ Set.Icc (-5 : ℝ) 5, affine u v b (firstGraph y, y) = testPoint i := by
    obtain ⟨p, ⟨y, hy, rfl⟩, eq⟩ := h (testPoint_mem i)
    exact ⟨y, hy, eq⟩
  choose height _ hmap using preimages
  obtain ⟨i, j, k, ij, jk, sameIJ, sameJK⟩ :=
    three_same_color (fun n => decide (height n ≤ 1))
  apply testPoint_noncollinear i j k ij jk
  rw [← hmap i, ← hmap j, ← hmap k, area_affine]
  suffices area (firstGraph (height i), height i) (firstGraph (height j), height j)
      (firstGraph (height k), height k) = 0 by rw [this, mul_zero]
  simp only [firstGraph_eq_line]
  have propIJ : height i ≤ 1 ↔ height j ≤ 1 := by simpa using sameIJ
  have propJK : height j ≤ 1 ↔ height k ≤ 1 := by simpa using sameJK
  by_cases hi : height i ≤ 1
  · rw [if_pos hi, if_pos (propIJ.mp hi), if_pos (propJK.mp (propIJ.mp hi))]
    unfold area
    dsimp
    ring
  · have hj : ¬ height j ≤ 1 := fun hj => hi (propIJ.mpr hj)
    have hk : ¬ height k ≤ 1 := fun hk => hj (propJK.mpr hk)
    rw [if_neg hi, if_neg hj, if_neg hk]
    unfold area
    dsimp
    ring

theorem fixed_direction_counterexample :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
      (∀ ε t : ℝ, 0 < ε → Nonempty (hits (arc g) ε t ≃ hits (arc f) ε t)) ∧
      (∀ u v b : Point, affine u v b '' arc f ≠ arc g) :=
  ⟨firstGraph, secondGraph, firstGraph_continuous, secondGraph_continuous,
    fun ε t _ => ⟨hitEquiv ε t⟩, fun u v b eq => no_affine_containment u v b eq.ge⟩

end LatticeClicks
