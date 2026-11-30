import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace CCCG2002

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def integerPoint (q : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun i => (q i : ℝ))

def rationalPoint (q : Fin 2 → ℚ) : Plane :=
  WithLp.toLp 2 (fun i => (q i : ℝ))

/-- An indexed disk representation, with the graph's loops excluded by its type. -/
def Represents {V : Type*} (G : SimpleGraph V) (c : V → Plane) (r : V → ℝ) : Prop :=
  (∀ v, 0 < r v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔
      (Metric.closedBall (c u) (r u) ∩ Metric.closedBall (c v) (r v)).Nonempty)

private theorem intersects_iff {c d : Plane} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (Metric.closedBall c r ∩ Metric.closedBall d s).Nonempty ↔ dist c d ≤ r + s := by
  rw [← Set.not_disjoint_iff_nonempty_inter, disjoint_closedBall_closedBall_iff hr hs, not_lt]

private theorem exists_uniform_margin {ι : Type*} [Fintype ι] (g : ι → ℝ)
    (hg : ∀ i, 0 < g i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε < g i := by
  classical
  suffices ∀ s : Finset ι, ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε < g i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨ε, hε, h⟩ := ih
    refine ⟨min ε (g i / 2), lt_min hε (half_pos (hg i)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (min_le_right _ _).trans_lt (half_lt_self (hg j))
    · exact (min_le_left _ _).trans_lt (h j hj)

private theorem rationalPoint_dense : DenseRange rationalPoint := by
  have hcast : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  let e := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
  have h : DenseRange (Pi.map (fun (_ : Fin 2) (q : ℚ) => (q : ℝ))) :=
    DenseRange.piMap (fun _ => hcast)
  exact e.surjective.denseRange.comp h e.continuous

/-- Every finite real disk representation has a rational one. The new distances
are strictly below the radius sums on edges and strictly above them on nonedges. -/
theorem rational_disk_representation {V : Type*} [Finite V] (G : SimpleGraph V)
    {c : V → Plane} {r : V → ℝ} (h : Represents G c r) :
    ∃ q : V → Fin 2 → ℚ, ∃ s : V → ℚ,
      Represents G (fun v => rationalPoint (q v)) (fun v => (s v : ℝ)) ∧
        ∀ u v, u ≠ v →
          (G.Adj u v ↔ dist (rationalPoint (q u)) (rationalPoint (q v)) <
            (s u : ℝ) + (s v : ℝ)) := by
  classical
  let _ := Fintype.ofFinite V
  have hdist (u v : V) (hne : u ≠ v) : G.Adj u v ↔ dist (c u) (c v) ≤ r u + r v :=
    (h.2 u v hne).trans (intersects_iff (h.1 u).le (h.1 v).le)
  let gap (uv : V × V) : ℝ :=
    if uv.1 = uv.2 ∨ G.Adj uv.1 uv.2 then 1
    else (dist (c uv.1) (c uv.2) - (r uv.1 + r uv.2)) / 8
  have gap_pos (uv : V × V) : 0 < gap uv := by
    by_cases hp : uv.1 = uv.2 ∨ G.Adj uv.1 uv.2
    · simp [gap, hp]
    · push Not at hp
      simp [gap, hp.1, hp.2, lt_of_not_ge (mt (hdist _ _ hp.1).2 hp.2)]
  obtain ⟨ε, hε, hgap⟩ := exists_uniform_margin gap gap_pos
  choose q hq using fun v => Metric.denseRange_iff.mp rationalPoint_dense (c v) ε hε
  have interval (v : V) : r v + 2 * ε < r v + 3 * ε := by linarith
  choose s hslo hshi using fun v => exists_rat_btwn (interval v)
  have hspos (v : V) : 0 < (s v : ℝ) := by linarith [h.1 v, hslo v]
  have hupp (u v : V) :
      dist (rationalPoint (q u)) (rationalPoint (q v)) < dist (c u) (c v) + 2 * ε := by
    have h₁ := dist_triangle (rationalPoint (q u)) (c u) (rationalPoint (q v))
    have h₂ := dist_triangle (c u) (c v) (rationalPoint (q v))
    rw [dist_comm (rationalPoint (q u)) (c u)] at h₁
    linarith [hq u, hq v]
  have hlow (u v : V) :
      dist (c u) (c v) < dist (rationalPoint (q u)) (rationalPoint (q v)) + 2 * ε := by
    have h₁ := dist_triangle (c u) (rationalPoint (q u)) (c v)
    have h₂ := dist_triangle (rationalPoint (q u)) (rationalPoint (q v)) (c v)
    rw [dist_comm (rationalPoint (q v)) (c v)] at h₂
    linarith [hq u, hq v]
  have hedge (u v : V) (hne : u ≠ v) (he : G.Adj u v) :
      dist (rationalPoint (q u)) (rationalPoint (q v)) < (s u : ℝ) + (s v : ℝ) := by
    linarith [(hdist u v hne).mp he, hupp u v, hslo u, hslo v]
  have hnonedge (u v : V) (hne : u ≠ v) (he : ¬G.Adj u v) :
      (s u : ℝ) + (s v : ℝ) < dist (rationalPoint (q u)) (rationalPoint (q v)) := by
    have hg := hgap (u, v)
    simp [gap, hne, he] at hg
    linarith [hlow u v, hshi u, hshi v]
  refine ⟨q, s, ⟨hspos, ?_⟩, ?_⟩
  · intro u v hne
    rw [intersects_iff (hspos u).le (hspos v).le]
    exact ⟨fun he => (hedge u v hne he).le,
      fun hd => by_contra fun he => (hnonedge u v hne he).not_ge hd⟩
  · intro u v hne
    exact ⟨hedge u v hne, fun hd => by_contra fun he => (hnonedge u v hne he).not_ge hd.le⟩

private theorem clear_denominators {ι : Type*} [Fintype ι] (a : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ b : ι → ℤ, ∀ i, (b i : ℝ) = (N : ℝ) * (a i : ℝ) := by
  classical
  let den (i : ι) : ℕ := (a i).den
  let N := ∏ i, den i
  have hN : 0 < N := Finset.prod_pos (fun i _ => (a i).den_pos)
  let other (i : ι) : ℕ := ∏ j ∈ Finset.univ.erase i, den j
  refine ⟨N, hN, fun i => (other i : ℤ) * (a i).num, ?_⟩
  intro i
  have hfactor : other i * den i = N := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hden : (den i : ℝ) ≠ 0 := by exact_mod_cast (a i).den_pos.ne'
  rw [← hfactor, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Rat.cast_def]
  change (other i : ℝ) * ((a i).num : ℝ) =
    (other i : ℝ) * ((a i).den : ℝ) * (((a i).num : ℝ) / ((a i).den : ℝ))
  field_simp [show ((a i).den : ℝ) ≠ 0 from hden]

/-- Integer centers and positive integer radii suffice after a common dilation. -/
theorem integer_disk_representation {V : Type*} [Finite V] (G : SimpleGraph V)
    {c : V → Plane} {r : V → ℝ} (h : Represents G c r) :
    ∃ q : V → Fin 2 → ℤ, ∃ s : V → ℤ,
      Represents G (fun v => integerPoint (q v)) (fun v => (s v : ℝ)) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨q, s, hr, _⟩ := rational_disk_representation G h
  let a : (V × Fin 2) ⊕ V → ℚ := Sum.elim (fun vi => q vi.1 vi.2) s
  obtain ⟨N, hN, b, hb⟩ := clear_denominators a
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  let q' (v : V) (i : Fin 2) : ℤ := b (.inl (v, i))
  let s' (v : V) : ℤ := b (.inr v)
  have hc (v : V) : integerPoint (q' v) = (N : ℝ) • rationalPoint (q v) := by
    apply PiLp.ext
    intro i
    exact hb (.inl (v, i))
  have hs (v : V) : (s' v : ℝ) = (N : ℝ) * (s v : ℝ) := hb (.inr v)
  have hspos (v : V) : 0 < (s' v : ℝ) := by rw [hs]; exact mul_pos hNreal (hr.1 v)
  refine ⟨q', s', hspos, ?_⟩
  intro u v hne
  rw [intersects_iff (hspos u).le (hspos v).le]
  change G.Adj u v ↔ dist (integerPoint (q' u)) (integerPoint (q' v)) ≤
    (s' u : ℝ) + (s' v : ℝ)
  rw [hc u, hc v, hs u, hs v, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hNreal,
    ← dist_eq_norm, ← mul_add, mul_le_mul_iff_right₀ hNreal]
  exact (hr.2 u v hne).trans (intersects_iff (hr.1 u).le (hr.1 v).le)

end CCCG2002
