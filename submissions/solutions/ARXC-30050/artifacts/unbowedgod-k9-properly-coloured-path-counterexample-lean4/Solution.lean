import Mathlib

namespace ARXC30050

abbrev Vertex := Fin 3 × Fin 3

/-- On the complete simple graph, the color is blue exactly within a part.
    Values on the diagonal are ignored. -/
def blue (u v : Vertex) : Bool := decide (u.1 = v.1)

theorem blue_symm (u v : Vertex) : blue u v = blue v u := by
  simp [blue, eq_comm]

def colorDegree (u : Vertex) (c : Bool) : ℕ :=
  (Finset.univ.filter fun v : Vertex => v ≠ u ∧ blue u v = c).card

theorem all_color_degrees (u : Vertex) :
    colorDegree u true = 2 ∧ colorDegree u false = 6 := by
  revert u
  decide

def edgeColor {k : ℕ} (p : Fin (k + 1) → Vertex) (i : Fin k) : Bool :=
  blue (p i.castSucc) (p i.succ)

def properlyColored {k : ℕ} (p : Fin (k + 1) → Vertex) : Prop :=
  ∀ i : Fin (k - 1), ∀ h : i.val + 1 < k,
    edgeColor p ⟨i.val, by omega⟩ ≠ edgeColor p ⟨i.val + 1, h⟩

private theorem no_four_blue_pairs (a b : Fin 4 → Vertex)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (hc : ∀ i, blue (a i) (b i) = true) : False := by
  have hp (i : Fin 4) : (a i).1 = (b i).1 := by simpa [blue] using hc i
  have hnon : ¬ Function.Injective (fun i => (a i).1) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnon
  let g : Fin 4 → Vertex := ![a i, b i, a j, b j]
  have hg : Function.Injective g := by
    intro s t h
    fin_cases s <;> fin_cases t <;> simp [g] at h ⊢
    all_goals
      exfalso
      first
      | exact hab _ _ h
      | exact hab _ _ h.symm
      | exact hne (ha h)
      | exact hne (ha h.symm)
      | exact hne (hb h)
      | exact hne (hb h.symm)
  have hpart (t : Fin 4) : (g t).1 = (a i).1 := by
    fin_cases t <;> simp [g, ← hp, hij]
  have hsecond : Function.Injective (fun t => (g t).2) := by
    intro s t h
    exact hg (Prod.ext ((hpart s).trans (hpart t).symm) h)
  have hcard := Fintype.card_le_of_injective _ hsecond
  simp at hcard

private theorem no_length_eight (p : Fin 9 → Vertex)
    (hinj : Function.Injective p) (hpc : properlyColored p) : False := by
  let e : Fin 8 → Bool := edgeColor p
  have hadj (i : Fin 7) : e i.castSucc ≠ e i.succ :=
    hpc i (by omega)
  have hstep (i : Fin 3) (offset : Fin 2) :
      e ⟨2 * i.val + offset.val, by omega⟩ =
      e ⟨2 * (i.val + 1) + offset.val, by omega⟩ := by
    let n := 2 * i.val + offset.val
    have h₁ : e ⟨n, by dsimp [n]; omega⟩ ≠ e ⟨n + 1, by dsimp [n]; omega⟩ :=
      hadj ⟨n, by dsimp [n]; omega⟩
    have h₂ : e ⟨n + 1, by dsimp [n]; omega⟩ ≠ e ⟨n + 1 + 1, by dsimp [n]; omega⟩ :=
      hadj ⟨n + 1, by dsimp [n]; omega⟩
    have hindex : (⟨n + 1 + 1, by dsimp [n]; omega⟩ : Fin 8) =
        ⟨2 * (i.val + 1) + offset.val, by omega⟩ := by
      apply Fin.ext
      change n + 1 + 1 = 2 * (i.val + 1) + offset.val
      dsimp [n]
      omega
    have same (x y z : Bool) : x ≠ y → y ≠ z → x = z := by decide +revert
    rw [← hindex]
    exact same _ _ _ h₁ h₂
  let offset : Fin 2 := if e 0 then 0 else 1
  have hbase : e ⟨offset.val, by omega⟩ = true := by
    cases h : e 0 with
    | false =>
      have h01 := hadj 0
      simpa [offset, h] using h01
    | true => simp [offset, h]
  have hzero : e ⟨2 * (0 : Fin 3).val + offset.val, by omega⟩ = true := by
    simpa using hbase
  have hblue (i : Fin 4) : e ⟨2 * i.val + offset.val, by omega⟩ = true := by
    fin_cases i
    · simpa using hzero
    · exact (hstep 0 offset).symm.trans hzero
    · exact (hstep 1 offset).symm.trans ((hstep 0 offset).symm.trans hzero)
    · exact (hstep 2 offset).symm.trans
        ((hstep 1 offset).symm.trans ((hstep 0 offset).symm.trans hzero))
  let a (i : Fin 4) : Vertex := p ⟨2 * i.val + offset.val, by omega⟩
  let b (i : Fin 4) : Vertex := p ⟨2 * i.val + offset.val + 1, by omega⟩
  apply no_four_blue_pairs a b
  · intro i j h
    have hval := congrArg Fin.val (hinj h)
    apply Fin.ext
    change 2 * i.val + offset.val = 2 * j.val + offset.val at hval
    omega
  · intro i j h
    have hval := congrArg Fin.val (hinj h)
    apply Fin.ext
    change 2 * i.val + offset.val + 1 = 2 * j.val + offset.val + 1 at hval
    omega
  · intro i j h
    have hval := congrArg Fin.val (hinj h)
    change 2 * i.val + offset.val = 2 * j.val + offset.val + 1 at hval
    omega
  · exact hblue

/-- The complete graph has order 9, two colors and minimum monochromatic degree 2.
    The proposed lower bound is 8, but every properly colored simple path is shorter. -/
theorem counterexample_conjecture_5_4 :
    Fintype.card Vertex = 9 ∧ Fintype.card Bool = 2 ∧
    (∀ u, colorDegree u true = 2 ∧ colorDegree u false = 6) ∧
    ¬ ∃ (k : ℕ) (p : Fin (k + 1) → Vertex),
      min (Fintype.card Vertex - 1) (2 * Fintype.card Bool * 2) ≤ k ∧
      Function.Injective p ∧ properlyColored p := by
  refine ⟨by decide, by decide, all_color_degrees, ?_⟩
  rintro ⟨k, p, hk, hi, hp⟩
  have hcard := Fintype.card_le_of_injective p hi
  have hupper : k + 1 ≤ 9 := by simpa using hcard
  have hlower : 8 ≤ k := by simpa using hk
  have heq : k = 8 := by omega
  subst k
  exact no_length_eight p hi hp

end ARXC30050
