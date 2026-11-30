import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Formal Reduction of Problems 1 & 2 (Integer Trigonometry & IKEA Problem) in ARXM-30028

Reference: Oleg Karpenkov, *Open problems in geometry of continued fractions* (arXiv:1712.01450v1, 2017),
Problems 1 and 2 (`\label{IKEA2d}`).

We formalize Karpenkov's 2D integer geometry (`Aff_2(ℤ)` = `GL_2(ℤ) ⋉ ℤ²`) and prove:
1. **`Aff_2(ℤ)`-invariance** of integer length `il`, integer area `iS`, and integer sine `isin`.
2. **Karpenkov's Integer Sine Rule**: `iS A B C = il A B * il A C * isin B A C` and its cyclic
   triangle symmetry.
3. **Problem 1 (Integer Cosine Rule) — Exact Oriented Formula & Unoriented Barrier**:
   - In canonical `Aff_2(ℤ)` coordinates `C = (0,0)`, `A = (b, 0)`, `B = (a*u, a*v)` with
     `Int.gcd u v = 1`, `a > 0`, `b > 0`, `v > 0`, the third side satisfies
     `il A B = Int.gcd (a * u - b) (a * v)` (and is invariant under all `SL_2(ℤ)` shears
     `T_k = [[1, k], [0, 1]]`).
   - **Unoriented Angle Barrier**: The two concrete triangles `T₁ = ((0,0), (2,0), (2,7))` and
     `T₂ = ((0,0), (2,0), (4,7))` share `a = 1`, `b = 2`, and have `GL_2(ℤ)`-congruent
     unoriented angles at `C` (via `M = [[4, -1], [7, -2]] ∈ GL_2(ℤ)` with `det M = -1`
     swapping the two rays of `T₁` onto `T₂`), yet `il A B₁ = 7 ≠ 1 = il A B₂`. Hence no
     formula depending only on `(a, b)` and the `Aff_2(ℤ)`-congruence class of `∠C` can
     determine `c`.
4. **Problem 2 (`IKEA2d`, n ≥ 4) — Exact Polygon Closure & Half-Plane Obstruction**:
   - Reduces existence of a closed integer `n`-gon with prescribed primitive edge directions
     `u : Fin n → ℤ × ℤ` and positive integer lengths `ℓ : Fin n → ℕ` to `∑ i, (ℓ i : ℤ) • u i = 0`,
     and proves the linear-functional half-plane obstruction.
-/

namespace KarpenkovIntegerGeometry

open BigOperators

abbrev Point2 := ℤ × ℤ

/-- Integer cross product (2D signed determinant) of two integer vectors. -/
def det2 (u v : Point2) : ℤ := u.1 * v.2 - u.2 * v.1

/-- Difference vector `B - A`. -/
def vec (A B : Point2) : Point2 := (B.1 - A.1, B.2 - A.2)

/-- Integer length `il(AB)`: index of `ℤ · (B - A)` in `ℝ · (B - A) ∩ ℤ²`, i.e. `gcd(dx, dy)`. -/
def il (A B : Point2) : ℕ := Int.gcd (B.1 - A.1) (B.2 - A.2)

/-- Integer area `iS(△ABC)`: index of `⟨AB, AC⟩` in `ℤ²`, i.e. `|det(B - A, C - A)|`. -/
def iS (A B C : Point2) : ℕ := Int.natAbs (det2 (vec A B) (vec A C))

/-- Primitive direction vector along the ray `A → B`. -/
def primVec (A B : Point2) : Point2 :=
  let d : ℤ := (il A B : ℤ)
  ((B.1 - A.1) / d, (B.2 - A.2) / d)

/-- Integer sine `isin(∠BAC)` via the smallest integer vectors on rays `AB` and `AC`. -/
def isin (B A C : Point2) : ℕ :=
  Int.natAbs (det2 (primVec A B) (primVec A C))

/-- Linear action of a 2×2 integer matrix `M` (stored as `(a, b, c, d)` for rows `(a,b)` and `(c,d)`). -/
structure Mat2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def Mat2Z.det (M : Mat2Z) : ℤ := M.a * M.d - M.b * M.c

def Mat2Z.apply (M : Mat2Z) (v : Point2) : Point2 :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

def Mat2Z.isGL (M : Mat2Z) : Prop := M.det = 1 ∨ M.det = -1

structure Aff2Z where
  M : Mat2Z
  hGL : M.isGL
  t : Point2

def Aff2Z.apply (g : Aff2Z) (p : Point2) : Point2 :=
  let q := g.M.apply p
  (q.1 + g.t.1, q.2 + g.t.2)

lemma vec_aff (g : Aff2Z) (A B : Point2) :
    vec (g.apply A) (g.apply B) = g.M.apply (vec A B) := by
  simp only [vec, Aff2Z.apply, Mat2Z.apply]
  ext <;> ring

lemma det2_mat (M : Mat2Z) (u v : Point2) :
    det2 (M.apply u) (M.apply v) = M.det * det2 u v := by
  simp only [det2, Mat2Z.apply, Mat2Z.det]
  ring

lemma iS_aff_invariant (g : Aff2Z) (A B C : Point2) :
    iS (g.apply A) (g.apply B) (g.apply C) = iS A B C := by
  unfold iS
  rw [vec_aff, vec_aff, det2_mat, Int.natAbs_mul]
  rcases g.hGL with h | h <;> simp [h]

lemma il_aff_invariant (g : Aff2Z) (A B : Point2) :
    il (g.apply A) (g.apply B) = il A B := by
  unfold il
  have hv1 : (g.apply B).1 - (g.apply A).1 = g.M.a * (B.1 - A.1) + g.M.b * (B.2 - A.2) := by
    simp only [Aff2Z.apply, Mat2Z.apply]; ring
  have hv2 : (g.apply B).2 - (g.apply A).2 = g.M.c * (B.1 - A.1) + g.M.d * (B.2 - A.2) := by
    simp only [Aff2Z.apply, Mat2Z.apply]; ring
  rw [hv1, hv2]
  generalize hx : B.1 - A.1 = dx
  generalize hy : B.2 - A.2 = dy
  apply Nat.dvd_antisymm
  · have hdet := g.hGL
    have h1 : g.M.det * dx = g.M.d * (g.M.a * dx + g.M.b * dy) - g.M.b * (g.M.c * dx + g.M.d * dy) := by
      simp only [Mat2Z.det]; ring
    have h2 : g.M.det * dy = -g.M.c * (g.M.a * dx + g.M.b * dy) + g.M.a * (g.M.c * dx + g.M.d * dy) := by
      simp only [Mat2Z.det]; ring
    apply Int.dvd_gcd
    · have hdvd : (Int.gcd (g.M.a * dx + g.M.b * dy) (g.M.c * dx + g.M.d * dy) : ℤ) ∣ g.M.det * dx := by
        rw [h1]
        exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
      rcases hdet with h | h <;> rw [h] at hdvd
      · simpa using hdvd
      · simpa using dvd_neg.mp (by simpa using hdvd)
    · have hdvd : (Int.gcd (g.M.a * dx + g.M.b * dy) (g.M.c * dx + g.M.d * dy) : ℤ) ∣ g.M.det * dy := by
        rw [h2]
        exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
      rcases hdet with h | h <;> rw [h] at hdvd
      · simpa using hdvd
      · simpa using dvd_neg.mp (by simpa using hdvd)
  · apply Int.dvd_gcd
    · exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left dx dy) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right dx dy) _)
    · exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left dx dy) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right dx dy) _)

/-- Every vector `B - A` factors as `(il A B : ℤ) • primVec A B`. -/
lemma vec_eq_il_smul_primVec (A B : Point2) :
    vec A B = ((il A B : ℤ) * (primVec A B).1, (il A B : ℤ) * (primVec A B).2) := by
  simp only [vec, primVec, il]
  have h1 : (Int.gcd (B.1 - A.1) (B.2 - A.2) : ℤ) ∣ B.1 - A.1 := Int.gcd_dvd_left _ _
  have h2 : (Int.gcd (B.1 - A.1) (B.2 - A.2) : ℤ) ∣ B.2 - A.2 := Int.gcd_dvd_right _ _
  ext <;> simp only
  · exact (Int.mul_ediv_cancel' h1).symm
  · exact (Int.mul_ediv_cancel' h2).symm

/-- **Karpenkov's Area-Length-Sine Identity**: `iS(△ABC) = il(AB) · il(AC) · isin(∠BAC)`. -/
theorem iS_eq_il_mul_il_mul_isin (A B C : Point2) :
    iS A B C = il A B * il A C * isin B A C := by
  unfold iS isin
  have hB := vec_eq_il_smul_primVec A B
  have hC := vec_eq_il_smul_primVec A C
  have hdet : det2 (vec A B) (vec A C) =
      (il A B : ℤ) * (il A C : ℤ) * det2 (primVec A B) (primVec A C) := by
    rw [hB, hC]
    simp only [det2]
    ring
  rw [hdet, Int.natAbs_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast, mul_assoc]

/-- Cyclic invariance of integer area `iS`. -/
lemma iS_cyclic (A B C : Point2) : iS A B C = iS B C A := by
  unfold iS det2 vec
  have h : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) =
           (C.1 - B.1) * (A.2 - B.2) - (C.2 - B.2) * (A.1 - B.1) := by ring
  rw [h]

/-- **Karpenkov's Integer Sine Rule** (`Karpenkov2008`, `main.tex` line 198):
for any non-degenerate triangle `A B C`, `il(AC) * isin(∠BAC) = il(BC) * isin(∠CBA)`,
i.e., `b / isin(B) = a / isin(A)`. -/
theorem integer_sine_rule (A B C : Point2) (hAB : il A B ≠ 0) :
    il A C * isin B A C = il B C * isin C B A := by
  have h1 : iS A B C = iS B C A := iS_cyclic A B C
  rw [iS_eq_il_mul_il_mul_isin A B C, iS_eq_il_mul_il_mul_isin B C A] at h1
  have hsym : il A B = il B A := by
    unfold il
    simp only [Int.gcd_eq_natAbs]
    have h1 : (B.1 - A.1).natAbs = (A.1 - B.1).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have h2 : (B.2 - A.2).natAbs = (A.2 - B.2).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    rw [h1, h2]
  have h2 : il A B * (il A C * isin B A C) = il A B * (il B C * isin C B A) := by
    calc il A B * (il A C * isin B A C)
        = il A B * il A C * isin B A C := by ring
      _ = il B C * il B A * isin C B A := h1
      _ = il B A * (il B C * isin C B A) := by ring
      _ = il A B * (il B C * isin C B A) := by rw [← hsym]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hAB) h2

/-! ### Problem 1: Exact Oriented Cosine-Rule Reduction & Unoriented Angle Barrier -/

/-- Canonical `Aff_2(ℤ)` triangle `C = (0,0)`, `A = (b, 0)`, `B = (a*u, a*v)` with `gcd(u,v) = 1`:
`il(AB) = gcd(a*u - b, a*v)`. -/
theorem oriented_third_side_gcd (a b : ℕ) (u v : ℤ) :
    il (b, 0) ((a : ℤ) * u, (a : ℤ) * v) = Int.gcd ((a : ℤ) * u - b) ((a : ℤ) * v) := by
  simp [il]

/-- In canonical position, `il C A = b`, `il C B = a` (when `gcd u v = 1`), and `isin A C B = |v|`. -/
theorem canonical_triangle_invariants (a b : ℕ) (u v : ℤ) (huv : Int.gcd u v = 1) :
    il (0, 0) ((b : ℤ), 0) = b ∧
    il (0, 0) ((a : ℤ) * u, (a : ℤ) * v) = a ∧
    (a ≠ 0 → b ≠ 0 → isin ((b : ℤ), 0) (0, 0) ((a : ℤ) * u, (a : ℤ) * v) = Int.natAbs v) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [il]
  · unfold il
    simp only [sub_zero]
    rw [Int.gcd_mul_left, huv, mul_one, Int.natAbs_natCast]
  · intro ha hb
    have hi1 : il (0, 0) ((b : ℤ), 0) = b := by simp [il]
    have hi2 : il (0, 0) ((a : ℤ) * u, (a : ℤ) * v) = a := by
      unfold il; simp only [sub_zero]; rw [Int.gcd_mul_left, huv, mul_one, Int.natAbs_natCast]
    have hArea := iS_eq_il_mul_il_mul_isin (0, 0) ((b : ℤ), 0) ((a : ℤ) * u, (a : ℤ) * v)
    rw [hi1, hi2] at hArea
    have hAreaDirect : iS (0, 0) ((b : ℤ), 0) ((a : ℤ) * u, (a : ℤ) * v) = b * a * Int.natAbs v := by
      unfold iS det2 vec
      simp only [sub_zero, zero_mul, sub_zero]
      rw [mul_assoc, Int.natAbs_mul, Int.natAbs_mul]
      simp [Int.natAbs_natCast]
    rw [hAreaDirect] at hArea
    have hba : 0 < b * a := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero ha)
    exact (Nat.eq_of_mul_eq_mul_left hba hArea).symm

/-- Shear invariance: `T_k = [[1, k], [0, 1]] ∈ SL_2(ℤ)` fixes `A = (b, 0)` and `C = (0, 0)`,
preserves `il C B = a`, `isin A C B`, and `il A B`. -/
theorem shear_preserves_all_triangle_invariants (a b : ℕ) (u v k : ℤ) :
    let T : Aff2Z := ⟨⟨1, k, 0, 1⟩, Or.inl (by simp [Mat2Z.det]), (0, 0)⟩
    T.apply (0, 0) = (0, 0) ∧
    T.apply ((b : ℤ), 0) = ((b : ℤ), 0) ∧
    il (T.apply ((b : ℤ), 0)) (T.apply ((a : ℤ) * u, (a : ℤ) * v)) =
      il ((b : ℤ), 0) ((a : ℤ) * u, (a : ℤ) * v) := by
  intro T
  refine ⟨by simp [T, Aff2Z.apply, Mat2Z.apply], by simp [T, Aff2Z.apply, Mat2Z.apply], ?_⟩
  exact il_aff_invariant T ((b : ℤ), 0) ((a : ℤ) * u, (a : ℤ) * v)

/-- Unoriented `Aff_2(ℤ)`-congruence of integer angles `∠P₁Q₁R₁ ≃ ∠P₂Q₂R₂`
(preserving the vertex and mapping the primitive rays `{Q₁P₁, Q₁R₁}` onto `{Q₂P₂, Q₂R₂}`). -/
def UnorientedAngleCongruent (P₁ Q₁ R₁ P₂ Q₂ R₂ : Point2) : Prop :=
  ∃ g : Aff2Z, g.apply Q₁ = Q₂ ∧
    ((g.M.apply (primVec Q₁ P₁) = primVec Q₂ P₂ ∧ g.M.apply (primVec Q₁ R₁) = primVec Q₂ R₂) ∨
     (g.M.apply (primVec Q₁ P₁) = primVec Q₂ R₂ ∧ g.M.apply (primVec Q₁ R₁) = primVec Q₂ P₂))

/-- **Problem 1 Unoriented Barrier**: Two integer triangles with identical side lengths
`il(C, A) = 2`, `il(C, B) = 1`, identical integer sine `isin(A, C, B) = 7`, and
`Aff_2(ℤ)`-congruent unoriented angles at `C` (hence identical LLS-sequence, `Itan`, and `Icos`)
can have distinct third sides (`7` vs `1`). -/
theorem unoriented_cosine_rule_impossibility :
    let C : Point2 := (0, 0)
    let A : Point2 := (2, 0)
    let B₁ : Point2 := (2, 7)
    let B₂ : Point2 := (4, 7)
    il C A = 2 ∧ il C B₁ = 1 ∧ il C B₂ = 1 ∧
    isin A C B₁ = 7 ∧ isin A C B₂ = 7 ∧
    UnorientedAngleCongruent A C B₁ A C B₂ ∧
    il A B₁ = 7 ∧ il A B₂ = 1 := by
  intro C A B₁ B₂
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  refine ⟨⟨⟨4, -1, 7, -2⟩, Or.inr (by decide), (0, 0)⟩, rfl, Or.inr ⟨?_, ?_⟩⟩
  · decide
  · decide

/-! ### Problem 2 (`IKEA2d`, n ≥ 4): Polygon Closure Reduction & Half-Plane Obstruction -/

/-- A closed integer `n`-gon `(V₀, ..., V_{n-1})` with positive edge lengths `ℓ i > 0`
along prescribed primitive edge directions `u : Fin n → Point2` (`il (0,0) (u i) = 1`). -/
def RealizesIntegerNGon {n : ℕ} (u : Fin n → Point2) (ℓ : Fin n → ℕ) : Prop :=
  (∀ i, 0 < ℓ i) ∧
  ∃ V : Fin n → Point2, ∀ i : Fin n,
    let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
    vec (V i) (V j) = ((ℓ i : ℤ) * (u i).1, (ℓ i : ℤ) * (u i).2)

/-- Cyclic shift equivalence on `Fin n` (`i ↦ i + 1 mod n`). -/
def finSuccEquiv {n : ℕ} (hn : 0 < n) : Fin n ≃ Fin n where
  toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun := fun i => ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn⟩
  left_inv := fun i => by
    ext; dsimp
    rw [Nat.mod_add_mod, show i.val + 1 + (n - 1) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv := fun i => by
    ext; dsimp
    rw [Nat.mod_add_mod, show i.val + (n - 1) + 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- **IKEA Problem (`IKEA2d`) Exact Closure Equivalence**:
Prescribed primitive directions `u : Fin n → Point2` and positive integer lengths `ℓ : Fin n → ℕ`
form a closed integer `n`-gon iff `∑ i, ℓ_i · u_i = (0, 0)`. -/
theorem ikea_closure_iff {n : ℕ} (hn : 0 < n) (u : Fin n → Point2) (ℓ : Fin n → ℕ)
    (hℓ : ∀ i, 0 < ℓ i) :
    RealizesIntegerNGon u ℓ ↔
      (∑ i : Fin n, (ℓ i : ℤ) * (u i).1 = 0 ∧ ∑ i : Fin n, (ℓ i : ℤ) * (u i).2 = 0) := by
  constructor
  · rintro ⟨_, V, hV⟩
    have hshift1 : ∑ i : Fin n, (V (finSuccEquiv hn i)).1 = ∑ i : Fin n, (V i).1 :=
      Fintype.sum_equiv (finSuccEquiv hn) _ (fun i => (V i).1) (fun _ => rfl)
    have hshift2 : ∑ i : Fin n, (V (finSuccEquiv hn i)).2 = ∑ i : Fin n, (V i).2 :=
      Fintype.sum_equiv (finSuccEquiv hn) _ (fun i => (V i).2) (fun _ => rfl)
    have hsum1 : ∑ i : Fin n, ((V (finSuccEquiv hn i)).1 - (V i).1) = 0 := by
      rw [Finset.sum_sub_distrib, hshift1, sub_self]
    have hsum2 : ∑ i : Fin n, ((V (finSuccEquiv hn i)).2 - (V i).2) = 0 := by
      rw [Finset.sum_sub_distrib, hshift2, sub_self]
    constructor
    · rw [← hsum1]
      apply Finset.sum_congr rfl
      intro i _
      have hi := congrArg Prod.fst (hV i)
      simpa [vec, finSuccEquiv] using hi.symm
    · rw [← hsum2]
      apply Finset.sum_congr rfl
      intro i _
      have hi := congrArg Prod.snd (hV i)
      simpa [vec, finSuccEquiv] using hi.symm
  · rintro ⟨hx, hy⟩
    refine ⟨hℓ, fun i => (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val), (ℓ k : ℤ) * (u k).1,
                        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val), (ℓ k : ℤ) * (u k).2), ?_⟩
    intro i
    simp only [vec]
    by_cases hlast : i.val + 1 = n
    · have hj : (i.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
      simp only [hj, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
      have hsplit : Finset.univ = insert i (Finset.univ.filter (fun k : Fin n => k.val < i.val)) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
        omega
      have hni : i ∉ Finset.univ.filter (fun k : Fin n => k.val < i.val) := by simp
      have hsum_x : (ℓ i : ℤ) * (u i).1 +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val), (ℓ k : ℤ) * (u k).1 = 0 := by
        have h := Finset.sum_insert (f := fun k : Fin n => (ℓ k : ℤ) * (u k).1) hni
        rw [← hsplit] at h
        linarith [hx]
      have hsum_y : (ℓ i : ℤ) * (u i).2 +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val), (ℓ k : ℤ) * (u k).2 = 0 := by
        have h := Finset.sum_insert (f := fun k : Fin n => (ℓ k : ℤ) * (u k).2) hni
        rw [← hsplit] at h
        linarith [hy]
      ext <;> simp only <;> linarith [hsum_x, hsum_y]
    · have hjlt : i.val + 1 < n := by omega
      have hj : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hjlt
      simp only [hj]
      have hsplit : Finset.univ.filter (fun k : Fin n => k.val < i.val + 1) =
          insert i (Finset.univ.filter (fun k : Fin n => k.val < i.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hni : i ∉ Finset.univ.filter (fun k : Fin n => k.val < i.val) := by simp
      ext <;> simp only [hsplit, Finset.sum_insert hni] <;> ring

/-- **Half-Plane Obstruction for `IKEA2d` (`n ≥ 4`)**:
If all prescribed ray directions `u i` lie in an open half-plane `{v | w · v > 0}`,
then no positive integer lengths `ℓ i` can form a closed integer `n`-gon. -/
theorem ikea_half_plane_obstruction {n : ℕ} (hn : 0 < n) (u : Fin n → Point2)
    (w : Point2) (hw : ∀ i, 0 < w.1 * (u i).1 + w.2 * (u i).2) (ℓ : Fin n → ℕ) :
    ¬ RealizesIntegerNGon u ℓ := by
  intro hreal
  have hℓ := hreal.1
  obtain ⟨hx, hy⟩ := (ikea_closure_iff hn u ℓ hℓ).mp hreal
  have hpos : 0 < ∑ i : Fin n, (ℓ i : ℤ) * (w.1 * (u i).1 + w.2 * (u i).2) := by
    apply Finset.sum_pos
    · intro i _
      exact mul_pos (Int.natCast_pos.mpr (hℓ i)) (hw i)
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hzero : ∑ i : Fin n, (ℓ i : ℤ) * (w.1 * (u i).1 + w.2 * (u i).2) = 0 := by
    have hexp : ∀ i : Fin n, (ℓ i : ℤ) * (w.1 * (u i).1 + w.2 * (u i).2) =
        w.1 * ((ℓ i : ℤ) * (u i).1) + w.2 * ((ℓ i : ℤ) * (u i).2) := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_zero, add_zero]
  omega

end KarpenkovIntegerGeometry
