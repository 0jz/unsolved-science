import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

namespace ARXM30020

/-- A finite multiset whose terms are at most `B` has sum at most its size times `B`. -/
private theorem sum_bound (s : Multiset ℝ) (B : ℝ) (h : ∀ x ∈ s, x ≤ B) :
    s.sum ≤ (s.card : ℝ) * B := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- The logarithmic derivative locates a root in an open disk using only two evaluations. -/
theorem exists_root_in_disk (p : ℂ[X]) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (h : (p.natDegree : ℝ) * ‖p.eval c‖ < r * ‖p.derivative.eval c‖) :
    ∃ z, p.eval z = 0 ∧ ‖z - c‖ < r := by
  classical
  by_contra! H
  have hs := IsAlgClosed.splits p
  let f : ℂ → ℂ := fun a => ((p.roots.erase a).map (c - ·)).prod
  have hval := hs.eval_eq_prod_roots c
  have hder : p.derivative.eval c = p.leadingCoeff * (p.roots.map f).sum :=
    hs.eval_derivative c
  have each (a : ℂ) (ha : a ∈ p.roots) :
      ‖p.leadingCoeff‖ * ‖f a‖ ≤ ‖p.eval c‖ / r := by
    have heq : p.eval c = (c - a) * (p.leadingCoeff * f a) := by
      rw [hval, ← Multiset.prod_map_erase (f := (c - ·)) ha]
      ac_rfl
    have hd : r ≤ ‖c - a‖ := by
      rw [norm_sub_rev]
      exact H a (isRoot_of_mem_roots ha)
    rw [le_div_iff₀ hr, heq, norm_mul, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg (norm_nonneg p.leadingCoeff)
      (norm_nonneg (f a)))]
  have hsum : (p.roots.map fun a => ‖p.leadingCoeff‖ * ‖f a‖).sum ≤
      (p.roots.card : ℝ) * (‖p.eval c‖ / r) := by
    have hterms : ∀ b ∈ p.roots.map (fun a => ‖p.leadingCoeff‖ * ‖f a‖),
        b ≤ ‖p.eval c‖ / r := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      exact each a ha
    simpa only [Multiset.card_map] using sum_bound _ _ hterms
  have hle : ‖p.derivative.eval c‖ ≤ (p.roots.card : ℝ) * (‖p.eval c‖ / r) := calc
    _ = ‖p.leadingCoeff‖ * ‖(p.roots.map f).sum‖ := by rw [hder, norm_mul]
    _ ≤ ‖p.leadingCoeff‖ * ((p.roots.map f).map norm).sum :=
      mul_le_mul_of_nonneg_left (norm_multiset_sum_le _) (norm_nonneg _)
    _ = (p.roots.map fun a => ‖p.leadingCoeff‖ * ‖f a‖).sum := by
      simpa only [Multiset.map_map, Function.comp_apply] using
        (Multiset.sum_map_mul_left (s := p.roots) (a := ‖p.leadingCoeff‖)
          (f := fun a => ‖f a‖)).symm
    _ ≤ _ := hsum
  rw [hs.natDegree_eq_card_roots] at h
  have hle' : ‖p.derivative.eval c‖ ≤
      ((p.roots.card : ℝ) * ‖p.eval c‖) / r := by rwa [mul_div_assoc]
  exact (not_lt_of_ge ((le_div_iff₀ hr).mp hle')) (by simpa [mul_comm r] using h)


/-- The characteristic polynomial in the variable x = 1 - λ. -/
noncomputable def interval12 : ℂ[X] :=
  X^12 - C (19/5) * X^3 + C (1083/400) * X^2 + C (361/4000) * X + C (361/160000)

private theorem interval12_degree : interval12.natDegree = 12 := by
  unfold interval12
  compute_degree!

private def coordinates : Fin 12 → ℤ × ℤ :=
  ![(1024, 0), (237927408, 0),
    (202700545, 783554293), (202700545, -783554293),
    (1016464686, 22922367), (1016464686, -22922367),
    (869312296, 1168045873), (869312296, -1168045873),
    (1642771780, 1019121309), (1642771780, -1019121309),
    (2149786478, 401441672), (2149786478, -401441672)]

private noncomputable def center (i : Fin 12) : ℂ :=
  ⟨(coordinates i).1 / 1000000000, (coordinates i).2 / 1000000000⟩

private noncomputable def radius : ℝ := 100 / 1000000000

private theorem interval12_eval (z : ℂ) :
    interval12.eval z =
    z^12 - (19/5) * z^3 + (1083/400) * z^2 + (361/4000) * z + (361/160000) := by
  simp [interval12]

private theorem interval12_derivative_eval (z : ℂ) :
    interval12.derivative.eval z =
    12 * z^11 - (57/5) * z^2 + (1083/200) * z + (361/4000) := by
  simp [interval12, derivative_mul]
  ring

private def fNumerator (w : GaussianInt) : GaussianInt :=
  160000*w^12 - 608000*w^3*1000000000^9 + 433200*w^2*1000000000^10 +
    14440*w*1000000000^11 + 361*1000000000^12

private def gNumerator (w : GaussianInt) : GaussianInt :=
  1920000*w^11 - 1824000*w^2*1000000000^9 + 866400*w*1000000000^10 +
    14440*1000000000^11

private def xNumerator (i : Fin 12) : GaussianInt :=
  ⟨1000000000 - (coordinates i).1, -(coordinates i).2⟩

private theorem numerator_check (i : Fin 12) :
    (fNumerator (xNumerator i)).norm < (gNumerator (xNumerator i)).norm := by
  fin_cases i <;> decide

private theorem f_rep (w : GaussianInt) :
    ((fNumerator w : GaussianInt) : ℂ) =
      160000 * 1000000000^12 * interval12.eval ((w : ℂ) / 1000000000) := by
  simp only [fNumerator, map_add, map_sub, map_mul, map_pow, map_ofNat,
    interval12_eval]
  ring

private theorem g_rep (w : GaussianInt) :
    ((gNumerator w : GaussianInt) : ℂ) =
      160000 * 1000000000^11 * interval12.derivative.eval ((w : ℂ) / 1000000000) := by
  simp only [gNumerator, map_add, map_sub, map_mul, map_pow, map_ofNat,
    interval12_derivative_eval]
  ring

private theorem shift_center (i : Fin 12) :
    ((xNumerator i : GaussianInt) : ℂ) / 1000000000 = 1 - center i := by
  apply Complex.ext <;>
    simp [center, xNumerator, Complex.div_re, Complex.div_im, Complex.sub_re,
      Complex.sub_im, ← Complex.ofReal_ofNat] <;> ring

private theorem root_near_center (i : Fin 12) :
    ∃ z, interval12.eval (1 - z) = 0 ∧ ‖z - center i‖ < radius := by
  have hcast : ((fNumerator (xNumerator i)).norm : ℝ) <
      ((gNumerator (xNumerator i)).norm : ℝ) := by
    exact_mod_cast numerator_check i
  rw [GaussianInt.intCast_real_norm, GaussianInt.intCast_real_norm, f_rep, g_rep,
    shift_center, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hcast
  have hnorm := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hcast
  simp only [norm_mul, norm_pow, Complex.norm_ofNat] at hnorm
  have hsmall :
      1000000000 * ‖interval12.eval (1 - center i)‖ <
        ‖interval12.derivative.eval (1 - center i)‖ := by
    refine lt_of_mul_lt_mul_left (a := (160000 : ℝ) * 1000000000^11) ?_ (by norm_num)
    convert hnorm using 1
    ring
  have h := exists_root_in_disk interval12 (1 - center i) radius (by norm_num [radius])
    (by rw [interval12_degree]
        norm_num [radius] at *
        linarith [norm_nonneg (interval12.eval (1 - center i))])
  obtain ⟨x, hx, hdist⟩ := h
  refine ⟨1 - x, by simpa using hx, ?_⟩
  rwa [show 1 - x - center i = - (x - (1 - center i)) by ring, norm_neg]

private theorem centers_separated (i j : Fin 12) (hij : i ≠ j) :
    2 * radius < ‖center i - center j‖ := by
  have certificate : ∀ i j : Fin 12, i ≠ j →
      200 < |(coordinates i).1 - (coordinates j).1| ∨
      200 < |(coordinates i).2 - (coordinates j).2| := by decide
  by_contra! h
  obtain hx | hy := certificate i j hij
  · have hlarge : (200 : ℝ) < |(coordinates i).1 - ((coordinates j).1 : ℝ)| := by
      exact_mod_cast hx
    have hsmall := (Complex.abs_re_le_norm (center i - center j)).trans h
    simp only [Complex.sub_re, center, ← sub_div, abs_div, radius] at hsmall
    norm_num at hsmall
    linarith
  · have hlarge : (200 : ℝ) < |(coordinates i).2 - ((coordinates j).2 : ℝ)| := by
      exact_mod_cast hy
    have hsmall := (Complex.abs_im_le_norm (center i - center j)).trans h
    simp only [Complex.sub_im, center, ← sub_div, abs_div, radius] at hsmall
    norm_num at hsmall
    linarith

private theorem centers_right (i : Fin 12) : radius < (center i).re := by
  have certificate : ∀ j : Fin 12, 100 < (coordinates j).1 := by decide
  have hi : (100 : ℝ) < (coordinates i).1 := by exact_mod_cast certificate i
  simpa [center, radius] using div_lt_div_of_pos_right hi (by norm_num : (0 : ℝ) < 1000000000)

private theorem interval12_ne_zero : interval12 ≠ 0 := by
  intro h
  have hd := interval12_degree
  rw [h, natDegree_zero] at hd
  contradiction

/-- Every root of the characteristic polynomial, in the variable eig, lies in the
open right half-plane. The proof covers the entire spectrum by disjoint disks. -/
theorem spectrum_positive (eig : ℂ) (heig : interval12.eval (1 - eig) = 0) :
    0 < eig.re := by
  classical
  choose z hzRoot hzNear using root_near_center
  have hinj : Function.Injective (fun i => 1 - z i) := by
    intro i j heq
    by_contra hne
    have hz : z i = z j := by simpa using heq
    have hrewrite : center i - center j =
        (center i - z i) + (z j - center j) := by rw [hz]; ring
    have htriangle := norm_add_le (center i - z i) (z j - center j)
    rw [← hrewrite, norm_sub_rev (center i) (z i)] at htriangle
    linarith [centers_separated i j hne, hzNear i, hzNear j]
  let image : Finset ℂ := Finset.univ.image (fun i => 1 - z i)
  have hcard : image.card = 12 := by
    rw [show image = Finset.univ.image (fun i => 1 - z i) from rfl,
      Finset.card_image_of_injective _ hinj]
    simp
  have hsub : image ⊆ interval12.roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots interval12_ne_zero).mpr (hzRoot i))
  have hbound : interval12.roots.toFinset.card ≤ 12 := by
    rw [← interval12_degree]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have heq := Finset.eq_of_subset_of_card_le hsub (hbound.trans_eq hcard.symm)
  have hmem : 1 - eig ∈ image := by
    rw [heq]
    exact Multiset.mem_toFinset.mpr ((mem_roots interval12_ne_zero).mpr heig)
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  have hzi : z i = eig := by simpa using hi
  have hclose := hzNear i
  rw [hzi] at hclose
  have hcoordinate := (Complex.abs_re_le_norm (eig - center i)).trans_lt hclose
  simp only [Complex.sub_re] at hcoordinate
  linarith [(abs_lt.mp hcoordinate).1, centers_right i]

/-- A root violates the strict algebraic slope bound 15/4, which exceeds cot(π/12). -/
theorem spectrum_sector_witness :
    ∃ eig : ℂ, interval12.eval (1 - eig) = 0 ∧ 15 * eig.re < 4 * eig.im := by
  obtain ⟨eig, hroot, hclose⟩ := root_near_center 2
  refine ⟨eig, hroot, ?_⟩
  have hre := (Complex.abs_re_le_norm (eig - center 2)).trans_lt hclose
  have him := (Complex.abs_im_le_norm (eig - center 2)).trans_lt hclose
  have hbound : 15 * ((center 2).re + radius) < 4 * ((center 2).im - radius) := by
    norm_num [center, coordinates, radius]
  simp only [Complex.sub_re] at hre
  simp only [Complex.sub_im] at him
  linarith [(abs_lt.mp hre).2, (abs_lt.mp him).1]


/-- This is 160000 times (I - A), with the diagonals of A as in the paper. -/
def scaled : Matrix (Fin 12) (Fin 12) ℤ := fun i j =>
  match (j.val : ℤ) - (i.val : ℤ) with
  | -1 => -160000
  | 8 => 152000
  | 9 => 144400
  | 10 => -7220
  | 11 => 361
  | _ => 0

/-- The complex matrix whose entries are the published rational witness. -/
noncomputable def witness : Matrix (Fin 12) (Fin 12) ℂ :=
  1 - ((1 : ℂ) / 160000) • scaled.map (Int.castRingHom ℂ)

private noncomputable def scaledPoly : ℤ[X] :=
  X^12 - C (608000 * 160000^8) * X^3 + C (433200 * 160000^9) * X^2 +
    C (14440 * 160000^10) * X + C (361 * 160000^11)

private def scaledEval (x : ℤ) : ℤ :=
  x^12 - (608000 * 160000^8) * x^3 + (433200 * 160000^9) * x^2 +
    (14440 * 160000^10) * x + (361 * 160000^11)

private theorem scaledPoly_eval (x : ℤ) : scaledPoly.eval x = scaledEval x := by
  simp [scaledPoly, scaledEval]

private theorem scaledPoly_degree : scaledPoly.natDegree = 12 := by
  unfold scaledPoly
  compute_degree!

private def dataAt (x : ℤ) : Array ℤ :=
  (Matrix.scalar (Fin 12) x - scaled).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem det_eval_certificate (i : Fin 13) :
    BirdDet.birdDet 12 (dataAt i.val) = scaledEval i.val := by
  fin_cases i <;> decide +kernel

private theorem eval_at (i : Fin 13) :
    scaled.charpoly.eval (i.val : ℤ) = scaledPoly.eval (i.val : ℤ) := by
  have h := BirdDet.det_eq_birdDet (n := 12) (dataAt i.val) (by simp [dataAt])
  rw [Matrix.eval_charpoly, scaledPoly_eval]
  rw [det_eval_certificate i] at h
  simpa only [dataAt, Matrix.ofArray_toArray] using h

private theorem scaled_charpoly : scaled.charpoly = scaledPoly := by
  classical
  by_contra hneq
  let p := scaled.charpoly - scaledPoly
  have hp : p ≠ 0 := sub_ne_zero.mpr hneq
  have hdeg : p.natDegree ≤ 12 := by
    dsimp [p]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) scaledPoly_degree.le)
  let pts : Finset ℤ := Finset.univ.image (fun i : Fin 13 => (i.val : ℤ))
  have hinj : Function.Injective (fun i : Fin 13 => (i.val : ℤ)) := by
    intro i j h
    exact Fin.ext (Int.ofNat.inj h)
  have hcard : pts.card = 13 := by
    simp [pts, Finset.card_image_of_injective _ hinj]
  have hsub : pts ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    apply Multiset.mem_toFinset.mpr
    rw [mem_roots hp]
    simp [p, eval_at i]
  have h := (Finset.card_le_card hsub).trans <|
    (Multiset.toFinset_card_le _).trans <| (card_roots' p).trans hdeg
  rw [hcard] at h
  omega

private theorem scaled_eval_complex (x : ℂ) :
    (scaledPoly.map (Int.castRingHom ℂ)).eval (160000*x) =
      160000^12 * interval12.eval x := by
  simp [scaledPoly, interval12_eval]
  ring

private theorem eigenvalue_iff (eig : ℂ) :
    ((eig • (1 : Matrix (Fin 12) (Fin 12) ℂ)) - witness).det = 0 ↔
      interval12.eval (1 - eig) = 0 := by
  let s : Matrix (Fin 12) (Fin 12) ℂ := scaled.map (Int.castRingHom ℂ)
  have hs : s.charpoly = scaledPoly.map (Int.castRingHom ℂ) := by
    change (scaled.map (Int.castRingHom ℂ)).charpoly = _
    rw [Matrix.charpoly_map, scaled_charpoly]
  have hm :
      (160000 * (1 - eig)) • (1 : Matrix (Fin 12) (Fin 12) ℂ) - s =
        (-160000 : ℂ) • (eig • (1 : Matrix (Fin 12) (Fin 12) ℂ) - witness) := by
    rw [witness, ← show s = _ from rfl]
    module
  have he := scaled_eval_complex (1 - eig)
  have scalar_eq (x : ℂ) : Matrix.scalar (Fin 12) x = x • (1 : Matrix (Fin 12) (Fin 12) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [← hs, Matrix.eval_charpoly, scalar_eq, hm, Matrix.det_smul] at he
  simp only [Fintype.card_fin] at he
  have he' : (160000 : ℂ)^12 *
      ((eig • (1 : Matrix (Fin 12) (Fin 12) ℂ)) - witness).det =
        160000^12 * interval12.eval (1 - eig) := by
    convert he using 1 <;> ring
  rw [mul_left_cancel₀ (by norm_num : (160000 : ℂ)^12 ≠ 0) he']

/-- Every eigenvalue of the rational matrix has positive real part, and one
eigenvalue has imaginary-to-real ratio strictly greater than 15/4. -/
theorem witness_positive_and_outside_slope :
    (∀ eig : ℂ, ((eig • (1 : Matrix (Fin 12) (Fin 12) ℂ)) - witness).det = 0 →
      0 < eig.re) ∧
    (∃ eig : ℂ, ((eig • (1 : Matrix (Fin 12) (Fin 12) ℂ)) - witness).det = 0 ∧
      15 * eig.re < 4 * eig.im) := by
  constructor
  · intro eig h
    exact spectrum_positive eig ((eigenvalue_iff eig).mp h)
  · obtain ⟨eig, h, hs⟩ := spectrum_sector_witness
    exact ⟨eig, (eigenvalue_iff eig).mpr h, hs⟩


private theorem tan_sector_bound : Real.tan (Real.pi / 2 - Real.pi / 12) < 15/4 := by
  rw [show Real.pi / 2 - Real.pi / 12 = Real.pi / 4 + Real.pi / 6 by ring,
    Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_pi_div_four,
    Real.cos_pi_div_four, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : (19 : ℝ)/11 < Real.sqrt 3 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2) := by
    nlinarith [mul_pos h2 (show 0 < Real.sqrt 3 - 1 by linarith)]
  apply (div_lt_iff₀ hpos).2
  nlinarith [mul_pos h2 (show 0 < 11 * Real.sqrt 3 - 19 by linarith)]

/-- The witness violates Varga's angle after any nonnegative real shift of the
sector's origin, which in particular covers the least real eigenvalue. -/
theorem witness_outside_sector (least : ℝ) (hLeast : 0 ≤ least) :
    ∃ eig : ℂ, ((eig • (1 : Matrix (Fin 12) (Fin 12) ℂ)) - witness).det = 0 ∧
      Real.pi / 2 - Real.pi / 12 < |(eig - (least : ℂ)).arg| := by
  obtain ⟨stable, ⟨eig, he, hSlope⟩⟩ := witness_positive_and_outside_slope
  refine ⟨eig, he, ?_⟩
  let w := eig - (least : ℂ)
  change Real.pi / 2 - Real.pi / 12 < |w.arg|
  by_contra! hArg
  have him : 0 < w.im := by
    simp [w]
    linarith [stable eig he]
  have hRe : 0 < w.re := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.mp (hArg.trans_lt (by linarith [Real.pi_pos]))
    refine h.resolve_right ?_
    intro hw
    simpa [hw] using him
  have hNonneg := Complex.arg_nonneg_iff.mpr him.le
  have hWindow : w.arg ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, le_abs_self w.arg]⟩
  have hLimit : Real.pi / 2 - Real.pi / 12 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hTan := Real.strictMonoOn_tan.monotoneOn hWindow hLimit ((le_abs_self w.arg).trans hArg)
  rw [Complex.tan_arg] at hTan
  have hRatio := (div_lt_iff₀ hRe).mp (hTan.trans_lt tan_sector_bound)
  simp [w] at hRatio
  linarith

end ARXM30020
