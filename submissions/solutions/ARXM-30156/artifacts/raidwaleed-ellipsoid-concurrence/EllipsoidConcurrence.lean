import Mathlib

/-!
# Polyhedra circumscribed about an ellipsoid: the affine certificate

Companion file to the reduction of Open Problem 2.5 to Open Problem 2.4 in F. Smarandache,
*Nine Solved and Nine Open Problems in Elementary Geometry*, arXiv:1003.2153v4, p. 2.

Everything is written in coordinates of real 3-space. `M` is an arbitrary real 3 × 3 matrix with
`det M ≠ 0`, entered entry by entry, `o` is a point, and `φ u = o + M u` is the corresponding
invertible affine map. It sends the unit sphere `x² + y² + z² = 1` onto the ellipsoid
`E(M, o) = {v | ‖adj(M) (v - o)‖² = det(M)²}`, that is `‖M⁻¹ (v - o)‖ = 1`.

Checked below:
* the inverse of `φ`; `φ` is a bijection;
* the incidence certificate `peval (mapPlane M o h) (φ u) = det M * peval h u`, and that
  `mapPlane` and `pullPlane` describe the image and the preimage of a plane;
* concurrence of an arbitrary indexed family of planes, of lines given as pairs of planes, and of
  lines through two points, in both directions and member by member; proportional directions;
* the sphere is sent onto the ellipsoid; a plane meets the sphere in exactly one point iff its
  image meets the ellipsoid in exactly one point (the image point), and conversely for preimages;
* the tangent-plane substitution: the image of `u x + v y + w z = 1` is the polar (tangent) plane
  of `E(M, o)` at `φ (u, v, w)`, with the gradient identity; the diagonal case in the usual form.

The geometric layer (polyhedra, faces, the families of lines in the problem) is in SOLUTION.md.
-/

noncomputable section

namespace EllipsoidConcurrence

/-! ## Points, matrices and the affine map -/

/-- A point (or vector) of real 3-space. -/
structure Pt where
  x : ℝ
  y : ℝ
  z : ℝ

/-- Two points are equal when their coordinates are. -/
theorem pt_ext {u w : Pt} (hx : u.x = w.x) (hy : u.y = w.y) (hz : u.z = w.z) : u = w := by
  cases u
  cases w
  simp only [Pt.mk.injEq]
  exact ⟨hx, hy, hz⟩

def vadd (u w : Pt) : Pt := ⟨u.x + w.x, u.y + w.y, u.z + w.z⟩

def vsub (u w : Pt) : Pt := ⟨u.x - w.x, u.y - w.y, u.z - w.z⟩

def vsmul (c : ℝ) (u : Pt) : Pt := ⟨c * u.x, c * u.y, c * u.z⟩

def vdot (u w : Pt) : ℝ := u.x * w.x + u.y * w.y + u.z * w.z

/-- Squared Euclidean length. -/
def nsq (u : Pt) : ℝ := vdot u u

/-- A real 3 × 3 matrix, entry by entry. -/
structure Mat where
  a11 : ℝ
  a12 : ℝ
  a13 : ℝ
  a21 : ℝ
  a22 : ℝ
  a23 : ℝ
  a31 : ℝ
  a32 : ℝ
  a33 : ℝ

def det (m : Mat) : ℝ :=
  m.a11 * (m.a22 * m.a33 - m.a23 * m.a32) - m.a12 * (m.a21 * m.a33 - m.a23 * m.a31) +
    m.a13 * (m.a21 * m.a32 - m.a22 * m.a31)

/-- The adjugate matrix (transposed cofactors): `adj M * M = M * adj M = det M • 1`. -/
def adj (m : Mat) : Mat :=
  ⟨m.a22 * m.a33 - m.a23 * m.a32, m.a13 * m.a32 - m.a12 * m.a33, m.a12 * m.a23 - m.a13 * m.a22,
   m.a23 * m.a31 - m.a21 * m.a33, m.a11 * m.a33 - m.a13 * m.a31, m.a13 * m.a21 - m.a11 * m.a23,
   m.a21 * m.a32 - m.a22 * m.a31, m.a12 * m.a31 - m.a11 * m.a32, m.a11 * m.a22 - m.a12 * m.a21⟩

/-- `M u`. -/
def mv (m : Mat) (u : Pt) : Pt :=
  ⟨m.a11 * u.x + m.a12 * u.y + m.a13 * u.z,
   m.a21 * u.x + m.a22 * u.y + m.a23 * u.z,
   m.a31 * u.x + m.a32 * u.y + m.a33 * u.z⟩

/-- `Mᵀ u`. -/
def mtv (m : Mat) (u : Pt) : Pt :=
  ⟨m.a11 * u.x + m.a21 * u.y + m.a31 * u.z,
   m.a12 * u.x + m.a22 * u.y + m.a32 * u.z,
   m.a13 * u.x + m.a23 * u.y + m.a33 * u.z⟩

/-- The affine map `φ u = o + M u`. -/
def amap (m : Mat) (o u : Pt) : Pt := vadd o (mv m u)

/-- The inverse map `v ↦ M⁻¹ (v - o) = det(M)⁻¹ adj(M) (v - o)`. -/
def ainv (m : Mat) (o v : Pt) : Pt := vsmul (det m)⁻¹ (mv (adj m) (vsub v o))

theorem adj_mv_mv (m : Mat) (u : Pt) : mv (adj m) (mv m u) = vsmul (det m) u := by
  apply pt_ext <;> simp only [mv, adj, vsmul, det] <;> ring

theorem mv_adj_mv (m : Mat) (u : Pt) : mv m (mv (adj m) u) = vsmul (det m) u := by
  apply pt_ext <;> simp only [mv, adj, vsmul, det] <;> ring

theorem mv_vsmul (m : Mat) (c : ℝ) (u : Pt) : mv m (vsmul c u) = vsmul c (mv m u) := by
  apply pt_ext <;> simp only [mv, vsmul] <;> ring

theorem vsub_amap (m : Mat) (o u : Pt) : vsub (amap m o u) o = mv m u := by
  apply pt_ext <;> simp only [vsub, amap, vadd] <;> ring

/-- The only place where a nonzero real is turned into an inverse. -/
theorem ec_inv_mul {d : ℝ} (hd : d ≠ 0) : d⁻¹ * d = 1 :=
  inv_mul_cancel₀ hd

theorem amap_ainv (m : Mat) (o v : Pt) (hd : det m ≠ 0) : amap m o (ainv m o v) = v := by
  have hk := ec_inv_mul hd
  unfold amap ainv
  rw [mv_vsmul, mv_adj_mv]
  apply pt_ext <;> simp only [vadd, vsmul, vsub]
  · linear_combination (v.x - o.x) * hk
  · linear_combination (v.y - o.y) * hk
  · linear_combination (v.z - o.z) * hk

theorem ainv_amap (m : Mat) (o u : Pt) (hd : det m ≠ 0) : ainv m o (amap m o u) = u := by
  have hk := ec_inv_mul hd
  unfold ainv
  rw [vsub_amap, adj_mv_mv]
  apply pt_ext <;> simp only [vsmul]
  · linear_combination u.x * hk
  · linear_combination u.y * hk
  · linear_combination u.z * hk

theorem amap_injective (m : Mat) (o : Pt) (hd : det m ≠ 0) {u w : Pt}
    (h : amap m o u = amap m o w) : u = w := by
  have e := congrArg (ainv m o) h
  rwa [ainv_amap m o u hd, ainv_amap m o w hd] at e

theorem amap_bijective (m : Mat) (o : Pt) (hd : det m ≠ 0) : Function.Bijective (amap m o) :=
  ⟨fun _ _ h => amap_injective m o hd h, fun v => ⟨ainv m o v, amap_ainv m o v hd⟩⟩

/-! ## Planes and incidence -/

/-- The plane `p x + q y + r z + s = 0`, as a coefficient vector (not normalised). -/
structure Plane where
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ

def Plane.normal (h : Plane) : Pt := ⟨h.p, h.q, h.r⟩

def planeOf (n : Pt) (s : ℝ) : Plane := ⟨n.x, n.y, n.z, s⟩

/-- `p x + q y + r z + s`: the point lies on the plane iff this vanishes. -/
def peval (h : Plane) (u : Pt) : ℝ := h.p * u.x + h.q * u.y + h.r * u.z + h.s

/-- The image plane `φ(h)`: normal `adj(M)ᵀ n`, constant term `det(M) s - (adj(M)ᵀ n) · o`. -/
def mapPlane (m : Mat) (o : Pt) (h : Plane) : Plane :=
  planeOf (mtv (adj m) h.normal) (det m * h.s - vdot (mtv (adj m) h.normal) o)

/-- The preimage plane `φ⁻¹(h)`: normal `Mᵀ n`, constant term `s + n · o`. -/
def pullPlane (m : Mat) (o : Pt) (h : Plane) : Plane :=
  planeOf (mtv m h.normal) (h.s + vdot h.normal o)

theorem mapPlane_eval (m : Mat) (o : Pt) (h : Plane) (v : Pt) :
    peval (mapPlane m o h) v = vdot h.normal (mv (adj m) (vsub v o)) + det m * h.s := by
  simp only [peval, mapPlane, planeOf, mtv, mv, vsub, vdot, Plane.normal]
  ring

/-- Incidence certificate. -/
theorem incidence_certificate (m : Mat) (o : Pt) (h : Plane) (u : Pt) :
    peval (mapPlane m o h) (amap m o u) = det m * peval h u := by
  rw [mapPlane_eval, vsub_amap, adj_mv_mv]
  simp only [peval, vdot, vsmul, Plane.normal]
  ring

theorem pull_certificate (m : Mat) (o : Pt) (h : Plane) (u : Pt) :
    peval (pullPlane m o h) u = peval h (amap m o u) := by
  simp only [peval, pullPlane, planeOf, mtv, amap, vadd, mv, vdot, Plane.normal]
  ring

theorem incidence_iff (m : Mat) (o : Pt) (hd : det m ≠ 0) (h : Plane) (u : Pt) :
    peval (mapPlane m o h) (amap m o u) = 0 ↔ peval h u = 0 := by
  rw [incidence_certificate]
  exact mul_eq_zero.trans (or_iff_right hd)

/-- `mapPlane m o h` is exactly the image `φ(h)` of the plane `h`. -/
theorem mapPlane_is_image (m : Mat) (o : Pt) (hd : det m ≠ 0) (h : Plane) (v : Pt) :
    peval (mapPlane m o h) v = 0 ↔ ∃ u, peval h u = 0 ∧ amap m o u = v := by
  constructor
  · intro hv
    refine ⟨ainv m o v, (incidence_iff m o hd h _).1 ?_, amap_ainv m o v hd⟩
    rw [amap_ainv m o v hd]
    exact hv
  · rintro ⟨u, hu, rfl⟩
    exact (incidence_iff m o hd h u).2 hu

/-! ## Concurrence of planes and of lines -/

/-- An indexed family of planes has a common point. -/
def ConcurrentPlanes {I : Type*} (hs : I → Plane) : Prop := ∃ u, ∀ i, peval (hs i) u = 0

theorem concurrentPlanes_iff {I : Type*} (m : Mat) (o : Pt) (hd : det m ≠ 0) (hs : I → Plane) :
    ConcurrentPlanes (fun i => mapPlane m o (hs i)) ↔ ConcurrentPlanes hs := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨ainv m o v, fun i => (incidence_iff m o hd (hs i) _).1 ?_⟩
    rw [amap_ainv m o v hd]
    exact hv i
  · rintro ⟨u, hu⟩
    exact ⟨amap m o u, fun i => (incidence_iff m o hd (hs i) u).2 (hu i)⟩

/-- A line given as the intersection of two planes. -/
structure Line where
  h₁ : Plane
  h₂ : Plane

def OnLine (l : Line) (u : Pt) : Prop := peval l.h₁ u = 0 ∧ peval l.h₂ u = 0

def mapLine (m : Mat) (o : Pt) (l : Line) : Line := ⟨mapPlane m o l.h₁, mapPlane m o l.h₂⟩

theorem onLine_iff (m : Mat) (o : Pt) (hd : det m ≠ 0) (l : Line) (u : Pt) :
    OnLine (mapLine m o l) (amap m o u) ↔ OnLine l u :=
  and_congr (incidence_iff m o hd l.h₁ u) (incidence_iff m o hd l.h₂ u)

/-- An indexed family of lines (pairs of planes) has a common point. -/
def ConcurrentLines {I : Type*} (ls : I → Line) : Prop := ∃ u, ∀ i, OnLine (ls i) u

theorem concurrentLines_iff {I : Type*} (m : Mat) (o : Pt) (hd : det m ≠ 0) (ls : I → Line) :
    ConcurrentLines (fun i => mapLine m o (ls i)) ↔ ConcurrentLines ls := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨ainv m o v, fun i => (onLine_iff m o hd (ls i) _).1 ?_⟩
    rw [amap_ainv m o v hd]
    exact hv i
  · rintro ⟨u, hu⟩
    exact ⟨amap m o u, fun i => (onLine_iff m o hd (ls i) u).2 (hu i)⟩

/-- The point `p + t (q - p)`. -/
def lerp (p q : Pt) (t : ℝ) : Pt := vadd p (vsmul t (vsub q p))

/-- `u` lies on the line through `p` and `q`. -/
def OnJoin (p q u : Pt) : Prop := ∃ t : ℝ, u = lerp p q t

theorem amap_lerp (m : Mat) (o p q : Pt) (t : ℝ) :
    amap m o (lerp p q t) = lerp (amap m o p) (amap m o q) t := by
  apply pt_ext <;> simp only [amap, lerp, vadd, vsmul, vsub, mv] <;> ring

theorem onJoin_iff (m : Mat) (o : Pt) (hd : det m ≠ 0) (p q u : Pt) :
    OnJoin (amap m o p) (amap m o q) (amap m o u) ↔ OnJoin p q u := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, amap_injective m o hd (ht.trans (amap_lerp m o p q t).symm)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, amap_lerp m o p q t⟩

/-- The lines through `ps i` and `qs i` have a common point. -/
def ConcurrentJoins {I : Type*} (ps qs : I → Pt) : Prop := ∃ u, ∀ i, OnJoin (ps i) (qs i) u

theorem concurrentJoins_iff {I : Type*} (m : Mat) (o : Pt) (hd : det m ≠ 0) (ps qs : I → Pt) :
    ConcurrentJoins (fun i => amap m o (ps i)) (fun i => amap m o (qs i)) ↔
      ConcurrentJoins ps qs := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨ainv m o v, fun i => (onJoin_iff m o hd (ps i) (qs i) _).1 ?_⟩
    rw [amap_ainv m o v hd]
    exact hv i
  · rintro ⟨u, hu⟩
    exact ⟨amap m o u, fun i => (onJoin_iff m o hd (ps i) (qs i) u).2 (hu i)⟩

theorem vsub_amap_amap (m : Mat) (o p q : Pt) :
    vsub (amap m o q) (amap m o p) = mv m (vsub q p) := by
  apply pt_ext <;> simp only [vsub, amap, vadd, mv] <;> ring

theorem mv_injective (m : Mat) (hd : det m ≠ 0) {u w : Pt} (h : mv m u = mv m w) : u = w := by
  have hk := ec_inv_mul hd
  have e := congrArg (mv (adj m)) h
  rw [adj_mv_mv, adj_mv_mv] at e
  have ex := congrArg Pt.x e
  have ey := congrArg Pt.y e
  have ez := congrArg Pt.z e
  simp only [vsmul] at ex ey ez
  apply pt_ext
  · linear_combination (det m)⁻¹ * ex - (u.x - w.x) * hk
  · linear_combination (det m)⁻¹ * ey - (u.y - w.y) * hk
  · linear_combination (det m)⁻¹ * ez - (u.z - w.z) * hk

/-- The vectors `q - p` and `q' - p'` are proportional (parallel lines, or a degenerate pair). -/
def SameDirection (p q p' q' : Pt) : Prop := ∃ c : ℝ, vsub q' p' = vsmul c (vsub q p)

theorem sameDirection_iff (m : Mat) (o : Pt) (hd : det m ≠ 0) (p q p' q' : Pt) :
    SameDirection (amap m o p) (amap m o q) (amap m o p') (amap m o q') ↔
      SameDirection p q p' q' := by
  unfold SameDirection
  simp only [vsub_amap_amap]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, mv_injective m hd (hc.trans (mv_vsmul m c _).symm)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, mv_vsmul]⟩

/-! ## Sphere, ellipsoid and tangency -/

def OnSphere (u : Pt) : Prop := nsq u = 1

/-- The ellipsoid `E(M, o)`: `‖adj(M) (v - o)‖² = det(M)²`, i.e. `‖M⁻¹ (v - o)‖ = 1`. -/
def OnEllipsoid (m : Mat) (o v : Pt) : Prop := nsq (mv (adj m) (vsub v o)) = det m ^ 2

theorem ellipsoid_certificate (m : Mat) (o u : Pt) :
    nsq (mv (adj m) (vsub (amap m o u) o)) = det m ^ 2 * nsq u := by
  rw [vsub_amap, adj_mv_mv]
  simp only [nsq, vdot, vsmul]
  ring

/-- `x² + y² + z² = 1` iff the image point satisfies the ellipsoid equation. -/
theorem sphere_iff_ellipsoid (m : Mat) (o : Pt) (hd : det m ≠ 0) (u : Pt) :
    OnEllipsoid m o (amap m o u) ↔ OnSphere u := by
  have hk := ec_inv_mul hd
  unfold OnEllipsoid OnSphere
  rw [ellipsoid_certificate]
  constructor
  · intro h
    linear_combination (det m)⁻¹ ^ 2 * h - (nsq u - 1) * (1 + (det m)⁻¹ * det m) * hk
  · intro h
    linear_combination det m ^ 2 * h

/-- The ellipsoid is exactly the image of the unit sphere. -/
theorem ellipsoid_is_image (m : Mat) (o : Pt) (hd : det m ≠ 0) (v : Pt) :
    OnEllipsoid m o v ↔ ∃ u, OnSphere u ∧ amap m o u = v := by
  constructor
  · intro hv
    refine ⟨ainv m o v, (sphere_iff_ellipsoid m o hd _).1 ?_, amap_ainv m o v hd⟩
    rw [amap_ainv m o v hd]
    exact hv
  · rintro ⟨u, hu, rfl⟩
    exact (sphere_iff_ellipsoid m o hd u).2 hu

/-- The plane `h` meets the surface `S` in exactly one point, namely `t`. -/
def MeetsOnlyAt (S : Pt → Prop) (h : Plane) (t : Pt) : Prop :=
  S t ∧ peval h t = 0 ∧ ∀ u, S u → peval h u = 0 → u = t

/-- The plane `u x + v y + w z = 1` attached to the point `t = (u, v, w)`. -/
def tangentS (t : Pt) : Plane := ⟨t.x, t.y, t.z, -1⟩

theorem sq3_eq_zero {a b c : ℝ} (h : a * a + b * b + c * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : a * a = 0 := by linarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  have hb : b * b = 0 := by linarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  have hc : c * c = 0 := by linarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  exact ⟨mul_self_eq_zero.mp ha, mul_self_eq_zero.mp hb, mul_self_eq_zero.mp hc⟩

/-- At a point `t` of the unit sphere, the plane `t · x = 1` meets the sphere only at `t`. -/
theorem sphere_tangent (t : Pt) (ht : OnSphere t) : MeetsOnlyAt OnSphere (tangentS t) t := by
  have ht' : t.x * t.x + t.y * t.y + t.z * t.z = 1 := ht
  refine ⟨ht, ?_, ?_⟩
  · simp only [peval, tangentS]
    linear_combination ht'
  · intro u hu hut
    have hu' : u.x * u.x + u.y * u.y + u.z * u.z = 1 := hu
    simp only [peval, tangentS] at hut
    have h0 : (u.x - t.x) * (u.x - t.x) + (u.y - t.y) * (u.y - t.y) +
        (u.z - t.z) * (u.z - t.z) = 0 := by
      linear_combination hu' - 2 * hut + ht'
    obtain ⟨h1, h2, h3⟩ := sq3_eq_zero h0
    apply pt_ext
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3

/-- Tangency is preserved: a plane meets the sphere exactly at `t` iff its image meets the
ellipsoid exactly at `φ t`. -/
theorem meetsOnlyAt_map (m : Mat) (o : Pt) (hd : det m ≠ 0) (h : Plane) (t : Pt) :
    MeetsOnlyAt OnSphere h t ↔
      MeetsOnlyAt (OnEllipsoid m o) (mapPlane m o h) (amap m o t) := by
  constructor
  · rintro ⟨hS, hh, huniq⟩
    refine ⟨(sphere_iff_ellipsoid m o hd t).2 hS, (incidence_iff m o hd h t).2 hh, ?_⟩
    intro v hv hvh
    have hv' : OnEllipsoid m o (amap m o (ainv m o v)) := by
      rw [amap_ainv m o v hd]
      exact hv
    have hvh' : peval (mapPlane m o h) (amap m o (ainv m o v)) = 0 := by
      rw [amap_ainv m o v hd]
      exact hvh
    have e : ainv m o v = t :=
      huniq _ ((sphere_iff_ellipsoid m o hd _).1 hv') ((incidence_iff m o hd h _).1 hvh')
    rw [← e, amap_ainv m o v hd]
  · rintro ⟨hE, hh, huniq⟩
    refine ⟨(sphere_iff_ellipsoid m o hd t).1 hE, (incidence_iff m o hd h t).1 hh, ?_⟩
    intro u hu huh
    exact amap_injective m o hd
      (huniq _ ((sphere_iff_ellipsoid m o hd u).2 hu) ((incidence_iff m o hd h u).2 huh))

/-- Conversely: a plane meets the ellipsoid exactly at `v` iff its preimage meets the sphere
exactly at `φ⁻¹ v`. -/
theorem meetsOnlyAt_pull (m : Mat) (o : Pt) (hd : det m ≠ 0) (h : Plane) (v : Pt) :
    MeetsOnlyAt (OnEllipsoid m o) h v ↔
      MeetsOnlyAt OnSphere (pullPlane m o h) (ainv m o v) := by
  have e := amap_ainv m o v hd
  constructor
  · rintro ⟨hE, hh, huniq⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← sphere_iff_ellipsoid m o hd, e]
      exact hE
    · rw [pull_certificate, e]
      exact hh
    · intro u hu huh
      rw [pull_certificate] at huh
      have e' : amap m o u = v := huniq _ ((sphere_iff_ellipsoid m o hd u).2 hu) huh
      rw [← e', ainv_amap m o u hd]
  · rintro ⟨hS, hh, huniq⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← e]
      exact (sphere_iff_ellipsoid m o hd _).2 hS
    · rw [← e, ← pull_certificate]
      exact hh
    · intro w hw hwh
      have hw' : OnSphere (ainv m o w) := by
        rw [← sphere_iff_ellipsoid m o hd, amap_ainv m o w hd]
        exact hw
      have hwh' : peval (pullPlane m o h) (ainv m o w) = 0 := by
        rw [pull_certificate, amap_ainv m o w hd]
        exact hwh
      have e' : ainv m o w = ainv m o v := huniq _ hw' hwh'
      rw [← amap_ainv m o w hd, e', e]

/-! ## The tangent-plane substitution -/

/-- The polar plane of `v₀` for `E(M, o)`: `adj(M) (v₀ - o) · adj(M) (v - o) = det(M)²`.
Its normal `adj(M)ᵀ adj(M) (v₀ - o)` is half the gradient at `v₀` of the quadratic function that
defines `E(M, o)` (`quadric_expansion`), and the plane passes through `v₀` when `v₀` lies on the
ellipsoid (`polar_through`): it is the tangent plane of `E(M, o)` at `v₀`. -/
def polarPlane (m : Mat) (o v₀ : Pt) : Plane :=
  planeOf (mtv (adj m) (mv (adj m) (vsub v₀ o)))
    (-(det m ^ 2) - vdot (mtv (adj m) (mv (adj m) (vsub v₀ o))) o)

theorem polar_eval (m : Mat) (o v₀ v : Pt) :
    peval (polarPlane m o v₀) v =
      vdot (mv (adj m) (vsub v₀ o)) (mv (adj m) (vsub v o)) - det m ^ 2 := by
  simp only [peval, polarPlane, planeOf, mtv, mv, vsub, vdot]
  ring

theorem quadric_expansion (m : Mat) (o v₀ w : Pt) :
    nsq (mv (adj m) (vsub (vadd v₀ w) o)) =
      nsq (mv (adj m) (vsub v₀ o)) + 2 * vdot (polarPlane m o v₀).normal w +
        nsq (mv (adj m) w) := by
  simp only [nsq, polarPlane, planeOf, Plane.normal, mtv, mv, vsub, vadd, vdot]
  ring

theorem polar_through (m : Mat) (o v₀ : Pt) (h : OnEllipsoid m o v₀) :
    peval (polarPlane m o v₀) v₀ = 0 := by
  have h' : vdot (mv (adj m) (vsub v₀ o)) (mv (adj m) (vsub v₀ o)) = det m ^ 2 := h
  rw [polar_eval]
  linear_combination h'

/-- The image of the plane `u x + v y + w z = 1` (tangent to the unit sphere at `t = (u, v, w)`)
is, up to the nonzero factor `det M`, the polar plane of `E(M, o)` at `φ t`. -/
theorem tangent_substitution (m : Mat) (o t v : Pt) :
    peval (polarPlane m o (amap m o t)) v = det m * peval (mapPlane m o (tangentS t)) v := by
  rw [polar_eval, mapPlane_eval, vsub_amap, adj_mv_mv]
  simp only [vdot, vsmul, tangentS, Plane.normal]
  ring

/-! ## The diagonal case `(x, y, z) ↦ (ox + a x, oy + b y, oz + c z)` -/

def diag (a b c : ℝ) : Mat := ⟨a, 0, 0, 0, b, 0, 0, 0, c⟩

theorem amap_diag (a b c : ℝ) (o u : Pt) :
    amap (diag a b c) o u = ⟨o.x + a * u.x, o.y + b * u.y, o.z + c * u.z⟩ := by
  apply pt_ext <;> simp only [amap, vadd, mv, diag] <;> ring

theorem det_diag (a b c : ℝ) : det (diag a b c) = a * b * c := by
  simp only [det, diag]
  ring

/-- For `M = diag(a, b, c)`, `E(M, o)` is `((x-ox)/a)² + ((y-oy)/b)² + ((z-oz)/c)² = 1`. -/
theorem diag_ellipsoid (a b c : ℝ) (o v : Pt) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    OnEllipsoid (diag a b c) o v ↔
      ((v.x - o.x) / a) ^ 2 + ((v.y - o.y) / b) ^ 2 + ((v.z - o.z) / c) ^ 2 = 1 := by
  have ia := ec_inv_mul ha
  have ib := ec_inv_mul hb
  have ic := ec_inv_mul hc
  have hk := ec_inv_mul (mul_ne_zero (mul_ne_zero ha hb) hc)
  have key : nsq (mv (adj (diag a b c)) (vsub v o)) - det (diag a b c) ^ 2 =
      (a * b * c) ^ 2 *
        (((v.x - o.x) / a) ^ 2 + ((v.y - o.y) / b) ^ 2 + ((v.z - o.z) / c) ^ 2 - 1) := by
    simp only [nsq, vdot, mv, adj, vsub, det, diag]
    linear_combination (-(b ^ 2 * c ^ 2 * (v.x - o.x) ^ 2 * (1 + a⁻¹ * a))) * ia -
      (a ^ 2 * c ^ 2 * (v.y - o.y) ^ 2 * (1 + b⁻¹ * b)) * ib -
      (a ^ 2 * b ^ 2 * (v.z - o.z) ^ 2 * (1 + c⁻¹ * c)) * ic
  unfold OnEllipsoid
  constructor
  · intro h
    linear_combination (-((a * b * c)⁻¹ ^ 2)) * key + (a * b * c)⁻¹ ^ 2 * h -
      (((v.x - o.x) / a) ^ 2 + ((v.y - o.y) / b) ^ 2 + ((v.z - o.z) / c) ^ 2 - 1) *
        (1 + (a * b * c)⁻¹ * (a * b * c)) * hk
  · intro h
    linear_combination key + (a * b * c) ^ 2 * h

/-- For `M = diag(a, b, c)`, the image of `u x + v y + w z = 1` is, up to the factor `a b c`,
the familiar tangent plane `u (x-ox)/a + v (y-oy)/b + w (z-oz)/c = 1` at `φ (u, v, w)`. -/
theorem diag_tangent (a b c : ℝ) (o t v : Pt) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    peval (mapPlane (diag a b c) o (tangentS t)) v =
      a * b * c * (t.x * ((v.x - o.x) / a) + t.y * ((v.y - o.y) / b) +
        t.z * ((v.z - o.z) / c) - 1) := by
  have ia := ec_inv_mul ha
  have ib := ec_inv_mul hb
  have ic := ec_inv_mul hc
  rw [mapPlane_eval]
  simp only [vdot, mv, adj, vsub, det, diag, tangentS, Plane.normal]
  linear_combination (-(b * c * t.x * (v.x - o.x))) * ia - (a * c * t.y * (v.y - o.y)) * ib -
    (a * b * t.z * (v.z - o.z)) * ic

end EllipsoidConcurrence
