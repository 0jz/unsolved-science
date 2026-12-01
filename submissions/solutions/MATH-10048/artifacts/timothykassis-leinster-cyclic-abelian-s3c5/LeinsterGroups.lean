import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Divisors

namespace NormalOrderSum

abbrev NormalSub (G : Type*) [Group G] := {H : Subgroup G // H.Normal}

private instance finiteSub (G : Type*) [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H => (H : Set G)) SetLike.coe_injective

noncomputable def total (G : Type*) [Group G] [Finite G] : ℕ := by
  classical
  letI := Fintype.ofFinite (NormalSub G)
  exact ∑ H : NormalSub G, Nat.card H.val

def IsLeinster (G : Type*) [Group G] [Finite G] : Prop :=
  total G = 2 * Nat.card G

theorem total_cyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    total G = ∑ d ∈ (Nat.card G).divisors, d := by
  classical
  let := IsCyclic.commGroup (α := G)
  let e : NormalSub G ≃ ↥(Nat.card G).divisors :=
    { toFun := fun H => ⟨Nat.card H.val, Nat.mem_divisors.mpr
        ⟨H.val.card_subgroup_dvd_card, Nat.card_pos.ne'⟩⟩
      invFun := fun d => ⟨(powMonoidHom d.val : G →* G).ker, inferInstance⟩
      left_inv := fun H => Subtype.ext (IsCyclic.subgroup_eq_iff_card_eq.mpr (by
        rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right H.val.card_subgroup_dvd_card]))
      right_inv := fun d => Subtype.ext (by
        change Nat.card (powMonoidHom d.val : G →* G).ker = d.val
        rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (Nat.mem_divisors.mp d.property).1]) }
  let := Fintype.ofFinite (NormalSub G)
  exact (Fintype.sum_equiv e _ (fun d => d.val) (fun _ => rfl)).trans
    (Finset.sum_coe_sort _ id)

theorem cyclic_iff_perfect (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    IsLeinster G ↔ (Nat.card G).Perfect := by
  rw [IsLeinster, total_cyclic, Nat.perfect_iff_sum_divisors_eq_two_mul Nat.card_pos]

theorem zmod_iff_perfect (n : ℕ) [NeZero n] :
    IsLeinster (Multiplicative (ZMod n)) ↔ n.Perfect := by
  simpa [Nat.card_eq_fintype_card] using cyclic_iff_perfect (Multiplicative (ZMod n))

def CyclicOrder (n : ℕ) : Prop :=
  ∃ _ : NeZero n, IsLeinster (Multiplicative (ZMod n))

theorem cyclicOrder_iff (n : ℕ) : CyclicOrder n ↔ n.Perfect := by
  constructor
  · rintro ⟨hn, h⟩
    exact (zmod_iff_perfect n).mp h
  · intro h
    let : NeZero n := ⟨h.2.ne'⟩
    exact ⟨inferInstance, (zmod_iff_perfect n).mpr h⟩

theorem infinite_orders_iff (P : ℕ → Prop) :
    {n | P n ∧ CyclicOrder n}.Infinite ↔ {n | P n ∧ n.Perfect}.Infinite := by
  simp only [cyclicOrder_iff]

/-- Count incidences of elements with normal subgroups. -/
theorem noncyclic_comm_lt (G : Type*) [CommGroup G] [Finite G] (hn : ¬ IsCyclic G) :
    2 * Nat.card G < total G := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (NormalSub G)
  let Inc := (H : NormalSub G) × H.val
  let topN : NormalSub G := ⟨⊤, inferInstance⟩
  let cyc (g : G) : NormalSub G := ⟨Subgroup.zpowers g, inferInstance⟩
  have proper (g : G) : cyc g ≠ topN := fun h =>
    hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, congrArg Subtype.val h⟩)
  let f : G ⊕ G → Inc
    | .inl g => ⟨topN, ⟨g, Subgroup.mem_top _⟩⟩
    | .inr g => ⟨cyc g, ⟨g, Subgroup.mem_zpowers g⟩⟩
  let value (p : Inc) : G := p.2.val
  have inj : Function.Injective f := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (congrArg value h)
    · exact False.elim (proper y (congrArg Sigma.fst h).symm)
    · exact False.elim (proper x (congrArg Sigma.fst h))
    · exact congrArg Sum.inr (congrArg value h)
  have : Nontrivial G := (subsingleton_or_nontrivial G).resolve_left fun h => hn inferInstance
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let missed : Inc := ⟨cyc g, ⟨1, (cyc g).val.one_mem⟩⟩
  have miss : missed ∉ Set.range f := by
    rintro ⟨x | x, h⟩
    · exact proper g (congrArg Sigma.fst h).symm
    · have hx : x = 1 := congrArg value h
      subst x
      have he : Subgroup.zpowers (1 : G) = Subgroup.zpowers g :=
        congrArg (fun p : Inc => p.1.val) h
      exact hg (by simpa [← he, Subgroup.zpowers_one_eq_bot] using
        (Subgroup.mem_zpowers g : g ∈ Subgroup.zpowers g))
  let := Fintype.ofFinite Inc
  have lt := Fintype.card_lt_of_injective_of_notMem f inj miss
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_sum] at lt
  simpa only [two_mul, Inc, Nat.card_sigma, total] using lt

theorem abelian_iff (G : Type*) [CommGroup G] [Finite G] :
    IsLeinster G ↔ IsCyclic G ∧ (Nat.card G).Perfect := by
  constructor
  · intro h
    have hc : IsCyclic G := by
      by_contra hn
      exact (noncyclic_comm_lt G hn).ne h.symm
    exact ⟨hc, (cyclic_iff_perfect G).mp h⟩
  · rintro ⟨hc, hp⟩
    exact (cyclic_iff_perfect G).mpr hp

namespace TriangleProduct

open DihedralGroup

abbrev Triangle := DihedralGroup 3
abbrev C5 := Multiplicative (ZMod 5)
abbrev ExampleGroup := Triangle × C5

/-- Normal subgroup axioms on a decidable finite carrier. -/
private def closed {G : Type*} [Group G] (s : Finset G) : Prop :=
  1 ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) ∧ (∀ x ∈ s, x⁻¹ ∈ s) ∧
    ∀ x ∈ s, ∀ y : G, y * x * y⁻¹ ∈ s

private instance {G : Type*} [Group G] [Fintype G] [DecidableEq G] (s : Finset G) :
    Decidable (closed s) := by unfold closed; infer_instance

private def asNormal {G : Type*} [Group G] (s : Finset G) (h : closed s) : NormalSub G :=
  ⟨{ carrier := ↑s, one_mem' := h.1, mul_mem' := fun hx hy => h.2.1 _ hx _ hy,
     inv_mem' := fun hx => h.2.2.1 _ hx }, ⟨h.2.2.2⟩⟩

def triangleSet : Fin 3 → Finset Triangle
  | 0 => {1}
  | 1 => {r 0, r 1, r 2}
  | _ => Finset.univ

def fiveSet : Fin 2 → Finset C5
  | 0 => {1}
  | _ => Finset.univ

private theorem triangle_closed : ∀ i, closed (triangleSet i) := by decide
private theorem five_closed : ∀ i, closed (fiveSet i) := by decide

private theorem triangle_complete :
    ∀ s : Finset Triangle, closed s → ∃ i, triangleSet i = s := by decide
private theorem five_complete :
    ∀ s : Finset C5, closed s → ∃ i, fiveSet i = s := by decide

private def factorProduct (ij : Fin 3 × Fin 2) : NormalSub ExampleGroup :=
  let A := asNormal _ (triangle_closed ij.1)
  let B := asNormal _ (five_closed ij.2)
  letI := A.property
  letI := B.property
  ⟨A.val.prod B.val, inferInstance⟩

private theorem factor_mem (ij : Fin 3 × Fin 2) (x : Triangle) (y : C5) :
    (x,y) ∈ (factorProduct ij).val ↔ x ∈ triangleSet ij.1 ∧ y ∈ fiveSet ij.2 := Iff.rfl

private theorem slices {G K : Type*} [Group G] [Fintype G] [Group K]
    (f : G →* K) (H : NormalSub K) :
    ∃ s : Finset G, closed s ∧ ∀ x, x ∈ s ↔ f x ∈ H.val := by
  classical
  let S := H.val.comap f
  let := H.property
  refine ⟨Finset.univ.filter (· ∈ S), ?_, by simp [S]⟩
  simp only [closed, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨S.one_mem, fun _ hx _ hy => S.mul_mem hx hy, fun _ hx => S.inv_mem hx,
    (inferInstance : S.Normal).conj_mem⟩

private theorem factor_bijective : Function.Bijective factorProduct := by
  constructor
  · intro i j h
    have same (x : Triangle) (y : C5) := (factor_mem i x y).symm.trans
      ((congrArg (fun N : NormalSub ExampleGroup => (x,y) ∈ N.val) h).to_iff.trans
        (factor_mem j x y))
    have unique : ∀ i j : Fin 3 × Fin 2,
        (∀ x y, (x ∈ triangleSet i.1 ∧ y ∈ fiveSet i.2) ↔
          (x ∈ triangleSet j.1 ∧ y ∈ fiveSet j.2)) → i = j := by decide
    exact unique i j same
  · intro H
    obtain ⟨s, hs, hleft⟩ := slices (MonoidHom.inl Triangle C5) H
    obtain ⟨t, ht, hright⟩ := slices (MonoidHom.inr Triangle C5) H
    obtain ⟨i, rfl⟩ := triangle_complete s hs
    obtain ⟨j, rfl⟩ := five_complete t ht
    refine ⟨(i,j), Subtype.ext (Subgroup.ext ?_)⟩
    rintro ⟨x,y⟩
    rw [factor_mem, hleft, hright]
    change (x,1) ∈ H.val ∧ (1,y) ∈ H.val ↔ (x,y) ∈ H.val
    constructor
    · rintro ⟨hx,hy⟩
      simpa using H.val.mul_mem hx hy
    · intro h
      have powers : ∀ x : Triangle, ∀ y : C5,
          (x,y)^25 = (x,1) ∧ (x,y)^6 = (1,y) := by decide
      obtain ⟨hl,hr⟩ := powers x y
      exact ⟨hl ▸ H.val.pow_mem h 25, hr ▸ H.val.pow_mem h 6⟩

noncomputable def normalSubgroupsEquiv : Fin 3 × Fin 2 ≃ NormalSub ExampleGroup :=
  Equiv.ofBijective factorProduct factor_bijective

theorem normalSubgroupsEquiv_mem (ij : Fin 3 × Fin 2) (x : Triangle) (y : C5) :
    (x,y) ∈ (normalSubgroupsEquiv ij).val ↔ x ∈ triangleSet ij.1 ∧ y ∈ fiveSet ij.2 :=
  factor_mem ij x y

theorem order_thirty : Nat.card ExampleGroup = 30 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem noncommuting : ∃ a b : ExampleGroup, a * b ≠ b * a := by
  exact ⟨(r 1,1),(sr 0,1), by decide⟩

theorem leinster_thirty : IsLeinster ExampleGroup := by
  classical
  let := Fintype.ofFinite (NormalSub ExampleGroup)
  have sizes (ij : Fin 3 × Fin 2) : Nat.card (factorProduct ij).val =
      (triangleSet ij.1).card * (fiveSet ij.2).card := by
    let A := asNormal _ (triangle_closed ij.1)
    let B := asNormal _ (five_closed ij.2)
    change Nat.card (A.val.prod B.val) = _
    rw [Nat.card_congr (A.val.prodEquiv B.val).toEquiv, Nat.card_prod]
    change Nat.card ↥(triangleSet ij.1) * Nat.card ↥(fiveSet ij.2) = _
    simp
  unfold IsLeinster
  rw [order_thirty]
  unfold total
  rw [← Fintype.sum_equiv normalSubgroupsEquiv (fun ij => Nat.card (factorProduct ij).val)
    (fun N => Nat.card N.val) (fun _ => rfl)]
  simp_rw [sizes]
  decide

end TriangleProduct
end NormalOrderSum
