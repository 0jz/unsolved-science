import Mathlib

/-!
# MATH-10045: Herzog–Schönheim conjecture — cyclic case with the Newman–Znám multiplicity bound

The conjecture itself is NOT proved here.  The cyclic case / exact covers of `ℤ` are classical
(Mirsky–Newman, Davenport–Radó; multiplicity bound: Znám, M. Newman).  The two-equal-indices
conclusion is also covered by external Lean developments for finite abelian and for all solvable
groups; see NOTES.md.

Proof: if `K` is a normal member with cyclic quotient of order `m > 1` and no member is strictly
inside `K`, take a character `χ` with kernel `K`.  Summing `χ ^ t` (`t` coprime to `m`) over the
partition gives `∑ χ (g j) ^ t = 0` over the `j` with `H j = K`.  If there were `k < minFac m` such
`j`, this would hold for `t = 1, …, k`, contradicting Vandermonde.

Main statements: `minFac_le_card`, `minFac_le_card_maxIndex`, `cyclic_largest_index`,
`herzogSchonheim_cyclic`, `herzogSchonheim_zmod`, `exactCover_int`, `mirskyNewman`;
sanity checks: `isCosetPartition_iff`, `example_cover`, `trivial_partition`.
-/

open scoped Pointwise
open Finset

namespace HerzogSchonheim

/-- The finite indexed family of left cosets `g i • H i` partitions `G`:
every element lies in exactly one of them. -/
def IsCosetPartition {G ι : Type*} [Group G] (g : ι → G) (H : ι → Subgroup G) : Prop :=
  ∀ x : G, ∃! i, x ∈ g i • (H i : Set G)

/-- Sanity check: the definition is "pairwise disjoint and covering". -/
theorem isCosetPartition_iff {G ι : Type*} [Group G] (g : ι → G) (H : ι → Subgroup G) :
    IsCosetPartition g H ↔
      (Pairwise fun i j => Disjoint (g i • (H i : Set G)) (g j • (H j : Set G))) ∧
        (⋃ i, g i • (H i : Set G)) = Set.univ := by
  constructor
  · intro h
    refine ⟨fun i j hij => Set.disjoint_left.2 fun x hi hj => hij ((h x).unique hi hj), ?_⟩
    ext x
    simpa using (h x).exists
  · rintro ⟨hd, hc⟩ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hc.symm ▸ Set.mem_univ x)
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) hj hi

theorem mem_coset {G : Type*} [Group G] (a x : G) (K : Subgroup G) :
    x ∈ a • (K : Set G) ↔ a⁻¹ * x ∈ K := by
  rw [Set.mem_smul_set_iff_inv_smul_mem]; rfl

/-- Vandermonde step: distinct nonzero numbers whose first `k` power sums vanish, `k` = how many. -/
theorem eq_empty_of_powerSums {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hinj : Set.InjOn z S) (h0 : ∀ i ∈ S, z i ≠ 0)
    (hs : ∀ t, 1 ≤ t → t ≤ S.card → ∑ i ∈ S, z i ^ t = 0) : S = ∅ := by
  classical
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hne
  let P : Polynomial ℂ := ∏ j ∈ S.erase i₀, (Polynomial.X - Polynomial.C (z j))
  have hdeg : P.natDegree = S.card - 1 := by
    simp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem hi₀]
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  have h1 : ∑ i ∈ S, z i * P.eval (z i) = 0 := by
    simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e he => ?_
    have he' : e + 1 ≤ S.card := by
      have := Finset.mem_range.1 he
      omega
    have := hs (e + 1) (by omega) he'
    calc ∑ i ∈ S, z i * (P.coeff e * z i ^ e) = P.coeff e * ∑ i ∈ S, z i ^ (e + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_eq_single_of_mem i₀ hi₀] at h1
  · rcases mul_eq_zero.1 h1 with h | h
    · exact h0 _ hi₀ h
    · simp only [P, Polynomial.eval_prod] at h
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 h
      rw [Finset.mem_erase] at hj
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hj0
      exact hj.1 (hinj hj.2 hi₀ (sub_eq_zero.1 hj0).symm)
  · intro j hj hne
    have : P.eval (z j) = 0 := by
      simp only [P, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hj⟩) (by simp)
    rw [this, mul_zero]

theorem coset_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G] (χ : G →* ℂ) (a : G)
    (K : Subgroup G) [DecidablePred (· ∈ K)] :
    ∑ x : G, (if a⁻¹ * x ∈ K then χ x else 0) = χ a * ∑ h : K, χ h := by
  rw [← Equiv.sum_comp (Equiv.mulLeft a)]
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_subtype _ (by simp) _

/-- Key identity (finite group): a character whose kernel is a minimal member `K ≠ ⊤`. -/
theorem sum_char_eq_zero {G ι : Type*} [Group G] [Finite G] [Fintype ι]
    {g : ι → G} {H : ι → Subgroup G} (hP : IsCosetPartition g H) {K : Subgroup G}
    (hK : K ≠ ⊤) (hmin : ∀ j, H j ≤ K → H j = K) (χ : G →* ℂ)
    (hχ : ∀ x, χ x = 1 ↔ x ∈ K) [DecidablePred fun i => H i = K] :
    ∑ i with H i = K, χ (g i) = 0 := by
  classical
  have := Fintype.ofFinite G
  have hne : χ ≠ 1 := by
    rintro rfl
    exact hK (eq_top_iff.2 fun x _ => (hχ x).1 rfl)
  have h0 : ∑ x : G, χ x = 0 := sum_hom_units_eq_zero χ hne
  have h1 : ∀ x : G, χ x = ∑ i, if (g i)⁻¹ * x ∈ H i then χ x else 0 := by
    intro x
    obtain ⟨i, hi, hu⟩ := hP x
    rw [Finset.sum_eq_single i]
    · rw [if_pos ((mem_coset _ _ _).1 hi)]
    · intro j _ hj
      rw [if_neg]
      exact fun hm => hj (hu j ((mem_coset _ _ _).2 hm))
    · simp
  have h2 : ∑ i, χ (g i) * ∑ h : H i, χ h = 0 := by
    rw [← h0, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (coset_sum χ (g i) (H i)).symm
  have h3 : ∀ i, χ (g i) * ∑ h : H i, χ h
      = if H i = K then χ (g i) * (Nat.card K : ℂ) else 0 := by
    intro i
    split_ifs with hi
    · congr 1
      have : ∀ h : H i, χ h = 1 := fun h => (hχ _).2 (hi ▸ h.2)
      rw [Finset.sum_congr rfl fun h _ => this h]
      simp [← hi]
    · have hr : χ.comp (H i).subtype ≠ 1 := by
        intro he
        refine hi (hmin i fun x hx => (hχ x).1 ?_)
        exact DFunLike.congr_fun he (⟨x, hx⟩ : H i)
      have := sum_hom_units_eq_zero _ hr
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at this
      rw [this, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.sum_filter, ← Finset.sum_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_right (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- A normal subgroup of finite index with cyclic quotient is the kernel of a complex character. -/
theorem exists_char {G : Type*} [Group G] (K : Subgroup G) [K.Normal] [K.FiniteIndex]
    [IsCyclic (G ⧸ K)] : ∃ χ : G →* ℂ, ∀ x, χ x = 1 ↔ x ∈ K := by
  have : NeZero (Nat.card (G ⧸ K)) := ⟨Nat.card_pos.ne'⟩
  let e : Multiplicative (ZMod (Nat.card (G ⧸ K))) ≃* G ⧸ K := zmodCyclicMulEquiv ‹_›
  refine ⟨((ZMod.stdAddChar (N := Nat.card (G ⧸ K))).toMonoidHom.comp
    e.symm.toMonoidHom).comp (QuotientGroup.mk' K), fun x => ?_⟩
  have hinj := ZMod.injective_stdAddChar (N := Nat.card (G ⧸ K))
  have key : ZMod.stdAddChar (Multiplicative.toAdd (e.symm (x : G ⧸ K))) = (1 : ℂ) ↔ x ∈ K := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := Nat.card (G ⧸ K))), hinj.eq_iff,
      ← QuotientGroup.eq_one_iff (N := K) x]
    exact (map_eq_one_iff e.symm e.symm.injective : e.symm (x : G ⧸ K) = 1 ↔ _)
  exact key

/-- Finite-group form of the main bound. -/
theorem minFac_le_card_of_finite {G ι : Type*} [Group G] [Finite G] [Fintype ι]
    {g : ι → G} {H : ι → Subgroup G} (hP : IsCosetPartition g H) (i : ι)
    [(H i).Normal] [IsCyclic (G ⧸ H i)] (htop : H i ≠ ⊤)
    (hmin : ∀ j, H j ≤ H i → H j = H i) [DecidablePred fun j => H j = H i] :
    (H i).index.minFac ≤ #{j | H j = H i} := by
  by_contra hlt
  push Not at hlt
  obtain ⟨χ, hχ⟩ := exists_char (H i)
  have hm : ∀ x, χ x ^ (H i).index = 1 := fun x => by
    rw [← map_pow, hχ]; exact (H i).pow_index_mem x
  have hcop : ∀ t, 1 ≤ t → t ≤ #{j | H j = H i} → t.Coprime (H i).index := by
    intro t h1 h2
    by_contra hc
    obtain ⟨p, hp, hpt, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    have := Nat.minFac_le_of_dvd hp.two_le hpm
    have := Nat.le_of_dvd h1 hpt
    omega
  have hsum : ∀ t, 1 ≤ t → t ≤ #{j | H j = H i} → ∑ j with H j = H i, χ (g j) ^ t = 0 := by
    intro t h1 h2
    have := sum_char_eq_zero hP htop hmin (χ ^ t) (fun x => by
      rw [MonoidHom.pow_apply, ← hχ]
      refine ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩
      have ho1 := orderOf_dvd_of_pow_eq_one h
      have ho2 := orderOf_dvd_of_pow_eq_one (hm x)
      exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (hcop t h1 h2) ho1 ho2))
    simpa using this
  have hempty := eq_empty_of_powerSums _ (fun j => χ (g j)) (by
    intro a ha b hb hab
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    have hab' : χ (g a) = χ (g b) := hab
    refine (hP (g b)).unique (y₁ := a) (y₂ := b) ?_ ?_
    · rw [mem_coset, ha, ← hχ, map_mul, ← hab', ← map_mul, inv_mul_cancel, map_one]
    · rw [mem_coset, inv_mul_cancel]; exact one_mem _) (fun j _ h => by
      have := map_mul χ (g j) (g j)⁻¹
      rw [h, zero_mul, mul_inv_cancel, map_one] at this
      exact one_ne_zero this) hsum
  have : i ∈ ({j | H j = H i} : Finset ι) := by simp
  rw [hempty] at this
  simp at this

/-- **Main bound, arbitrary (possibly infinite) group.**  In a finite coset partition by finite
index subgroups, if `H i` is a proper normal member with cyclic quotient that contains no strictly
smaller member, then `H i` itself occurs at least `p` times, `p` the least prime factor of
`[G : H i]`. -/
theorem minFac_le_card {G ι : Type*} [Group G] [Fintype ι]
    {g : ι → G} {H : ι → Subgroup G} [∀ i, (H i).FiniteIndex]
    (hP : IsCosetPartition g H) (i : ι)
    [(H i).Normal] [IsCyclic (G ⧸ H i)] (htop : H i ≠ ⊤)
    (hmin : ∀ j, H j ≤ H i → H j = H i) [DecidablePred fun j => H j = H i] :
    (H i).index.minFac ≤ #{j | H j = H i} := by
  classical
  let N : Subgroup G := (⨅ j, H j).normalCore
  have hN : ∀ j, N ≤ H j := fun j => (Subgroup.normalCore_le _).trans (iInf_le _ j)
  have hinf : (⨅ j, H j).FiniteIndex := Subgroup.finiteIndex_iInf fun j => inferInstance
  have hNf : N.FiniteIndex := Subgroup.finiteIndex_normalCore _
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hker : π.ker = N := QuotientGroup.ker_mk' N
  have hcm : ∀ j, ((H j).map π).comap π = H j := fun j =>
    Subgroup.comap_map_eq_self (by rw [hker]; exact hN j)
  have hinj : ∀ j k, (H j).map π ≤ (H k).map π → H j ≤ H k := fun j k h => by
    rw [← hcm j, ← hcm k]; exact Subgroup.comap_mono h
  have hinj' : ∀ j k, (H j).map π = (H k).map π ↔ H j = H k := fun j k =>
    ⟨fun h => le_antisymm (hinj _ _ h.le) (hinj _ _ h.ge), fun h => by rw [h]⟩
  have hmem : ∀ j x, π x ∈ (H j).map π ↔ x ∈ H j := fun j x => by
    conv_rhs => rw [← hcm j]
    exact Iff.rfl
  have hP' : IsCosetPartition (fun j => π (g j)) (fun j => (H j).map π) := by
    intro q
    obtain ⟨x, rfl⟩ := hπ q
    have : ∀ j, π x ∈ π (g j) • ((H j).map π : Set (G ⧸ N)) ↔ x ∈ g j • (H j : Set G) := by
      intro j
      rw [mem_coset, mem_coset, ← map_inv, ← map_mul, hmem]
    simpa only [this] using hP x
  have hnorm : ((H i).map π).Normal := Subgroup.Normal.map ‹_› π hπ
  have hcyc : IsCyclic ((G ⧸ N) ⧸ (H i).map π) := by
    let f : G ⧸ H i →* (G ⧸ N) ⧸ (H i).map π :=
      QuotientGroup.map (H i) ((H i).map π) π (Subgroup.le_comap_map _ _)
    refine isCyclic_of_surjective f fun y => ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := hπ q
    exact ⟨(x : G ⧸ H i), rfl⟩
  have hidx : ((H i).map π).index = (H i).index := by
    rw [← Subgroup.index_comap_of_surjective _ hπ, hcm]
  have := minFac_le_card_of_finite hP' i (fun h => htop (by
      rw [← hcm i]; simp only [h]; exact Subgroup.comap_top _))
    (fun j hj => (hinj' j i).2 (hmin j (hinj j i hj)))
  simp only [hidx, hinj'] at this
  convert this

/-- With at least two cosets, every subgroup in the partition is proper. -/
theorem ne_top_of_card {G ι : Type*} [Group G] [Fintype ι]
    {g : ι → G} {H : ι → Subgroup G} (hP : IsCosetPartition g H)
    (hk : 1 < Fintype.card ι) (i : ι) : H i ≠ ⊤ := by
  intro h
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hk i
  refine hj ((hP (g j)).unique (y₁ := j) (y₂ := i) ?_ ?_)
  · rw [mem_coset, inv_mul_cancel]; exact one_mem _
  · rw [mem_coset, h]; trivial

/-- If a subgroup of *largest index* is normal with cyclic quotient, then the largest index occurs
at least `p` times, `p` its least prime factor. -/
theorem minFac_le_card_maxIndex {G ι : Type*} [Group G] [Fintype ι]
    {g : ι → G} {H : ι → Subgroup G} [∀ i, (H i).FiniteIndex]
    (hP : IsCosetPartition g H) (hk : 1 < Fintype.card ι) (i : ι)
    [(H i).Normal] [IsCyclic (G ⧸ H i)] (hmax : ∀ j, (H j).index ≤ (H i).index) :
    (H i).index.minFac ≤ #{j | (H j).index = (H i).index} := by
  classical
  refine (minFac_le_card hP i (ne_top_of_card hP hk i) fun j hj => ?_).trans
    (Finset.card_le_card fun j hj => ?_)
  · by_contra hne
    exact absurd (Subgroup.index_strictAnti (lt_of_le_of_ne hj hne)) (hmax j).not_gt
  · simp only [mem_filter, mem_univ, true_and] at hj ⊢
    rw [hj]

/-- **Cyclic case, strong form** (Newman / Znám bound): the largest index occurs at least `p ≥ 2`
times, where `p` is its least prime factor. -/
theorem cyclic_largest_index {G ι : Type*} [Group G] [IsCyclic G] [Fintype ι]
    {g : ι → G} {H : ι → Subgroup G} [∀ i, (H i).FiniteIndex]
    (hP : IsCosetPartition g H) (hk : 1 < Fintype.card ι) (i : ι)
    (hmax : ∀ j, (H j).index ≤ (H i).index) :
    (H i).index.minFac.Prime ∧
      (H i).index.minFac ≤ #{j | (H j).index = (H i).index} := by
  have hn : (H i).Normal := ⟨fun n hn x => by
    letI := IsCyclic.commGroup (α := G)
    rwa [show x * n * x⁻¹ = n from mul_inv_cancel_comm x n]⟩
  have hc : IsCyclic (G ⧸ H i) := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective (H i))
  refine ⟨Nat.minFac_prime fun h => ne_top_of_card hP hk i (Subgroup.index_eq_one.1 h), ?_⟩
  exact minFac_le_card_maxIndex hP hk i hmax

/-- In a finite coset partition every subgroup automatically has finite index
(B. H. Neumann's lemma, from Mathlib). -/
theorem finiteIndex_of_partition {G ι : Type*} [Group G] [Fintype ι]
    {g : ι → G} {H : ι → Subgroup G} (hP : IsCosetPartition g H) (i : ι) :
    (H i).FiniteIndex := by
  classical
  by_contra hi
  have hcov : ⋃ j ∈ (Finset.univ : Finset ι), g j • (H j : Set G) = Set.univ := by
    ext x; simpa using (hP x).exists
  have hf := Subgroup.leftCoset_cover_filter_FiniteIndex hcov
  have hm : g i ∈ ⋃ j ∈ (Finset.univ : Finset ι).filter (fun j => (H j).FiniteIndex),
      g j • (H j : Set G) := by rw [hf]; trivial
  simp only [mem_filter, mem_univ, true_and, Set.mem_iUnion] at hm
  obtain ⟨j, hj, hx⟩ := hm
  have : j = i := (hP (g i)).unique hx ((mem_coset _ _ _).2 (by
    rw [inv_mul_cancel]; exact one_mem _))
  exact hi (this ▸ hj)

/-- **Herzog–Schönheim for cyclic groups** (finite or infinite): the indices in a coset partition
with more than one part are not pairwise distinct. -/
theorem herzogSchonheim_cyclic {G ι : Type*} [Group G] [IsCyclic G] [Fintype ι]
    (g : ι → G) (H : ι → Subgroup G)
    (hP : IsCosetPartition g H) (hk : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ (H i).index = (H j).index := by
  have := finiteIndex_of_partition hP
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => (H i).index
  obtain ⟨hp, hle⟩ := cyclic_largest_index hP hk i hi
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (hp.one_lt.trans_le hle)
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact ⟨a, b, hab, ha.trans hb.symm⟩

/-- **The case `ZMod n`**, additive notation, as in the task. -/
theorem herzogSchonheim_zmod {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]
    (a : ι → ZMod n) (H : ι → AddSubgroup (ZMod n))
    (hP : ∀ x : ZMod n, ∃! i, x ∈ a i +ᵥ (H i : Set (ZMod n)))
    (hk : 1 < Fintype.card ι) (i : ι) (hmax : ∀ j, (H j).index ≤ (H i).index) :
    (H i).index.minFac.Prime ∧
      (H i).index.minFac ≤ #{j | (H j).index = (H i).index} := by
  have hf : ∀ j, (AddSubgroup.toSubgroup (H j)).FiniteIndex := fun j =>
    inferInstance
  have := cyclic_largest_index (G := Multiplicative (ZMod n))
    (g := fun j => Multiplicative.ofAdd (a j)) (H := fun j => AddSubgroup.toSubgroup (H j))
    hP hk i (by intro j; exact hmax j)
  exact this

/-- **Mirsky–Newman–Davenport–Radó, with Newman's multiplicity bound**: if finitely many (more than
one) residue classes `a i (mod m i)`, `m i ≥ 1`, cover every integer exactly once, then the largest
modulus occurs at least `p` times, `p` its least prime factor. -/
theorem exactCover_int {ι : Type*} [Fintype ι] (a : ι → ℤ) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hP : ∀ x : ℤ, ∃! i, x ≡ a i [ZMOD m i]) (hk : 1 < Fintype.card ι) (i : ι)
    (hmax : ∀ j, m j ≤ m i) :
    (m i).minFac.Prime ∧ (m i).minFac ≤ #{j | m j = m i} := by
  let H : ι → Subgroup (Multiplicative ℤ) := fun j =>
    AddSubgroup.toSubgroup (AddSubgroup.zmultiples (m j : ℤ))
  have hidx : ∀ j, (H j).index = m j := fun j => by
    have : (AddSubgroup.zmultiples (m j : ℤ)).index = m j := by
      rw [Int.index_zmultiples]; simp
    exact this
  have hf : ∀ j, (H j).FiniteIndex := fun j => ⟨by rw [hidx]; exact (hm j).ne'⟩
  have hP' : IsCosetPartition (fun j => Multiplicative.ofAdd (a j)) H := by
    intro x
    have : ∀ j, x ∈ Multiplicative.ofAdd (a j) • (H j : Set (Multiplicative ℤ)) ↔
        x.toAdd ≡ a j [ZMOD m j] := by
      intro j
      rw [mem_coset]
      have h1 : (Multiplicative.ofAdd (a j))⁻¹ * x ∈ H j ↔
          -(a j) + x.toAdd ∈ AddSubgroup.zmultiples (m j : ℤ) := Iff.rfl
      rw [h1, Int.mem_zmultiples_iff, Int.modEq_comm, Int.modEq_iff_dvd, neg_add_eq_sub]
    simpa only [this] using hP x.toAdd
  have := cyclic_largest_index hP' hk i (by intro j; rw [hidx, hidx]; exact hmax j)
  simpa only [hidx] using this

/-- **Mirsky–Newman**: the moduli of an exact cover of `ℤ` are not pairwise distinct. -/
theorem mirskyNewman {ι : Type*} [Fintype ι] (a : ι → ℤ) (m : ι → ℕ) (hm : ∀ i, 1 < m i)
    (hP : ∀ x : ℤ, ∃! i, x ≡ a i [ZMOD m i]) : ¬ Function.Injective m := by
  intro hinj
  obtain ⟨i₀, hi₀, hu⟩ := hP 0
  have hk : 1 < Fintype.card ι := by
    obtain ⟨j, hj, -⟩ := hP (a i₀ + 1)
    refine Fintype.one_lt_card_iff.2 ⟨i₀, j, ?_⟩
    rintro rfl
    have hd := (Int.modEq_iff_dvd.1 hj)
    have hd' : ((m i₀ : ℕ) : ℤ) ∣ 1 := by
      have := (dvd_neg (a := ((m i₀ : ℕ) : ℤ))).2 hd
      simpa using this
    have := Int.le_of_dvd one_pos hd'
    have := hm i₀
    omega
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max m
  obtain ⟨hp, hle⟩ := exactCover_int a m (fun j => (Nat.zero_lt_one.trans (hm j))) hP hk i hi
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.1 (hp.one_lt.trans_le hle)
  simp only [mem_filter, mem_univ, true_and] at hb hc
  exact hbc (hinj (hb.trans hc.symm))

/-- Non-vacuity: `0 mod 2`, `1 mod 4`, `3 mod 4` is an exact cover. -/
theorem example_cover :
    ∀ x : ℤ, ∃! i : Fin 3, x ≡ (![0, 1, 3] : Fin 3 → ℤ) i [ZMOD ((![2, 4, 4] : Fin 3 → ℕ) i : ℕ)] := by
  intro x
  have h : x % 2 = 0 ∨ x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h
  · refine ⟨0, ?_, fun j hj => ?_⟩
    · simp [Int.ModEq]; omega
    · fin_cases j <;> simp [Int.ModEq] at hj ⊢ <;> omega
  · refine ⟨1, ?_, fun j hj => ?_⟩
    · simp [Int.ModEq]; omega
    · fin_cases j <;> simp [Int.ModEq] at hj ⊢ <;> omega
  · refine ⟨2, ?_, fun j hj => ?_⟩
    · simp [Int.ModEq]; omega
    · fin_cases j <;> simp [Int.ModEq] at hj ⊢ <;> omega

/-- The catalog wording omits "more than one coset"; read literally it is false for *every* group:
the one-part partition `G = 1 • ⊤` has (vacuously) pairwise distinct indices. -/
theorem trivial_partition (G : Type*) [Group G] :
    IsCosetPartition (fun _ : Unit => (1 : G)) (fun _ => (⊤ : Subgroup G)) ∧
      (∀ _ : Unit, (⊤ : Subgroup G).FiniteIndex) ∧
      Function.Injective fun _ : Unit => (⊤ : Subgroup G).index := by
  refine ⟨fun x => ⟨(), ?_, fun _ _ => rfl⟩, fun _ => inferInstance, fun _ _ _ => rfl⟩
  change x ∈ (1 : G) • ((⊤ : Subgroup G) : Set G)
  rw [mem_coset]; trivial

end HerzogSchonheim
