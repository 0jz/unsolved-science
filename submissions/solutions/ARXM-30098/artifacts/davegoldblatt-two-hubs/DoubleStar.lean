import Mathlib

/-! Exact two-hub boundary for the Euler Sombor index, Das--Bera Problem 2. -/

namespace EulerSomborTwoHubs

noncomputable def edgeWeight (x y : ℝ) := Real.sqrt (x^2 + x*y + y^2)
noncomputable def leafCost (x : ℝ) := (x-1) * edgeWeight x 1
noncomputable def score (x y : ℝ) := leafCost x + leafCost y + edgeWeight x y
private noncomputable def quad (x : ℝ) := (x-1)*(x+1/2)

/-- An error of at most 3/8 suffices to compare the two hub leaf contributions. -/
private lemma leaf_enclosure {x : ℝ} (hx : 1 ≤ x) :
    quad x ≤ leafCost x ∧ leafCost x ≤ quad x + 3/8 := by
  let h := edgeWeight x 1
  have hs : h^2 = x^2+x+1 := by
    dsimp [h, edgeWeight]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hp : 0 ≤ h := Real.sqrt_nonneg _
  have hi : 0 ≤ h-(x+1/2) := by nlinarith
  have he : (h-(x+1/2))*(h+(x+1/2)) = 3/4 := by nlinarith
  change (x-1)*(x+1/2) ≤ (x-1)*h ∧ (x-1)*h ≤ (x-1)*(x+1/2)+3/8
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · nlinarith [mul_nonneg hi (show 0 ≤ h+(x+1/2)-2*(x-1) by linarith)]

/-- Moving a unit outwards strictly increases the *whole* graph score. -/
theorem outward_transfer {x y : ℝ} (hy : 1 ≤ y) (hxy : y+1 ≤ x) :
    score x (y+1) < score (x+1) y := by
  have l₁ := (leaf_enclosure (x := x+1) (by linarith)).1
  have l₂ := (leaf_enclosure hy).1
  have u₁ := (leaf_enclosure (x := x) (by linarith)).2
  have u₂ := (leaf_enclosure (x := y+1) (by linarith)).2
  have hw : edgeWeight x (y+1) < edgeWeight (x+1) y := by
    change Real.sqrt (x^2+x*(y+1)+(y+1)^2) < Real.sqrt ((x+1)^2+(x+1)*y+y^2)
    have hx : 0 ≤ x := by linarith
    have hy₀ : 0 ≤ y := by linarith
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  unfold score
  dsimp [quad] at l₁ l₂ u₁ u₂
  linarith

/-- The smaller hub degree parameterizes every unordered feasible split. -/
noncomputable def profile (n j : ℕ) : ℝ := score ((n-j : ℕ) : ℝ) (j : ℝ)

theorem profile_strict {n s t : ℕ} (hs : 1 ≤ s) (hst : s < t) (ht : 2*t ≤ n) :
    profile n t < profile n s := by
  induction t with
  | zero => omega
  | succ t ih =>
    have eqn : n-t=(n-(t+1))+1 := by omega
    have hxy : t+1 ≤ n-(t+1) := by omega
    have step := outward_transfer (x := ((n-(t+1) : ℕ) : ℝ)) (y := (t : ℝ))
      (by exact_mod_cast (show 1 ≤ t by omega)) (by exact_mod_cast hxy)
    change score ((n-(t+1) : ℕ) : ℝ) ((t+1 : ℕ) : ℝ) < score ((n-s : ℕ) : ℝ) (s : ℝ)
    push_cast
    by_cases heq : s=t
    · subst s
      rw [eqn, Nat.cast_add, Nat.cast_one]
      exact step
    · apply step.trans
      have hprev := ih (by omega) (by omega)
      unfold profile at hprev
      rw [eqn, Nat.cast_add, Nat.cast_one] at hprev
      exact hprev

/-- Sharp bounds; the endpoint equalities include small orders where both coincide. -/
theorem sharp_bounds {n j : ℕ} (hj : 2 ≤ j) (hu : 2*j ≤ n) :
    profile n (n/2) ≤ profile n j ∧ profile n j ≤ profile n 2 ∧
      (profile n (n/2) = profile n j ↔ j = n/2) ∧
      (profile n j = profile n 2 ↔ j = 2) := by
  have small : ∀ h : j < n/2, profile n (n/2) < profile n j :=
    fun h => profile_strict (by omega) h (by omega)
  have big : ∀ h : 2 < j, profile n j < profile n 2 :=
    fun h => profile_strict (by omega) h hu
  have s₁ : profile n (n/2) ≤ profile n j := by
    by_cases he : j=n/2
    · rw [he]
    · exact (small (by omega)).le
  have s₂ : profile n j ≤ profile n 2 := by
    by_cases he : j=2
    · rw [he]
    · exact (big (by omega)).le
  refine ⟨s₁,s₂,⟨?_,fun he => by rw [he]⟩,⟨?_,fun he => by rw [he]⟩⟩
  · intro eq
    by_contra hn
    exact (small (by omega)).ne eq
  · intro eq
    by_contra hn
    exact (big (by omega)).ne eq

/-- A split with a hub of degree one is precisely the unattainable star endpoint. -/
theorem published_endpoint_strict {n : ℕ} (hn : 4 ≤ n) : profile n 2 < profile n 1 :=
  profile_strict (by decide) (by decide) (by omega)

/-- A degree-one vertex has no neighbor other than its specified neighbor. -/
private lemma unique_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {z x y : V} (h : G.degree z = 1)
    (hx : G.Adj z x) (hy : G.Adj z y) : x=y := by
  obtain ⟨w, _, hw⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h)
  exact (hw x hx).trans (hw y hy).symm

private lemma closed_under_reach {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) (P : V → Prop) (h₀ : P u)
    (closed : ∀ x y, P x → G.Adj x y → P y) : P v := by
  have hh := (G.reachable_iff_reflTransGen u v).mp h
  clear h
  induction hh with
  | refl => exact h₀
  | tail _ hadj ih => exact closed _ _ ih hadj

/-- Two nonleaf vertices in a connected graph are adjacent, and all other
vertices are attached to exactly one of them. -/
theorem two_hub_structure {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {u v : V} (huv : u ≠ v)
    (h : ∀ z, z ≠ u → z ≠ v → G.degree z = 1) :
    G.Adj u v ∧ ∀ z, z ≠ u → z ≠ v →
      (G.Adj z u ∧ ¬G.Adj z v) ∨ (G.Adj z v ∧ ¬G.Adj z u) := by
  constructor
  · by_contra hn
    have endpt := closed_under_reach (hc u v) (fun z => z=u ∨ G.Adj u z) (Or.inl rfl) (by
      intro x y hx hxy
      rcases hx with rfl | hx
      · exact Or.inr hxy
      · have hxv : x ≠ v := fun he => hn (he ▸ hx)
        exact Or.inl (unique_neighbor G (h x hx.ne.symm hxv) hxy hx.symm))
    exact endpt.elim (fun he => huv he.symm) hn
  · intro z hzu hzv
    have endpt := closed_under_reach (hc u z)
      (fun x => x=u ∨ x=v ∨ G.Adj x u ∨ G.Adj x v) (Or.inl rfl) (by
        intro x y hx hxy
        by_cases hxu : x=u
        · exact Or.inr (Or.inr (Or.inl (hxu ▸ hxy.symm)))
        by_cases hxv : x=v
        · exact Or.inr (Or.inr (Or.inr (hxv ▸ hxy.symm)))
        rcases hx with hh | hh | h₁ | h₂
        · exact (hxu hh).elim
        · exact (hxv hh).elim
        · exact Or.inl (unique_neighbor G (h x hxu hxv) hxy h₁)
        · exact Or.inr (Or.inl (unique_neighbor G (h x hxu hxv) hxy h₂)))
    rcases endpt with hh | hh | h₁ | h₂
    · exact (hzu hh).elim
    · exact (hzv hh).elim
    · exact Or.inl ⟨h₁,fun h₂ => huv (unique_neighbor G (h z hzu hzv) h₁ h₂)⟩
    · exact Or.inr ⟨h₂,fun h₁ => huv (unique_neighbor G (h z hzu hzv) h₁ h₂)⟩

private lemma weight_comm (x y : ℝ) : edgeWeight x y = edgeWeight y x := by
  unfold edgeWeight
  congr 1
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edgeValue (G : SimpleGraph V) [DecidableRel G.Adj] : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => edgeWeight (G.degree x) (G.degree y), fun _ _ => weight_comm _ _⟩

noncomputable def graphIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset, edgeValue G e

private lemma wing_sum (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hadj : G.Adj u v) (h : ∀ z, z ≠ u → z ≠ v → G.degree z = 1) :
    ∑ e ∈ G.incidenceFinset u, edgeValue G e =
      leafCost (G.degree u) + edgeWeight (G.degree u) (G.degree v) := by
  classical
  have hem : s(u,v) ∈ G.incidenceFinset u :=
    G.mem_incidenceFinset.mpr <| G.mk'_mem_incidenceSet_left_iff.mpr hadj
  rw [← Finset.sum_erase_add _ _ hem]
  have weights (e) (he : e ∈ (G.incidenceFinset u).erase s(u,v)) :
      edgeValue G e = edgeWeight (G.degree u) 1 := by
    obtain ⟨hne,hin⟩ := Finset.mem_erase.mp he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨ha, hu | hu⟩ := G.mk'_mem_incidenceSet_iff.mp (G.mem_incidenceFinset.mp hin)
      · subst x
        have hv : y ≠ v := fun he => hne (he ▸ rfl)
        simp [edgeValue, h y ha.ne.symm hv]
      · subst y
        have hv : x ≠ v := by
          rintro rfl
          exact hne (Sym2.eq_swap)
        simpa [edgeValue, h x ha.ne hv] using weight_comm 1 (G.degree u)
  rw [Finset.sum_congr rfl weights, Finset.sum_const, Finset.card_erase_of_mem hem,
    G.card_incidenceFinset_eq_degree]
  have hpos : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨v,(G.mem_neighborFinset _ _).mpr hadj⟩
  simp [leafCost, edgeValue, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ G.degree u)]

/-- Compute the unordered edge sum of any connected graph with the two specified hubs. -/
theorem graph_score (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) {u v : V}
    (huv : u ≠ v) (h : ∀ z, z ≠ u → z ≠ v → G.degree z = 1) :
    graphIndex G = score (G.degree u) (G.degree v) ∧
    Fintype.card V = G.degree u + G.degree v := by
  classical
  obtain ⟨hadj,hleaf⟩ := two_hub_structure G hc huv h
  have cover (x y) (hxy : G.Adj x y) : x=u ∨ x=v ∨ y=u ∨ y=v := by
    by_cases hxu : x=u
    · exact Or.inl hxu
    by_cases hxv : x=v
    · exact Or.inr (Or.inl hxv)
    obtain ⟨hx,_⟩ | ⟨hx,_⟩ := hleaf x hxu hxv
    · exact Or.inr (Or.inr (Or.inl (unique_neighbor G (h x hxu hxv) hxy hx)))
    · exact Or.inr (Or.inr (Or.inr (unique_neighbor G (h x hxu hxv) hxy hx)))
  have union : G.incidenceFinset u ∪ G.incidenceFinset v = G.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_union, G.mem_incidenceFinset, G.mk'_mem_incidenceSet_iff,
        G.mem_edgeFinset, G.mem_edgeSet]
      grind
  have inter : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u,v)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_inter, G.mem_incidenceFinset, G.mk'_mem_incidenceSet_iff,
        Finset.mem_singleton]
      grind [SimpleGraph.Adj.symm]
  constructor
  · have total := Finset.sum_union_inter (s₁ := G.incidenceFinset u) (s₂ := G.incidenceFinset v) (f := edgeValue G)
    rw [union, inter, Finset.sum_singleton, wing_sum G hadj h,
      wing_sum G hadj.symm (fun z hv hu => h z hu hv)] at total
    change graphIndex G + edgeWeight (G.degree u) (G.degree v) = _ at total
    rw [weight_comm (G.degree v) (G.degree u)] at total
    unfold score
    linarith
  · have univ : G.neighborFinset u ∪ G.neighborFinset v = Finset.univ := by
      ext z
      simp only [Finset.mem_union, G.mem_neighborFinset, Finset.mem_univ, iff_true]
      by_cases hu : z=u
      · exact Or.inr (hu ▸ hadj.symm)
      by_cases hv : z=v
      · exact Or.inl (hv ▸ hadj)
      obtain ⟨hu,_⟩ | ⟨hv,_⟩ := hleaf z hu hv
      · exact Or.inl hu.symm
      · exact Or.inr hv.symm
    have disj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      refine Finset.disjoint_left.mpr ?_
      intro z zu zv
      have hu := (G.mem_neighborFinset _ _).mp zu
      have hv := (G.mem_neighborFinset _ _).mp zv
      exact huv (unique_neighbor G (h z hu.ne.symm hv.ne.symm) hu.symm hv.symm)
    simpa [univ] using Finset.card_union_of_disjoint disj

/-- Bounds on the actual graph index under the paper's exact leaf-count convention. -/
theorem graph_extrema (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hn : 4 ≤ Fintype.card V)
    (hp : (Finset.univ.filter (fun z => G.degree z = 1)).card = Fintype.card V - 2) :
    ∃ j : ℕ, (∃ u v : V, u ≠ v ∧ (∀ z, G.degree z ≠ 1 ↔ z=u ∨ z=v) ∧
        j = min (G.degree u) (G.degree v)) ∧
      2 ≤ j ∧ 2*j ≤ Fintype.card V ∧ graphIndex G = profile (Fintype.card V) j ∧
      profile (Fintype.card V) (Fintype.card V / 2) ≤ graphIndex G ∧
      graphIndex G ≤ profile (Fintype.card V) 2 ∧
      (profile (Fintype.card V) (Fintype.card V / 2) = graphIndex G ↔ j = Fintype.card V / 2) ∧
      (graphIndex G = profile (Fintype.card V) 2 ↔ j = 2) := by
  classical
  have two : (Finset.univ.filter (fun z => G.degree z ≠ 1)).card = 2 := by
    have sum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun z => G.degree z=1)
    rw [hp, Finset.card_univ] at sum
    change Fintype.card V - 2 + (Finset.univ.filter (fun z => G.degree z ≠ 1)).card = Fintype.card V at sum
    omega
  obtain ⟨u,v,huv,hset⟩ := Finset.card_eq_two.mp two
  have extra (z) : G.degree z ≠ 1 ↔ z=u ∨ z=v := by
    have hh := (Finset.ext_iff.mp hset) z
    simpa using hh
  have both (x y : V) (hxy : x ≠ y) (hs : G.degree y ≤ G.degree x)
      (hnl : G.degree y ≠ 1) (h : ∀ z, z ≠ x → z ≠ y → G.degree z = 1) :
      2 ≤ G.degree y ∧ 2*G.degree y ≤ Fintype.card V ∧
        graphIndex G = profile (Fintype.card V) (G.degree y) := by
    obtain ⟨hv,card⟩ := graph_score G hc hxy h
    have hy : 0 < G.degree y := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨x,(G.mem_neighborFinset ..).mpr (two_hub_structure G hc hxy h).1.symm⟩
    refine ⟨by omega, by omega, ?_⟩
    simpa [profile,card] using hv
  have h (z) (a : z ≠ u) (b : z ≠ v) : G.degree z = 1 := by
    by_contra hh
    exact ((extra z).mp hh).elim a b
  let j := min (G.degree u) (G.degree v)
  have hj : 2 ≤ j ∧ 2*j ≤ Fintype.card V ∧ graphIndex G = profile (Fintype.card V) j := by
    rcases le_total (G.degree v) (G.degree u) with ord | ord
    · simpa only [j, min_eq_right ord] using both u v huv ord ((extra v).mpr (Or.inr rfl)) h
    · simpa only [j, min_eq_left ord] using
        both v u huv.symm ord ((extra u).mpr (Or.inl rfl)) (fun z b a => h z a b)
  obtain ⟨lo,hi,value⟩ := hj
  exact ⟨j,⟨u,v,huv,extra,rfl⟩,lo,hi,value,by simpa only [value] using sharp_bounds lo hi⟩

end EulerSomborTwoHubs
