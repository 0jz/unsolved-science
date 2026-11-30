import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Complete Resolution of the Fixed-Priority Open Problems in Bini (2024) (`ARXC-30144`)

Enrico Bini, *Optimizing over FP/EDF Execution Times: Known Results and Open Problems*,
arXiv:2410.14381v2 (2024), reviews exact linear-constraint characterizations of Fixed-Priority (FP)
and Earliest-Deadline-First (EDF) schedulability with unspecified execution times `C ∈ ℝ_{\ge 0}^n`,
and poses open problems in Section III-A ("Fixed Priority — Open problems", and Section V):

1. **Non-DM priorities (Section III-A, §1):**
   Under constrained deadlines `0 < D_i ≤ T_i`, Lehoczky et al. (1989) proved that a periodic/sporadic
   task set `𝓣 = {τ_1, …, τ_n}` (indexed by decreasing priority) is FP-schedulable if and only if
   `∀ i, ∃ t ∈ [0, D_i], C_i + ∑_{ℓ < i} ⌈t / T_ℓ⌉ C_ℓ ≤ t` (Theorem 1 / Eq. (2)–(3)), and Manabe–Aoyagi
   (1998) and Bini–Buttazzo (2004) reduced the candidate instants for Rate-Monotonic (RM) / Deadline-Monotonic
   (DM) priorities to `𝒫_{i-1}(D_i)` (Eq. (7)–(8)):
   `𝒫_0(t) = {t}`, `𝒫_k(t) = 𝒫_{k-1}(⌊t / T_k⌋ T_k) ∪ 𝒫_{k-1}(t)`.
   Bini asks: *"Is a construction similar to the one of (8) applicable to generic non-DM/RM priorities?
   In some preliminary experiments [Yao 2009], it was shown a counter-example of a non-DM tasks' set
   with a schedulability point not in the set of (8). However, this investigation was not continued
   any further and the counter-example is lost."*

   **Complete Resolution:**
   - **Whole-system exactness for arbitrary priority orderings (`fpSchedulable_iff_reducedPoints`):**
     Not only is a similar construction applicable — **Equation (7) itself, completely unmodified**, is
     necessary and sufficient for whole-system FP schedulability over all `C ∈ ℝ_{\ge 0}^n`, all
     real periods `T_i > 0`, and all constrained deadlines `0 < D_i ≤ T_i`, under **any** fixed-priority
     assignment (requiring neither RM `T_1 ≤ … ≤ T_n` nor DM `D_1 ≤ … ≤ D_n`). In the conjunction
     across all tasks `i`, schedulability of each higher-priority task `τ_k` (`k < i`) with `C_k > 0`
     provides `s_k ∈ (0, T_k]` with `W_k(s_k) ≤ s_k`, which replaces the RM period-ordering step and
     forces the supremum feasible instant `t* = sup {t ∈ (0, D_i] | W_i(t) ≤ t}` into `𝒫_{i-1}(D_i)`.
   - **Per-task failure and reconstruction of Yao's lost counterexample
     (`perTask_reducedPoints_false_nonRM`, `arbitraryDeadline_wholeSystem_reducedPoints_false`):**
     When a single task `τ_i` is tested in isolation (as Theorem 2 of Bini–Buttazzo 2004 states), or
     when a higher-priority task has an unconstrained deadline `D_k > T_k`, `𝒫_{i-1}(D_i)` is **not**
     necessary: for `n = 3`, `T = (11, 5, 18)`, `C = (5, 2, 1)` (with DM constrained deadlines
     `D = (2, 4, 18)` for single-task `τ_3`, or whole-system schedulable arbitrary deadlines
     `D = (11, 7, 18)`), `τ_3` is schedulable at `t = 10 = 2 T_2 ∈ [0, 18]` (`5 + 4 + 1 = 10 ≤ 10`),
     whereas `𝒫_2(18) = {11, 15, 18}` fails at every point (`12 > 11`, `17 > 15`, `19 > 18`).

2. **Tightness of the points (Section III-A, §2 & Section V):**
   Bini asks whether `𝒫_{i-1}(D_i)` *"can be further reduced: without exploiting information on the
   execution times, and keeping the set as necessary and sufficient condition"*, noting in Section V
   that *"in the general case of periods not dividing each other, it is unknown if the same
   simplification is possible."*

   **Complete Resolution:**
   - **Strict reducibility for pairwise-coprime RM periods (`reducedPoints_not_tight_coprime_RM`):**
     Yes — `𝒫_{i-1}(D_i)` is **not** minimal even when all periods are strictly Rate-Monotonic and
     **pairwise coprime** (no period divides another). For `T = D = (3, 5, 7)`, `𝒫_2(7) = {3, 5, 6, 7}`
     has cardinality `4`, yet the proper `3`-point subset `{5, 6, 7} ⊂ 𝒫_2(7)` is necessary and
     sufficient over **all** `C ∈ ℝ_{\ge 0}^3` (both for `τ_3` alone and for whole-system RM
     schedulability), because `C_1 + C_2 + C_3 ≤ 3 ⟹ 2 C_1 + 2 C_2 + C_3 ≤ 6` (`t = 6`).
   - **Minimality (irredundancy) of `{5, 6, 7}` (`coprime_RM_three_point_set_minimal`):**
     No proper subset of `{5, 6, 7}` remains necessary and sufficient, even restricted to strictly
     positive whole-system RM-schedulable execution times `C ∈ ℝ_{> 0}^3`.
   - **General execution-time-independent pruning criterion (`subset_iff_of_convex_dominance`,
     `prune_dominated_point`):**
     Any candidate set `Q ⊆ S` whose normalized workload vectors `(1/q) k_i(q)` convexly dominate
     `(1/t) k_i(t)` for every positive `t ∈ S` (and in particular whenever a single `q ∈ Q` satisfies
     `t ≤ q` and `∀ ℓ < i, ⌈q / T_ℓ⌉ / q ≤ ⌈t / T_ℓ⌉ / t`) preserves exact equivalence over all
     `C ∈ ℝ_{\ge 0}^n` without using any information on `C`.
-/

noncomputable section

namespace FpSchedulability

open scoped BigOperators

/-! ## 1. System Model and Exact Fixed-Priority Formulation (Bini 2024, Sections II–III) -/

/-- Level-`i` cumulative workload `k_i(t) · C = C_i + ∑_{ℓ < i} ⌈t / T_ℓ⌉ C_ℓ`
from Equations (2)–(4) of Bini (2024), over real-valued parameters. -/
def kDotC {n : ℕ} (T C : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  C i + ∑ l ∈ Finset.univ.filter (· < i), (⌈t / T l⌉ : ℝ) * C l

/-- Exact FP schedulability condition for task `i` (Theorem 1 / Eq. (2)–(3) of Bini 2024):
`∃ t ∈ [0, D_i], k_i(t) · C ≤ t`. -/
def TaskSchedulable {n : ℕ} (T D C : Fin n → ℝ) (i : Fin n) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) (D i), kDotC T C i t ≤ t

/-- Exact whole-system FP schedulability condition (Theorem 1 / Eq. (3) of Bini 2024):
every task `i` satisfies `TaskSchedulable T D C i`. -/
def FPSchedulable {n : ℕ} (T D C : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, TaskSchedulable T D C i

/-- Recursive reduced schedulability point operator `𝒫_k(t)` from Equation (8) of Bini (2024):
- `𝒫_0(t) = {t}`
- `𝒫_{k+1}(t) = 𝒫_k(⌊t / T_k⌋ T_k) ∪ 𝒫_k(t)` (0-indexed periods `T : ℕ → ℝ`). -/
def schedPoints (T : ℕ → ℝ) : ℕ → ℝ → Finset ℝ
  | 0, t => {t}
  | k + 1, t => schedPoints T k ((⌊t / T k⌋ : ℝ) * T k) ∪ schedPoints T k t

/-- Period lookup extending `T : Fin n → ℝ` to `ℕ → ℝ`. -/
def periodAt {n : ℕ} (T : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then T ⟨k, h⟩ else 1

/-- Reduced schedulability point set `𝒫_{i-1}(D_i)` for task `i : Fin n` (Eq. (7)–(8) of Bini 2024). -/
def reducedPoints {n : ℕ} (T D : Fin n → ℝ) (i : Fin n) : Finset ℝ :=
  schedPoints (periodAt T) i.val (D i)

/-- Lehoczky's discrete candidate set `𝒮_i = {j T_ℓ : ℓ < i, j T_ℓ ≤ D_i} ∪ {D_i}`
from Equation (6) (and Figure 1, with `0 ∈ ℕ`) of Bini (2024). -/
def lehoczkySet {n : ℕ} (T D : Fin n → ℝ) (i : Fin n) : Finset ℝ :=
  insert (D i)
    ((Finset.univ.filter (· < i)).biUnion fun l =>
      (Finset.range (⌊D i / T l⌋₊ + 1)).image (fun j : ℕ => (j : ℝ) * T l))

/-! ## 2. Basic Properties of `kDotC` and `schedPoints` -/

lemma periodAt_eq {n : ℕ} (T : Fin n → ℝ) (i : Fin n) :
    periodAt T i.val = T i := by
  simp [periodAt, i.isLt]

lemma kDotC_zero {n : ℕ} (T C : Fin n → ℝ) (i : Fin n) :
    kDotC T C i 0 = C i := by
  simp [kDotC]

lemma self_mem_schedPoints (P : ℕ → ℝ) : ∀ (k : ℕ) (b : ℝ), b ∈ schedPoints P k b
  | 0, b => by simp [schedPoints]
  | k + 1, b => Finset.mem_union_right _ (self_mem_schedPoints P k b)

lemma zero_mem_schedPoints_zero (P : ℕ → ℝ) : ∀ k : ℕ, (0 : ℝ) ∈ schedPoints P k 0
  | 0 => by simp [schedPoints]
  | k + 1 => by
      simp only [schedPoints, zero_div, Int.floor_zero, Int.cast_zero, zero_mul]
      exact Finset.mem_union_right _ (zero_mem_schedPoints_zero P k)

lemma floor_mul_mem_schedPoints (P : ℕ → ℝ) :
    ∀ {k m : ℕ} (_ : m < k) (b : ℝ), ((⌊b / P m⌋ : ℝ) * P m) ∈ schedPoints P k b
  | 0, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, hm, b => by
      simp only [schedPoints, Finset.mem_union]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact Or.inr (floor_mul_mem_schedPoints P hlt b)
      · subst heq
        exact Or.inl (self_mem_schedPoints P m _)

lemma schedPoints_subset_Icc {P : ℕ → ℝ} :
    ∀ {k : ℕ} {b : ℝ}, (∀ m < k, 0 < P m) → 0 ≤ b →
      ∀ t ∈ schedPoints P k b, t ∈ Set.Icc (0 : ℝ) b
  | 0, b, _, hb, t, ht => by
      simp only [schedPoints, Finset.mem_singleton] at ht
      subst ht
      exact ⟨hb, le_rfl⟩
  | k + 1, b, hP, hb, t, ht => by
      simp only [schedPoints, Finset.mem_union] at ht
      have hPk : 0 < P k := hP k (Nat.lt_succ_self k)
      have hP' : ∀ m < k, 0 < P m := fun m hm => hP m (Nat.lt_succ_of_lt hm)
      rcases ht with hleft | hright
      · have hq0 : 0 ≤ (⌊b / P k⌋ : ℝ) * P k := by
          have hf : (0 : ℤ) ≤ ⌊b / P k⌋ := Int.floor_nonneg.mpr (div_nonneg hb hPk.le)
          exact mul_nonneg (by exact_mod_cast hf) hPk.le
        have hqb : (⌊b / P k⌋ : ℝ) * P k ≤ b := by
          have hf : (⌊b / P k⌋ : ℝ) ≤ b / P k := Int.floor_le (b / P k)
          calc (⌊b / P k⌋ : ℝ) * P k ≤ (b / P k) * P k :=
                mul_le_mul_of_nonneg_right hf hPk.le
            _ = b := div_mul_cancel₀ b hPk.ne'
        have hsub := schedPoints_subset_Icc hP' hq0 t hleft
        exact ⟨hsub.1, hsub.2.trans hqb⟩
      · exact schedPoints_subset_Icc hP' hb t hright

lemma ceil_add_sub_ceil_le {x y T : ℝ} (hT : 0 < T) :
    (⌈(x + y) / T⌉ : ℝ) - (⌈x / T⌉ : ℝ) ≤ (⌈y / T⌉ : ℝ) := by
  have hdiv : (x + y) / T = x / T + y / T := add_div x y T
  rw [hdiv]
  have hceil : ⌈x / T + y / T⌉ ≤ ⌈x / T⌉ + ⌈y / T⌉ := Int.ceil_add_le (x / T) (y / T)
  have hcast : (⌈x / T + y / T⌉ : ℝ) ≤ (⌈x / T⌉ : ℝ) + (⌈y / T⌉ : ℝ) := by
    exact_mod_cast hceil
  linarith

lemma ceil_div_eq_one_of_Ioc {s T : ℝ} (hT : 0 < T) (hs0 : 0 < s) (hsT : s ≤ T) :
    (⌈s / T⌉ : ℤ) = 1 := by
  apply le_antisymm
  · exact Int.ceil_le.mpr (by rw [Int.cast_one]; exact (div_le_one hT).mpr hsT)
  · have hpos : (0 : ℝ) < s / T := div_pos hs0 hT
    have hlt : (0 : ℤ) < ⌈s / T⌉ := Int.ceil_pos.mpr hpos
    omega

/-! ## 3. Resolution of Open Problem 1: Universal Non-DM Exactness & Lost Counterexample -/

/-- Supremum witness lemma: if `{t ∈ (0, D_i] | k_i(t) · C ≤ t}` is nonempty, its supremum `t*`
itself satisfies `t* ∈ (0, D_i]`, `k_i(t*) · C ≤ t*`, and `u < k_i(u) · C` for all `u ∈ (t*, D_i]`. -/
lemma exists_max_feasible_point {n : ℕ} {T D C : Fin n → ℝ}
    (hT : ∀ j, 0 < T j) (i : Fin n)
    (hne : ∃ t ∈ Set.Ioc (0 : ℝ) (D i), kDotC T C i t ≤ t) :
    ∃ tstar ∈ Set.Ioc (0 : ℝ) (D i),
      kDotC T C i tstar ≤ tstar ∧
      ∀ u, tstar < u → u ≤ D i → u < kDotC T C i u := by
  let A : Set ℝ := {t | t ∈ Set.Ioc (0 : ℝ) (D i) ∧ kDotC T C i t ≤ t}
  rcases hne with ⟨t₀, ht₀Ioc, ht₀le⟩
  have hAne : A.Nonempty := ⟨t₀, ht₀Ioc, ht₀le⟩
  have hAbdd : BddAbove A := ⟨D i, fun t ht => ht.1.2⟩
  let tstar := sSup A
  have ht₀_le_tstar : t₀ ≤ tstar := le_csSup hAbdd ⟨ht₀Ioc, ht₀le⟩
  have htstar_pos : 0 < tstar := lt_of_lt_of_le ht₀Ioc.1 ht₀_le_tstar
  have htstar_le : tstar ≤ D i := csSup_le hAne (fun t ht => ht.1.2)
  -- Construct strict lower threshold `L < tstar` above `(⌈tstar / T l⌉ - 1) * T l` for all `l < i`
  let S : Finset (Fin n) := Finset.univ.filter (· < i)
  let B : Finset ℝ := insert 0 (S.image fun l => ((⌈tstar / T l⌉ : ℝ) - 1) * T l)
  have hBne : B.Nonempty := Finset.insert_nonempty 0 _
  let L : ℝ := B.max' hBne
  have hL_lt : L < tstar := by
    rw [Finset.max'_lt_iff B hBne]
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨l, _, rfl⟩
    · exact htstar_pos
    · have hTl : 0 < T l := hT l
      have hsub : ((⌈tstar / T l⌉ : ℝ) - 1) < tstar / T l := by
        by_contra hle
        push_neg at hle
        have h1 : ⌈tstar / T l⌉ ≤ ⌈tstar / T l⌉ - 1 := by
          apply Int.ceil_le.mpr
          simpa [Int.cast_sub, Int.cast_one] using hle
        omega
      calc ((⌈tstar / T l⌉ : ℝ) - 1) * T l < (tstar / T l) * T l :=
            mul_lt_mul_of_pos_right hsub hTl
        _ = tstar := div_mul_cancel₀ tstar hTl.ne'
  obtain ⟨t₁, ht₁A, hLt₁⟩ := exists_lt_of_lt_csSup hAne hL_lt
  have ht₁_le_tstar : t₁ ≤ tstar := le_csSup hAbdd ht₁A
  have hk_eq : kDotC T C i tstar = kDotC T C i t₁ := by
    simp only [kDotC]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hTl : 0 < T l := hT l
    have hmemB : ((⌈tstar / T l⌉ : ℝ) - 1) * T l ∈ B :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl)
    have hlow_mul : ((⌈tstar / T l⌉ : ℝ) - 1) * T l < t₁ :=
      lt_of_le_of_lt (Finset.le_max' B _ hmemB) hLt₁
    have hlow : ((⌈tstar / T l⌉ : ℝ) - 1) < t₁ / T l := by
      rwa [← lt_div_iff₀ hTl] at hlow_mul
    have hupp : t₁ / T l ≤ (⌈tstar / T l⌉ : ℝ) :=
      (div_le_div_of_nonneg_right ht₁_le_tstar hTl.le).trans (Int.le_ceil (tstar / T l))
    have hceil_eq : ⌈t₁ / T l⌉ = ⌈tstar / T l⌉ := by
      apply le_antisymm
      · exact Int.ceil_le.mpr hupp
      · have hgt : (⌈tstar / T l⌉ - 1 : ℤ) < ⌈t₁ / T l⌉ := by
          by_contra hnot
          push_neg at hnot
          have hleR : (⌈t₁ / T l⌉ : ℝ) ≤ ((⌈tstar / T l⌉ : ℝ) - 1) := by
            have := (Int.cast_le (R := ℝ)).mpr hnot
            simpa [Int.cast_sub, Int.cast_one] using this
          linarith [Int.le_ceil (t₁ / T l)]
        omega
    rw [hceil_eq]
  refine ⟨tstar, ⟨htstar_pos, htstar_le⟩, ?_, ?_⟩
  · linarith [ht₁A.2, ht₁_le_tstar, hk_eq]
  · intro u hut huD
    by_contra hle
    push_neg at hle
    have huA : u ∈ A := ⟨⟨lt_trans htstar_pos hut, huD⟩, hle⟩
    linarith [le_csSup hAbdd huA]

/-- Downward induction core: if `t*` satisfies the strict overload invariant up to level `k`
on `(t*, b]`, and every higher-priority task `m < k` with `C_m > 0` admits a constrained-deadline
witness `s_m ∈ (0, T_m]`, then `t* ∈ schedPoints (periodAt T) k b`. -/
lemma tstar_mem_schedPoints_of_overload {n : ℕ} {T C : Fin n → ℝ}
    (hT : ∀ j, 0 < T j) (hC : ∀ j, 0 ≤ C j) :
    ∀ (k : ℕ) (hk : k ≤ n) {tstar b : ℝ},
      0 < tstar → tstar ≤ b →
      (∀ (m : ℕ) (hm : m < k), 0 < C ⟨m, lt_of_lt_of_le hm hk⟩ →
        ∃ s ∈ Set.Ioc (0 : ℝ) (T ⟨m, lt_of_lt_of_le hm hk⟩),
          kDotC T C ⟨m, lt_of_lt_of_le hm hk⟩ s ≤ s) →
      (∀ u, tstar < u → u ≤ b →
        u - tstar < ∑ l ∈ (Finset.range k).attach,
          ((⌈u / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩⌉ : ℝ) -
           (⌈tstar / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩⌉ : ℝ)) *
            C ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩) →
      tstar ∈ schedPoints (periodAt T) k b
  | 0, _, tstar, b, _, htb, _, hover => by
      simp only [schedPoints, Finset.mem_singleton]
      by_contra hne
      have hlt : tstar < b := lt_of_le_of_ne htb hne
      have h0 := hover b hlt le_rfl
      simp at h0
      linarith
  | k + 1, hk, tstar, b, htpos, htb, hsched, hover => by
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      have hk_le : k ≤ n := le_of_lt hk_lt
      let tk : Fin n := ⟨k, hk_lt⟩
      have hTk : 0 < T tk := hT tk
      have hper : periodAt T k = T tk := periodAt_eq T tk
      simp only [schedPoints, hper, Finset.mem_union]
      have hsched' : ∀ (m : ℕ) (hm : m < k), 0 < C ⟨m, lt_of_lt_of_le hm hk_le⟩ →
          ∃ s ∈ Set.Ioc (0 : ℝ) (T ⟨m, lt_of_lt_of_le hm hk_le⟩),
            kDotC T C ⟨m, lt_of_lt_of_le hm hk_le⟩ s ≤ s :=
        fun m hm hCm => hsched m (Nat.lt_succ_of_lt hm) hCm
      -- Helper splitting the range(k+1) attach sum into range(k) + k-th term
      have split_sum : ∀ u : ℝ,
          (∑ l ∈ (Finset.range (k + 1)).attach,
            ((⌈u / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩⌉ : ℝ) -
             (⌈tstar / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩⌉ : ℝ)) *
              C ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩) =
          (∑ l ∈ (Finset.range k).attach,
            ((⌈u / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩⌉ : ℝ) -
             (⌈tstar / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩⌉ : ℝ)) *
              C ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩) +
          ((⌈u / T tk⌉ : ℝ) - (⌈tstar / T tk⌉ : ℝ)) * C tk := by
        intro u
        let f : ℕ → ℝ := fun m =>
          if hm : m < n then
            ((⌈u / T ⟨m, hm⟩⌉ : ℝ) - (⌈tstar / T ⟨m, hm⟩⌉ : ℝ)) * C ⟨m, hm⟩
          else 0
        have h1 : (∑ l ∈ (Finset.range (k + 1)).attach,
            ((⌈u / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩⌉ : ℝ) -
             (⌈tstar / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩⌉ : ℝ)) *
              C ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩) =
            ∑ m ∈ Finset.range (k + 1), f m := by
          rw [← Finset.sum_attach (Finset.range (k + 1)) f]
          apply Finset.sum_congr rfl
          intro l _
          simp [f, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk]
        have h2 : (∑ l ∈ (Finset.range k).attach,
            ((⌈u / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩⌉ : ℝ) -
             (⌈tstar / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩⌉ : ℝ)) *
              C ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩) =
            ∑ m ∈ Finset.range k, f m := by
          rw [← Finset.sum_attach (Finset.range k) f]
          apply Finset.sum_congr rfl
          intro l _
          simp [f, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le]
        rw [h1, h2, Finset.sum_range_succ]
        simp [f, hk_lt, tk]
      -- If `C tk = 0`, the k-th term vanishes identically; keep `b` (right branch).
      rcases eq_or_lt_of_le (hC tk) with hCk0 | hCk_pos
      · right
        apply tstar_mem_schedPoints_of_overload hT hC k hk_le htpos htb hsched'
        intro u hut hub
        have hov := hover u hut hub
        rw [split_sum u, ← hCk0, mul_zero, add_zero] at hov
        exact hov
      · -- Now `0 < C tk`. Compare `tstar` with `q = ⌊b / T tk⌋ * T tk`.
        let m : ℤ := ⌊b / T tk⌋
        let q : ℝ := (m : ℝ) * T tk
        rcases lt_or_ge q tstar with hqt | htq
        · -- Case A: `q < tstar ≤ b`: ceiling `⌈· / T tk⌉` is constant `m + 1` on `[tstar, b]`
          right
          apply tstar_mem_schedPoints_of_overload hT hC k hk_le htpos htb hsched'
          intro u hut hub
          have hov := hover u hut hub
          rw [split_sum u] at hov
          have hceil_t : ⌈tstar / T tk⌉ = m + 1 := by
            apply le_antisymm
            · apply Int.ceil_le.mpr
              have hlt1 : b / T tk < (m : ℝ) + 1 := Int.lt_floor_add_one (b / T tk)
              have hle1 : tstar / T tk ≤ b / T tk := div_le_div_of_nonneg_right htb hTk.le
              push_cast
              linarith
            · have hgt : (m : ℝ) < tstar / T tk := (lt_div_iff₀ hTk).mpr hqt
              have hgtZ : m < ⌈tstar / T tk⌉ := by
                by_contra hnot
                push_neg at hnot
                have hleR : (⌈tstar / T tk⌉ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnot
                linarith [Int.le_ceil (tstar / T tk)]
              omega
          have hceil_u : ⌈u / T tk⌉ = m + 1 := by
            apply le_antisymm
            · apply Int.ceil_le.mpr
              have hlt1 : b / T tk < (m : ℝ) + 1 := Int.lt_floor_add_one (b / T tk)
              have hle1 : u / T tk ≤ b / T tk := div_le_div_of_nonneg_right hub hTk.le
              push_cast
              linarith
            · have hgt : (m : ℝ) < u / T tk := (lt_div_iff₀ hTk).mpr (lt_trans hqt hut)
              have hgtZ : m < ⌈u / T tk⌉ := by
                by_contra hnot
                push_neg at hnot
                have hleR : (⌈u / T tk⌉ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnot
                linarith [Int.le_ceil (u / T tk)]
              omega
          rw [hceil_t, hceil_u, sub_self, zero_mul, add_zero] at hov
          exact hov
        · -- Case B: `tstar ≤ q`: first prove `q - T tk < tstar` using `τ_k`'s schedulability!
          left
          have hgt_prev : q - T tk < tstar := by
            by_contra hle_prev
            push_neg at hle_prev
            obtain ⟨s, ⟨hs0, hsT⟩, hsk⟩ := hsched k (Nat.lt_succ_self k) hCk_pos
            have hu_gt : tstar < tstar + s := by linarith
            have hqb : q ≤ b := by
              have hf : (m : ℝ) ≤ b / T tk := Int.floor_le (b / T tk)
              calc q = (m : ℝ) * T tk := rfl
                _ ≤ (b / T tk) * T tk := mul_le_mul_of_nonneg_right hf hTk.le
                _ = b := div_mul_cancel₀ b hTk.ne'
            have hu_le : tstar + s ≤ b := by linarith
            have hov := hover (tstar + s) hu_gt hu_le
            rw [split_sum (tstar + s)] at hov
            -- Bound the k-th term by `1 * C tk = C tk`
            have hceil_s_tk : (⌈s / T tk⌉ : ℝ) = 1 := by
              exact_mod_cast ceil_div_eq_one_of_Ioc hTk hs0 hsT
            have hterm_k :
                ((⌈(tstar + s) / T tk⌉ : ℝ) - (⌈tstar / T tk⌉ : ℝ)) * C tk ≤ C tk := by
              have hsub := ceil_add_sub_ceil_le (x := tstar) (y := s) hTk
              rw [hceil_s_tk] at hsub
              nlinarith [hCk_pos]
            -- Bound the sum over `l < k` by `∑_{l < tk} ⌈s / T l⌉ * C l`
            have hsum_le :
                (∑ l ∈ (Finset.range k).attach,
                  ((⌈(tstar + s) / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩⌉ : ℝ) -
                   (⌈tstar / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩⌉ : ℝ)) *
                    C ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩) ≤
                ∑ j ∈ Finset.univ.filter (· < tk), (⌈s / T j⌉ : ℝ) * C j := by
              have hle_each :
                  (∑ l ∈ (Finset.range k).attach,
                    ((⌈(tstar + s) / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩⌉ : ℝ) -
                     (⌈tstar / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩⌉ : ℝ)) *
                      C ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩) ≤
                  ∑ l ∈ (Finset.range k).attach,
                    (⌈s / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩⌉ : ℝ) *
                      C ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩ := by
                apply Finset.sum_le_sum
                intro l _
                let fl : Fin n := ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩
                exact mul_le_mul_of_nonneg_right (ceil_add_sub_ceil_le (hT fl)) (hC fl)
              refine hle_each.trans (le_of_eq ?_)
              apply Finset.sum_bij (fun l _ => (⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk_le⟩ : Fin n))
              · intro l _
                simp [tk, Fin.ext_iff, Finset.mem_range.mp l.2]
              · intro l₁ _ l₂ _ heq
                ext
                exact congrArg Fin.val heq
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, tk, Fin.lt_def] at hj
                exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, Finset.mem_attach _ _, by ext; rfl⟩
              · intro l _
                rfl
            have htot : C tk + ∑ j ∈ Finset.univ.filter (· < tk), (⌈s / T j⌉ : ℝ) * C j ≤ s := hsk
            linarith
          -- Now `q - T tk < tstar ≤ q`, so `⌈· / T tk⌉ = m` is constant on `[tstar, q]`!
          apply tstar_mem_schedPoints_of_overload hT hC k hk_le htpos htq hsched'
          intro u hut huq
          have hqb : q ≤ b := by
            have hf : (m : ℝ) ≤ b / T tk := Int.floor_le (b / T tk)
            calc q = (m : ℝ) * T tk := rfl
              _ ≤ (b / T tk) * T tk := mul_le_mul_of_nonneg_right hf hTk.le
              _ = b := div_mul_cancel₀ b hTk.ne'
          have hov := hover u hut (huq.trans hqb)
          rw [split_sum u] at hov
          have hceil_t : ⌈tstar / T tk⌉ = m := by
            apply le_antisymm
            · exact Int.ceil_le.mpr ((div_le_iff₀ hTk).mpr htq)
            · have hgt : ((m : ℝ) - 1) < tstar / T tk := by
                rw [lt_div_iff₀ hTk]
                linarith
              have hgtZ : m - 1 < ⌈tstar / T tk⌉ := by
                by_contra hnot
                push_neg at hnot
                have hleR : (⌈tstar / T tk⌉ : ℝ) ≤ (m : ℝ) - 1 := by
                  have := (Int.cast_le (R := ℝ)).mpr hnot
                  simpa [Int.cast_sub, Int.cast_one] using this
                linarith [Int.le_ceil (tstar / T tk)]
              omega
          have hceil_u : ⌈u / T tk⌉ = m := by
            apply le_antisymm
            · exact Int.ceil_le.mpr ((div_le_iff₀ hTk).mpr huq)
            · have hgt : ((m : ℝ) - 1) < u / T tk := by
                rw [lt_div_iff₀ hTk]
                linarith
              have hgtZ : m - 1 < ⌈u / T tk⌉ := by
                by_contra hnot
                push_neg at hnot
                have hleR : (⌈u / T tk⌉ : ℝ) ≤ (m : ℝ) - 1 := by
                  have := (Int.cast_le (R := ℝ)).mpr hnot
                  simpa [Int.cast_sub, Int.cast_one] using this
                linarith [Int.le_ceil (u / T tk)]
              omega
          rw [hceil_t, hceil_u, sub_self, zero_mul, add_zero] at hov
          exact hov

/-- **Main Theorem 1 (Affirmative Resolution of Bini 2024 Section III-A, "Non-DM priorities"):**
For **every** fixed-priority task set with positive real periods `T_i > 0`, constrained deadlines
`0 < D_i ≤ T_i`, and nonnegative execution times `C_i ≥ 0` — **without any Rate-Monotonic or
Deadline-Monotonic assumption on the priority order** — Equation (7) (`𝒫_{i-1}(D_i)`) is
necessary and sufficient for exact Fixed-Priority schedulability (Theorem 1 / Eq. (2)–(3)). -/
theorem fpSchedulable_iff_reducedPoints {n : ℕ} {T D C : Fin n → ℝ}
    (hT : ∀ i, 0 < T i) (hD_pos : ∀ i, 0 < D i) (hD_le : ∀ i, D i ≤ T i)
    (hC : ∀ i, 0 ≤ C i) :
    FPSchedulable T D C ↔
      ∀ i : Fin n, ∃ t ∈ reducedPoints T D i, kDotC T C i t ≤ t := by
  constructor
  · intro hFP i
    -- Either `(0, D_i]` contains a feasible point, or `C_i = 0` and `(0, D_i]` has none.
    by_cases hne : ∃ t ∈ Set.Ioc (0 : ℝ) (D i), kDotC T C i t ≤ t
    · obtain ⟨tstar, ⟨htpos, htle⟩, hfeas, hover⟩ := exists_max_feasible_point hT i hne
      refine ⟨tstar, ?_, hfeas⟩
      apply tstar_mem_schedPoints_of_overload hT hC i.val (le_of_lt i.isLt) htpos htle
      · intro m hm hCm_pos
        let tm : Fin n := ⟨m, lt_trans hm i.isLt⟩
        obtain ⟨s, ⟨hs0, hsD⟩, hsm⟩ := hFP tm
        have hs_pos : 0 < s := by
          rcases eq_or_lt_of_le hs0 with rfl | hpos
          · rw [kDotC_zero] at hsm
            linarith
          · exact hpos
        exact ⟨s, ⟨hs_pos, hsD.trans (hD_le tm)⟩, hsm⟩
      · intro u hut huD
        have hu_over := hover u hut huD
        -- Express `kDotC u - kDotC tstar` as the attached range sum
        have hdiff : kDotC T C i u - kDotC T C i tstar =
            ∑ l ∈ (Finset.range i.val).attach,
              ((⌈u / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) (le_of_lt i.isLt)⟩⌉ : ℝ) -
               (⌈tstar / T ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) (le_of_lt i.isLt)⟩⌉ : ℝ)) *
                C ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) (le_of_lt i.isLt)⟩ := by
          simp only [kDotC, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]
          symm
          apply Finset.sum_bij
            (fun l _ => (⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) (le_of_lt i.isLt)⟩ : Fin n))
          · intro l _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change l.1 < i.val
            exact Finset.mem_range.mp l.2
          · intro l₁ _ l₂ _ heq
            ext
            exact congrArg Fin.val heq
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
            exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, Finset.mem_attach _ _, by ext; rfl⟩
          · intro l _
            rfl
        linarith
    · -- No feasible point in `(0, D_i]`; then `hFP i` must witness `t = 0`, forcing `C_i = 0`.
      obtain ⟨t₀, ⟨ht₀0, ht₀D⟩, ht₀le⟩ := hFP i
      have ht₀_eq : t₀ = 0 := by
        rcases eq_or_lt_of_le ht₀0 with rfl | hpos
        · rfl
        · exact absurd ⟨t₀, ⟨hpos, ht₀D⟩, ht₀le⟩ hne
      subst ht₀_eq
      have hCi0 : C i = 0 := le_antisymm (by simpa [kDotC_zero] using ht₀le) (hC i)
      -- Show `0 ∈ reducedPoints T D i` because some `k < i` must satisfy `D_i < T_k`
      by_cases hlt_some : ∃ k : Fin n, k < i ∧ D i < T k
      · rcases hlt_some with ⟨k, hki, hDiTk⟩
        refine ⟨0, ?_, by simp [kDotC_zero, hCi0]⟩
        have hfl0 : (⌊D i / periodAt T k.val⌋ : ℤ) = 0 := by
          rw [periodAt_eq T k]
          apply Int.floor_eq_iff.mpr
          refine ⟨div_nonneg (hD_pos i).le (hT k).le, ?_⟩
          simp [(div_lt_one (hT k)).mpr hDiTk]
        have hmem := floor_mul_mem_schedPoints (periodAt T) (Fin.lt_def.mp hki) (D i)
        simpa [reducedPoints, hfl0] using hmem
      · push_neg at hlt_some
        -- All `k < i` satisfy `T k ≤ D i`; contradict `¬ hne`!
        exfalso
        let PosH : Finset (Fin n) := Finset.univ.filter (fun k => k < i ∧ 0 < C k)
        by_cases hPos : PosH.Nonempty
        · let kmax : Fin n := PosH.max' hPos
          have hkmax_mem : kmax ∈ PosH := Finset.max'_mem PosH hPos
          simp only [PosH, Finset.mem_filter, Finset.mem_univ, true_and] at hkmax_mem
          obtain ⟨s, ⟨hs0, hsD⟩, hsk⟩ := hFP kmax
          have hs_pos : 0 < s := by
            rcases eq_or_lt_of_le hs0 with rfl | hpos
            · rw [kDotC_zero] at hsk
              linarith [hkmax_mem.2]
            · exact hpos
          have hsTk : s ≤ T kmax := hsD.trans (hD_le kmax)
          have hsDi : s ≤ D i := hsTk.trans (hlt_some kmax hkmax_mem.1)
          apply hne ⟨s, ⟨hs_pos, hsDi⟩, ?_⟩
          -- For `l < i`: if `l < kmax` keep term; if `l = kmax`, `⌈s / T kmax⌉ = 1`; if `kmax < l < i`, `C l = 0`.
          have hkeq : kDotC T C i s = kDotC T C kmax s := by
            simp only [kDotC, hCi0, zero_add]
            have hpart : Finset.univ.filter (· < i) =
                insert kmax ((Finset.univ.filter (· < kmax)) ∪
                  (Finset.univ.filter (fun l => kmax < l ∧ l < i))) := by
              ext l
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_union]
              constructor
              · intro hli
                rcases lt_trichotomy l kmax with hlt | rfl | hgt
                · exact Or.inr (Or.inl hlt)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨hgt, hli⟩)
              · rintro (rfl | hlt | ⟨_, hli⟩)
                · exact hkmax_mem.1
                · exact lt_trans hlt hkmax_mem.1
                · exact hli
            rw [hpart, Finset.sum_insert, Finset.sum_union]
            · have hceil1 : (⌈s / T kmax⌉ : ℝ) = 1 := by
                exact_mod_cast ceil_div_eq_one_of_Ioc (hT kmax) hs_pos hsTk
              have hzero_tail :
                  ∑ l ∈ Finset.univ.filter (fun l => kmax < l ∧ l < i), (⌈s / T l⌉ : ℝ) * C l = 0 := by
                apply Finset.sum_eq_zero
                intro l hl
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
                have hCl0 : C l = 0 := by
                  rcases eq_or_lt_of_le (hC l) with h0 | hpos
                  · exact h0.symm
                  · have hlP : l ∈ PosH := by simp [PosH, hl.2, hpos]
                    exact absurd (Finset.le_max' PosH l hlP) (not_le.mpr hl.1)
                simp [hCl0]
              rw [hceil1, one_mul, hzero_tail, add_zero]
            · rw [Finset.disjoint_left]
              intro l hl1 hl2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
              exact lt_asymm hl1 hl2.1
            · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
              exact ⟨lt_irrefl kmax, fun h => lt_irrefl kmax h.1⟩
          linarith
        · -- All `k < i` have `C k = 0`; then `t = D_i` is feasible in `(0, D_i]`.
          rw [Finset.not_nonempty_iff_eq_empty] at hPos
          apply hne ⟨D i, ⟨hD_pos i, le_rfl⟩, ?_⟩
          have hk0 : kDotC T C i (D i) = 0 := by
            simp only [kDotC, hCi0, zero_add]
            apply Finset.sum_eq_zero
            intro l hl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hCl0 : C l = 0 := by
              rcases eq_or_lt_of_le (hC l) with h0 | hpos
              · exact h0.symm
              · have hlP : l ∈ PosH := by simp [PosH, hl, hpos]
                rw [hPos] at hlP
                simp at hlP
            simp [hCl0]
          linarith [hD_pos i]
  · intro hRed i
    obtain ⟨t, htmem, htle⟩ := hRed i
    have hPpos : ∀ m < i.val, 0 < periodAt T m := by
      intro m hm
      have hmn : m < n := lt_trans hm i.isLt
      simp [periodAt, hmn, hT ⟨m, hmn⟩]
    exact ⟨t, schedPoints_subset_Icc hPpos (hD_pos i).le t htmem, htle⟩

/-- Also verify Lehoczky's discrete test equivalence (Eq. (5)–(6) of Bini 2024) for every task `i`. -/
theorem taskSchedulable_iff_lehoczkySet {n : ℕ} {T D C : Fin n → ℝ}
    (hT : ∀ j, 0 < T j) (hD_pos : ∀ j, 0 < D j) (hC : ∀ j, 0 ≤ C j) (i : Fin n) :
    TaskSchedulable T D C i ↔ ∃ t ∈ lehoczkySet T D i, kDotC T C i t ≤ t := by
  constructor
  · intro hTask
    by_cases hne : ∃ t ∈ Set.Ioc (0 : ℝ) (D i), kDotC T C i t ≤ t
    · obtain ⟨tstar, ⟨htpos, htle⟩, hfeas, hover⟩ := exists_max_feasible_point hT i hne
      refine ⟨tstar, ?_, hfeas⟩
      rcases eq_or_lt_of_le htle with rfl | hltD
      · exact Finset.mem_insert_self _ _
      · -- If `tstar < D i`, `tstar` must hit `⌈tstar / T l⌉ * T l` for some `l < i`.
        by_contra hnotmem
        let S : Finset (Fin n) := Finset.univ.filter (· < i)
        let Uset : Finset ℝ := insert (D i) (S.image fun l => (⌈tstar / T l⌉ : ℝ) * T l)
        let u : ℝ := Uset.min' (Finset.insert_nonempty _ _)
        have hu_gt : tstar < u := by
          rw [Finset.lt_min'_iff]
          intro x hx
          simp only [Uset, Finset.mem_insert, Finset.mem_image] at hx
          rcases hx with rfl | ⟨l, hlS, rfl⟩
          · exact hltD
          · have hTl : 0 < T l := hT l
            have hle_mul : tstar ≤ (⌈tstar / T l⌉ : ℝ) * T l :=
              (div_le_iff₀ hTl).mp (Int.le_ceil (tstar / T l))
            refine lt_of_le_of_ne hle_mul (fun heq => hnotmem ?_)
            apply Finset.mem_insert_of_mem
            rw [Finset.mem_biUnion]
            refine ⟨l, hlS, ?_⟩
            rw [Finset.mem_image]
            have hm_pos : (0 : ℤ) < ⌈tstar / T l⌉ := Int.ceil_pos.mpr (div_pos htpos hTl)
            let j : ℕ := (⌈tstar / T l⌉).toNat
            have hj_cast : (j : ℝ) = (⌈tstar / T l⌉ : ℝ) := by
              have hz : (j : ℤ) = ⌈tstar / T l⌉ := Int.toNat_of_nonneg (by omega)
              exact_mod_cast hz
            have hj_le : j ≤ ⌊D i / T l⌋₊ := by
              apply Nat.le_floor
              rw [hj_cast, le_div_iff₀ hTl, ← heq]
              exact htle
            exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), by rw [hj_cast, ← heq]⟩
        have hu_le_D : u ≤ D i := Finset.min'_le Uset (D i) (Finset.mem_insert_self _ _)
        have hk_eq : kDotC T C i u = kDotC T C i tstar := by
          simp only [kDotC]
          congr 1
          apply Finset.sum_congr rfl
          intro l hlS
          have hTl : 0 < T l := hT l
          have hu_le_mul : u ≤ (⌈tstar / T l⌉ : ℝ) * T l :=
            Finset.min'_le Uset _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hlS))
          have hceil_eq : ⌈u / T l⌉ = ⌈tstar / T l⌉ := by
            apply le_antisymm
            · exact Int.ceil_le.mpr ((div_le_iff₀ hTl).mpr hu_le_mul)
            · exact Int.ceil_mono (div_le_div_of_nonneg_right hu_gt.le hTl.le)
          rw [hceil_eq]
        have hov := hover u hu_gt hu_le_D
        linarith
    · -- Only `t = 0` is feasible; if `i = 0` then `C 0 = 0` makes `D 0` feasible, contradiction.
      obtain ⟨t₀, ⟨ht₀0, ht₀D⟩, ht₀le⟩ := hTask
      have ht₀_eq : t₀ = 0 := by
        rcases eq_or_lt_of_le ht₀0 with rfl | hpos
        · rfl
        · exact absurd ⟨t₀, ⟨hpos, ht₀D⟩, ht₀le⟩ hne
      subst ht₀_eq
      have hCi0 : C i = 0 := le_antisymm (by simpa [kDotC_zero] using ht₀le) (hC i)
      by_cases hi0 : ∃ l : Fin n, l < i
      · rcases hi0 with ⟨l, hli⟩
        refine ⟨0, ?_, by simp [kDotC_zero, hCi0]⟩
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_biUnion]
        refine ⟨l, by simp [hli], ?_⟩
        rw [Finset.mem_image]
        exact ⟨0, by simp, by simp⟩
      · push_neg at hi0
        exfalso
        apply hne ⟨D i, ⟨hD_pos i, le_rfl⟩, ?_⟩
        have hk0 : kDotC T C i (D i) = 0 := by
          simp only [kDotC, hCi0, zero_add]
          apply Finset.sum_eq_zero
          intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          exact absurd (hi0 l) (not_le.mpr hl)
        linarith [hD_pos i]
  · rintro ⟨t, htmem, htle⟩
    refine ⟨t, ?_, htle⟩
    simp only [lehoczkySet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range] at htmem
    rcases htmem with rfl | ⟨l, _, j, hj, rfl⟩
    · exact ⟨(hD_pos i).le, le_rfl⟩
    · refine ⟨mul_nonneg (Nat.cast_nonneg j) (hT l).le, ?_⟩
      have hjle : j ≤ ⌊D i / T l⌋₊ := Nat.lt_succ_iff.mp hj
      have hjR : (j : ℝ) ≤ D i / T l :=
        (Nat.cast_le.mpr hjle).trans (Nat.floor_le (div_nonneg (hD_pos i).le (hT l).le))
      calc (j : ℝ) * T l ≤ (D i / T l) * T l := mul_le_mul_of_nonneg_right hjR (hT l).le
        _ = D i := div_mul_cancel₀ (D i) (hT l).ne'

/-! ### Reconstruction of Yao's Lost Counterexample (Per-Task & Arbitrary-Deadline Failure) -/

/-- Periods `T = (11, 5, 18)` (non-RM: `T_1 = 11 > 5 = T_2`), DM constrained deadlines `D = (2, 4, 18)`,
and strictly positive integer execution times `C = (5, 2, 1)`. -/
def nonRM_T : Fin 3 → ℝ := ![11, 5, 18]
def nonRM_D : Fin 3 → ℝ := ![2, 4, 18]
def nonRM_D_arb : Fin 3 → ℝ := ![11, 7, 18]
def nonRM_C : Fin 3 → ℝ := ![5, 2, 1]

lemma filter_lt_two_fin3 :
    (Finset.univ.filter (· < (2 : Fin 3))) = ({0, 1} : Finset (Fin 3)) := by
  decide

lemma filter_lt_one_fin3 :
    (Finset.univ.filter (· < (1 : Fin 3))) = ({0} : Finset (Fin 3)) := by
  decide

lemma filter_lt_zero_fin3 :
    (Finset.univ.filter (· < (0 : Fin 3))) = (∅ : Finset (Fin 3)) := by
  decide

lemma kDotC_fin3_0 (T C : Fin 3 → ℝ) (t : ℝ) :
    kDotC T C 0 t = C 0 := by
  simp only [kDotC, filter_lt_zero_fin3, Finset.sum_empty, add_zero]

lemma kDotC_fin3_1 (T C : Fin 3 → ℝ) (t : ℝ) :
    kDotC T C 1 t = C 1 + (⌈t / T 0⌉ : ℝ) * C 0 := by
  simp only [kDotC, filter_lt_one_fin3, Finset.sum_singleton]

lemma kDotC_fin3_2 (T C : Fin 3 → ℝ) (t : ℝ) :
    kDotC T C 2 t = C 2 + ((⌈t / T 0⌉ : ℝ) * C 0 + (⌈t / T 1⌉ : ℝ) * C 1) := by
  simp only [kDotC, filter_lt_two_fin3,
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.sum_singleton]

lemma reducedPoints_nonRM_eq :
    reducedPoints nonRM_T nonRM_D 2 = ({11, 15, 18} : Finset ℝ) := by
  have hp0 : periodAt nonRM_T 0 = 11 := by simp [periodAt, nonRM_T]
  have hp1 : periodAt nonRM_T 1 = 5 := by simp [periodAt, nonRM_T]
  have hd2 : nonRM_D 2 = 18 := by simp [nonRM_D]
  ext x
  simp only [reducedPoints, Fin.val_two, schedPoints, hp0, hp1, hd2,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hf1 : (⌊(18 : ℝ) / 5⌋ : ℝ) = 3 := by exact_mod_cast (show ⌊(18 : ℝ) / 5⌋ = 3 by norm_num)
  rw [hf1]
  have hf2 : (⌊((3 : ℝ) * 5) / 11⌋ : ℝ) = 1 := by exact_mod_cast (show ⌊((3 : ℝ) * 5) / 11⌋ = 1 by norm_num)
  have hf3 : (⌊(18 : ℝ) / 11⌋ : ℝ) = 1 := by exact_mod_cast (show ⌊(18 : ℝ) / 11⌋ = 1 by norm_num)
  rw [hf2, hf3]
  norm_num
  tauto

/-- **Reconstruction of Yao's Lost Counterexample (Per-Task Failure of `𝒫_{i-1}(D_i)`):**
With `T = (11, 5, 18)`, constrained DM deadlines `D = (2, 4, 18)` (`D_1 < D_2 < D_3` and `D_i ≤ T_i`),
and `C = (5, 2, 1) > 0`, task `τ_3` (`i = 2`) is schedulable at `t = 10 = 2 T_2 ∈ 𝒮_3`, yet
every point `t ∈ 𝒫_2(18) = {11, 15, 18}` violates `k_3(t) · C ≤ t`. -/
theorem perTask_reducedPoints_false_nonRM :
    (∀ i : Fin 3, 0 < nonRM_T i ∧ 0 < nonRM_D i ∧ nonRM_D i ≤ nonRM_T i ∧ 0 < nonRM_C i) ∧
    (nonRM_D 0 < nonRM_D 1 ∧ nonRM_D 1 < nonRM_D 2) ∧
    TaskSchedulable nonRM_T nonRM_D nonRM_C 2 ∧
    ¬ (∃ t ∈ reducedPoints nonRM_T nonRM_D 2, kDotC nonRM_T nonRM_C 2 t ≤ t) := by
  have hT0 : nonRM_T 0 = 11 := by simp [nonRM_T]
  have hT1 : nonRM_T 1 = 5 := by simp [nonRM_T]
  have hC0 : nonRM_C 0 = 5 := by simp [nonRM_C]
  have hC1 : nonRM_C 1 = 2 := by simp [nonRM_C]
  have hC2 : nonRM_C 2 = 1 := by simp [nonRM_C]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [nonRM_T, nonRM_D, nonRM_C]
  · norm_num [nonRM_D]
  · refine ⟨10, ⟨by norm_num, by norm_num [nonRM_D]⟩, ?_⟩
    rw [kDotC_fin3_2, hT0, hT1, hC0, hC1, hC2]
    norm_num
  · rw [reducedPoints_nonRM_eq]
    rintro ⟨t, ht, hle⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [kDotC_fin3_2, hT0, hT1, hC0, hC1, hC2] at hle
    rcases ht with rfl | rfl | rfl <;> norm_num at hle

/-- **Sharpness of Constrained Deadlines in Theorem 1:**
Relaxing `D_2 ≤ T_2` to `D_2 = 7 > 5 = T_2` (`D = (11, 7, 18)`, non-DM `D_1 > D_2`, total utilization
`5/11 + 2/5 + 1/18 = 901/990 < 1`), all three tasks satisfy `TaskSchedulable`, yet `𝒫_2(18)` still
fails for `τ_3`. Thus `D_k ≤ T_k` in `fpSchedulable_iff_reducedPoints` is sharp. -/
theorem arbitraryDeadline_wholeSystem_reducedPoints_false :
    FPSchedulable nonRM_T nonRM_D_arb nonRM_C ∧
    (∑ i : Fin 3, nonRM_C i / nonRM_T i < 1) ∧
    ¬ (∃ t ∈ reducedPoints nonRM_T nonRM_D_arb 2, kDotC nonRM_T nonRM_C 2 t ≤ t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change TaskSchedulable nonRM_T nonRM_D_arb nonRM_C 0
      refine ⟨5, ⟨by norm_num, by norm_num [nonRM_D_arb]⟩, ?_⟩
      rw [kDotC_fin3_0]; norm_num [nonRM_C]
    · change TaskSchedulable nonRM_T nonRM_D_arb nonRM_C 1
      refine ⟨7, ⟨by norm_num, by norm_num [nonRM_D_arb]⟩, ?_⟩
      rw [kDotC_fin3_1]
      have hT0 : nonRM_T 0 = 11 := by simp [nonRM_T]
      have hC0 : nonRM_C 0 = 5 := by simp [nonRM_C]
      have hC1 : nonRM_C 1 = 2 := by simp [nonRM_C]
      rw [hT0, hC0, hC1]; norm_num
    · exact perTask_reducedPoints_false_nonRM.2.2.1
  · simp [Fin.sum_univ_three, nonRM_C, nonRM_T]; norm_num
  · have heq : reducedPoints nonRM_T nonRM_D_arb 2 = reducedPoints nonRM_T nonRM_D 2 := rfl
    rw [heq]
    exact perTask_reducedPoints_false_nonRM.2.2.2

/-! ## 4. Resolution of Open Problem 2: Tightness of `𝒫_{i-1}(D_i)` (Section III-A & Section V) -/

/-- **General Execution-Time-Independent Convex-Dominance Pruning Theorem:**
Whenever `Q ⊆ S` and every `t ∈ S` either belongs to `Q` or has `0 < t` and convex weights
`w : ℝ → ℝ` supported on positive elements of `Q` (`∀ q ∈ Q, 0 ≤ w q ∧ (w q ≠ 0 → 0 < q)`,
`∑ q ∈ Q, w q = 1`) satisfying
`∑ q ∈ Q, w q * (1 / q) ≤ 1 / t` and `∀ l < i, ∑ q ∈ Q, w q * (⌈q / T l⌉ / q) ≤ ⌈t / T l⌉ / t`,
`Q` is necessary and sufficient over **all** `C ∈ ℝ_{\ge 0}^n` without using any information on `C`. -/
theorem subset_iff_of_convex_dominance {n : ℕ} {T C : Fin n → ℝ} (i : Fin n)
    {S Q : Finset ℝ} (hQS : Q ⊆ S)
    (hdom : ∀ t ∈ S, t ∈ Q ∨
      (0 < t ∧ ∃ w : ℝ → ℝ,
        (∀ q ∈ Q, 0 ≤ w q ∧ (w q ≠ 0 → 0 < q)) ∧
        (∑ q ∈ Q, w q = 1) ∧
        (∑ q ∈ Q, w q * (1 / q) ≤ 1 / t) ∧
        (∀ l ∈ Finset.univ.filter (· < i),
          (∑ q ∈ Q, w q * ((⌈q / T l⌉ : ℝ) / q)) ≤ (⌈t / T l⌉ : ℝ) / t)))
    (hC : ∀ j, 0 ≤ C j) :
    (∃ t ∈ S, kDotC T C i t ≤ t) ↔ (∃ q ∈ Q, kDotC T C i q ≤ q) := by
  constructor
  · rintro ⟨t, htS, htle⟩
    rcases hdom t htS with htQ | ⟨htpos, w, hw_pos, hw_sum, hw_self, hw_high⟩
    · exact ⟨t, htQ, htle⟩
    · by_contra hnone
      push_neg at hnone
      obtain ⟨q₀, hq₀Q, hwq₀_ne⟩ : ∃ q ∈ Q, w q ≠ 0 := by
        by_contra hall0
        push_neg at hall0
        have h0 : ∑ q ∈ Q, w q = 0 := Finset.sum_eq_zero hall0
        linarith
      have hgt1_sum : (1 : ℝ) < ∑ q ∈ Q, w q * (kDotC T C i q / q) := by
        rw [← hw_sum]
        apply Finset.sum_lt_sum
        · intro q hqQ
          by_cases hwq0 : w q = 0
          · simp [hwq0]
          · have hq_pos : 0 < q := (hw_pos q hqQ).2 hwq0
            have h1lt : 1 < kDotC T C i q / q := (one_lt_div hq_pos).mpr (hnone q hqQ)
            nlinarith [(hw_pos q hqQ).1]
        · refine ⟨q₀, hq₀Q, ?_⟩
          have hq₀_pos : 0 < q₀ := (hw_pos q₀ hq₀Q).2 hwq₀_ne
          have hwq₀_pos : 0 < w q₀ := lt_of_le_of_ne (hw_pos q₀ hq₀Q).1 (Ne.symm hwq₀_ne)
          have h1lt : 1 < kDotC T C i q₀ / q₀ := (one_lt_div hq₀_pos).mpr (hnone q₀ hq₀Q)
          nlinarith
      have hexpand :
          (∑ q ∈ Q, w q * (kDotC T C i q / q)) =
            C i * (∑ q ∈ Q, w q * (1 / q)) +
            ∑ l ∈ Finset.univ.filter (· < i),
              C l * (∑ q ∈ Q, w q * ((⌈q / T l⌉ : ℝ) / q)) := by
        have hpt : ∀ q ∈ Q,
            w q * (kDotC T C i q / q) =
              C i * (w q * (1 / q)) +
              ∑ l ∈ Finset.univ.filter (· < i), C l * (w q * ((⌈q / T l⌉ : ℝ) / q)) := by
          intro q _
          simp only [kDotC, add_div, Finset.sum_div, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · apply Finset.sum_congr rfl
            intro l _
            ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.mul_sum]
      have hterm_i : C i * (∑ q ∈ Q, w q * (1 / q)) ≤ C i * (1 / t) :=
        mul_le_mul_of_nonneg_left hw_self (hC i)
      have hterm_high :
          (∑ l ∈ Finset.univ.filter (· < i),
            C l * (∑ q ∈ Q, w q * ((⌈q / T l⌉ : ℝ) / q))) ≤
          ∑ l ∈ Finset.univ.filter (· < i), C l * ((⌈t / T l⌉ : ℝ) / t) := by
        apply Finset.sum_le_sum
        intro l hl
        exact mul_le_mul_of_nonneg_left (hw_high l hl) (hC l)
      have htarget_eq :
          C i * (1 / t) + ∑ l ∈ Finset.univ.filter (· < i), C l * ((⌈t / T l⌉ : ℝ) / t) =
            kDotC T C i t / t := by
        simp only [kDotC, add_div, Finset.sum_div]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro l _
          ring
      have htarget_le1 : kDotC T C i t / t ≤ 1 := (div_le_one htpos).mpr htle
      linarith
  · rintro ⟨q, hqQ, hqle⟩
    exact ⟨q, hQS hqQ, hqle⟩

/-- **Single-Point Dominance Pruning Corollary:**
If `t*, q ∈ S` with `q ≠ t*`, `0 < t* ≤ q`, and `∀ l < i, ⌈q / T_l⌉ / q ≤ ⌈t* / T_l⌉ / t*`,
then `t*` is execution-time-independently redundant in `S` over all `C ∈ ℝ_{\ge 0}^n`. -/
theorem prune_dominated_point {n : ℕ} {T C : Fin n → ℝ} (i : Fin n)
    {S : Finset ℝ} {tstar q : ℝ} (hqS : q ∈ S) (hne : q ≠ tstar)
    (htpos : 0 < tstar) (htq : tstar ≤ q)
    (hdom : ∀ l ∈ Finset.univ.filter (· < i),
      (⌈q / T l⌉ : ℝ) / q ≤ (⌈tstar / T l⌉ : ℝ) / tstar)
    (hC : ∀ j, 0 ≤ C j) :
    (∃ t ∈ S, kDotC T C i t ≤ t) ↔ (∃ t ∈ S.erase tstar, kDotC T C i t ≤ t) := by
  have hq_mem : q ∈ S.erase tstar := Finset.mem_erase.mpr ⟨hne, hqS⟩
  have hq_pos : 0 < q := lt_of_lt_of_le htpos htq
  apply subset_iff_of_convex_dominance i (Finset.erase_subset tstar S) _ hC
  intro t ht
  by_cases hteq : t = tstar
  · subst hteq
    right
    refine ⟨htpos, fun x => if x = q then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro x _
      by_cases hxq : x = q
      · subst hxq; simp [hq_pos]
      · simp [hxq]
    · simp [hq_mem]
    · have hsum1 : (∑ x ∈ S.erase t, (if x = q then (1 : ℝ) else 0) * (1 / x)) = 1 / q := by
        simp [Finset.sum_ite_eq', hq_mem]
      rw [hsum1]
      exact one_div_le_one_div_of_le htpos htq
    · intro l hl
      have hsuml :
          (∑ x ∈ S.erase t, (if x = q then (1 : ℝ) else 0) * ((⌈x / T l⌉ : ℝ) / x)) =
            (⌈q / T l⌉ : ℝ) / q := by
        simp [Finset.sum_ite_eq', hq_mem]
      rw [hsuml]
      exact hdom l hl
  · exact Or.inl (Finset.mem_erase.mpr ⟨hteq, ht⟩)

/-! ### Pairwise-Coprime Rate-Monotonic Counterexample to Tightness & Minimality of `{5, 6, 7}` -/

/-- Pairwise-coprime strictly Rate-Monotonic periods `T = D = (3, 5, 7)`. -/
def coprime_T : Fin 3 → ℝ := ![3, 5, 7]
def coprime_D : Fin 3 → ℝ := ![3, 5, 7]
def coprime_Q : Finset ℝ := {5, 6, 7}

lemma reducedPoints_coprime_eq :
    reducedPoints coprime_T coprime_D 2 = ({3, 5, 6, 7} : Finset ℝ) := by
  have hp0 : periodAt coprime_T 0 = 3 := by simp [periodAt, coprime_T]
  have hp1 : periodAt coprime_T 1 = 5 := by simp [periodAt, coprime_T]
  have hd2 : coprime_D 2 = 7 := by simp [coprime_D]
  ext x
  simp only [reducedPoints, Fin.val_two, schedPoints, hp0, hp1, hd2,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hf1 : (⌊(7 : ℝ) / 5⌋ : ℝ) = 1 := by exact_mod_cast (show ⌊(7 : ℝ) / 5⌋ = 1 by norm_num)
  rw [hf1]
  have hf2 : (⌊((1 : ℝ) * 5) / 3⌋ : ℝ) = 1 := by exact_mod_cast (show ⌊((1 : ℝ) * 5) / 3⌋ = 1 by norm_num)
  have hf3 : (⌊(7 : ℝ) / 3⌋ : ℝ) = 2 := by exact_mod_cast (show ⌊(7 : ℝ) / 3⌋ = 2 by norm_num)
  rw [hf2, hf3]
  norm_num
  tauto

/-- **Main Theorem 2 (Resolution of Bini 2024 Section III-A "Tightness of the points" & Section V):**
Even for strictly Rate-Monotonic, **pairwise coprime** periods `T = D = (3, 5, 7)` (no period divides
another), `𝒫_2(7) = {3, 5, 6, 7}` has cardinality `4` and is **not** tight: the strictly smaller
`3`-point subset `Q = {5, 6, 7} ⊂ 𝒫_2(7)` is necessary and sufficient over **all** `C ∈ ℝ_{\ge 0}^3`
without exploiting any information on `C` (both for `τ_3` alone and for whole-system RM schedulability). -/
theorem reducedPoints_not_tight_coprime_RM :
    (Nat.Coprime 3 5 ∧ Nat.Coprime 3 7 ∧ Nat.Coprime 5 7) ∧
    (coprime_T 0 < coprime_T 1 ∧ coprime_T 1 < coprime_T 2) ∧
    reducedPoints coprime_T coprime_D 2 = ({3, 5, 6, 7} : Finset ℝ) ∧
    (reducedPoints coprime_T coprime_D 2).card = 4 ∧
    coprime_Q ⊂ reducedPoints coprime_T coprime_D 2 ∧
    coprime_Q.card = 3 ∧
    (∀ C : Fin 3 → ℝ, (∀ j, 0 ≤ C j) →
      ((∃ t ∈ reducedPoints coprime_T coprime_D 2, kDotC coprime_T C 2 t ≤ t) ↔
       (∃ t ∈ coprime_Q, kDotC coprime_T C 2 t ≤ t))) ∧
    (∀ C : Fin 3 → ℝ, (∀ j, 0 ≤ C j) →
      (FPSchedulable coprime_T coprime_D C ↔
        (∃ t ∈ reducedPoints coprime_T coprime_D 0, kDotC coprime_T C 0 t ≤ t) ∧
        (∃ t ∈ reducedPoints coprime_T coprime_D 1, kDotC coprime_T C 1 t ≤ t) ∧
        (∃ t ∈ coprime_Q, kDotC coprime_T C 2 t ≤ t))) := by
  have hcard4 : (({3, 5, 6, 7} : Finset ℝ)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num),
        Finset.card_singleton]
  have hcard3 : coprime_Q.card = 3 := by
    simp only [coprime_Q]
    rw [Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num),
        Finset.card_singleton]
  have hssub : coprime_Q ⊂ reducedPoints coprime_T coprime_D 2 := by
    rw [reducedPoints_coprime_eq, Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [coprime_Q, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · intro heq
      have h3 : (3 : ℝ) ∈ ({3, 5, 6, 7} : Finset ℝ) := by simp
      rw [← heq] at h3
      norm_num [coprime_Q] at h3
  have hiffQ : ∀ C : Fin 3 → ℝ, (∀ j, 0 ≤ C j) →
      ((∃ t ∈ reducedPoints coprime_T coprime_D 2, kDotC coprime_T C 2 t ≤ t) ↔
       (∃ t ∈ coprime_Q, kDotC coprime_T C 2 t ≤ t)) := by
    intro C hC
    rw [reducedPoints_coprime_eq]
    have herase : (({3, 5, 6, 7} : Finset ℝ)).erase 3 = coprime_Q := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, coprime_Q]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_⟩ <;> tauto
    rw [← herase]
    apply prune_dominated_point (T := coprime_T) (C := C) 2 (q := 6)
      (by simp) (by norm_num) (by norm_num) (by norm_num) _ hC
    intro l hl
    rw [filter_lt_two_fin3] at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · have h0 : coprime_T 0 = 3 := by simp [coprime_T]
      rw [h0]; norm_num
    · have h1 : coprime_T 1 = 5 := by simp [coprime_T]
      rw [h1]; norm_num
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, reducedPoints_coprime_eq, ?_, hssub, hcard3, hiffQ, ?_⟩
  · norm_num [coprime_T]
  · rw [reducedPoints_coprime_eq]; exact hcard4
  · intro C hC
    have hTpos : ∀ i, 0 < coprime_T i := fun i => by fin_cases i <;> norm_num [coprime_T]
    have hDpos : ∀ i, 0 < coprime_D i := fun i => by fin_cases i <;> norm_num [coprime_D]
    have hDle : ∀ i, coprime_D i ≤ coprime_T i := fun i => by fin_cases i <;> norm_num [coprime_D, coprime_T]
    rw [fpSchedulable_iff_reducedPoints hTpos hDpos hDle hC]
    constructor
    · intro hall
      exact ⟨hall 0, hall 1, (hiffQ C hC).mp (hall 2)⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact (hiffQ C hC).mpr h2

/-- **Minimality (Irredundancy) of `Q = {5, 6, 7}` for `T = D = (3, 5, 7)`:**
No proper subset `Q' ⊂ {5, 6, 7}` remains necessary for `τ_3` — even restricted to strictly positive,
whole-system RM-schedulable execution-time vectors `C ∈ ℝ_{> 0}^3`. -/
theorem coprime_RM_three_point_set_minimal :
    ∀ Q' : Finset ℝ, Q' ⊂ coprime_Q →
      ∃ C : Fin 3 → ℝ,
        (∀ j, 0 < C j) ∧
        FPSchedulable coprime_T coprime_D C ∧
        ¬ (∃ t ∈ Q', kDotC coprime_T C 2 t ≤ t) := by
  have hT0 : coprime_T 0 = 3 := by simp [coprime_T]
  have hT1 : coprime_T 1 = 5 := by simp [coprime_T]
  intro Q' hssub
  obtain ⟨x, hxQ, hxnot⟩ := Finset.exists_of_ssubset hssub
  simp only [coprime_Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
  rcases hxQ with rfl | rfl | rfl
  · -- `5 ∉ Q'`, so `Q' ⊆ {6, 7}`: witness `C = (3/2, 9/5, 1/10)`
    let C : Fin 3 → ℝ := ![3 / 2, 9 / 5, 1 / 10]
    have hC0 : C 0 = 3 / 2 := by simp [C]
    have hC1 : C 1 = 9 / 5 := by simp [C]
    have hC2 : C 2 = 1 / 10 := by simp [C]
    refine ⟨C, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> norm_num [C]
    · intro i
      fin_cases i
      · change TaskSchedulable coprime_T coprime_D C 0
        refine ⟨3, ⟨by norm_num, by norm_num [coprime_D]⟩, ?_⟩
        rw [kDotC_fin3_0, hC0]; norm_num
      · change TaskSchedulable coprime_T coprime_D C 1
        refine ⟨5, ⟨by norm_num, by norm_num [coprime_D]⟩, ?_⟩
        rw [kDotC_fin3_1, hT0, hC0, hC1]; norm_num
      · change TaskSchedulable coprime_T coprime_D C 2
        refine ⟨5, ⟨by norm_num, by norm_num [coprime_D]⟩, ?_⟩
        rw [kDotC_fin3_2, hT0, hT1, hC0, hC1, hC2]; norm_num
    · rintro ⟨t, htQ', htle⟩
      have htmem : t ∈ coprime_Q := hssub.1 htQ'
      simp only [coprime_Q, Finset.mem_insert, Finset.mem_singleton] at htmem
      rw [kDotC_fin3_2, hT0, hT1, hC0, hC1, hC2] at htle
      rcases htmem with rfl | rfl | rfl
      · exact hxnot htQ'
      · norm_num at htle
      · norm_num at htle
  · -- `6 ∉ Q'`, so `Q' ⊆ {5, 7}`: witness `C = (11/5, 1/2, 2/5)`
    let C : Fin 3 → ℝ := ![11 / 5, 1 / 2, 2 / 5]
    have hC0 : C 0 = 11 / 5 := by simp [C]
    have hC1 : C 1 = 1 / 2 := by simp [C]
    have hC2 : C 2 = 2 / 5 := by simp [C]
    refine ⟨C, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> norm_num [C]
    · intro i
      fin_cases i
      · change TaskSchedulable coprime_T coprime_D C 0
        refine ⟨3, ⟨by norm_num, by norm_num [coprime_D]⟩, ?_⟩
        rw [kDotC_fin3_0, hC0]; norm_num
      · change TaskSchedulable coprime_T coprime_D C 1
        refine ⟨3, ⟨by norm_num, by norm_num [coprime_D]⟩, ?_⟩
        rw [kDotC_fin3_1, hT0, hC0, hC1]; norm_num
      · change TaskSchedulable coprime_T coprime_D C 2
        refine ⟨6, ⟨by norm_num, by norm_num [coprime_D]⟩, ?_⟩
        rw [kDotC_fin3_2, hT0, hT1, hC0, hC1, hC2]; norm_num
    · rintro ⟨t, htQ', htle⟩
      have htmem : t ∈ coprime_Q := hssub.1 htQ'
      simp only [coprime_Q, Finset.mem_insert, Finset.mem_singleton] at htmem
      rw [kDotC_fin3_2, hT0, hT1, hC0, hC1, hC2] at htle
      rcases htmem with rfl | rfl | rfl
      · norm_num at htle
      · exact hxnot htQ'
      · norm_num at htle
  · -- `7 ∉ Q'`, so `Q' ⊆ {5, 6}`: witness `C = (1/10, 1/10, 32/5)`
    let C : Fin 3 → ℝ := ![1 / 10, 1 / 10, 32 / 5]
    have hC0 : C 0 = 1 / 10 := by simp [C]
    have hC1 : C 1 = 1 / 10 := by simp [C]
    have hC2 : C 2 = 32 / 5 := by simp [C]
    refine ⟨C, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> norm_num [C]
    · intro i
      fin_cases i
      · change TaskSchedulable coprime_T coprime_D C 0
        refine ⟨3, ⟨by norm_num, by norm_num [coprime_D]⟩, ?_⟩
        rw [kDotC_fin3_0, hC0]; norm_num
      · change TaskSchedulable coprime_T coprime_D C 1
        refine ⟨3, ⟨by norm_num, by norm_num [coprime_D]⟩, ?_⟩
        rw [kDotC_fin3_1, hT0, hC0, hC1]; norm_num
      · change TaskSchedulable coprime_T coprime_D C 2
        refine ⟨7, ⟨by norm_num, by norm_num [coprime_D]⟩, ?_⟩
        rw [kDotC_fin3_2, hT0, hT1, hC0, hC1, hC2]; norm_num
    · rintro ⟨t, htQ', htle⟩
      have htmem : t ∈ coprime_Q := hssub.1 htQ'
      simp only [coprime_Q, Finset.mem_insert, Finset.mem_singleton] at htmem
      rw [kDotC_fin3_2, hT0, hT1, hC0, hC1, hC2] at htle
      rcases htmem with rfl | rfl | rfl
      · norm_num at htle
      · norm_num at htle
      · exact hxnot htQ'

end FpSchedulability
