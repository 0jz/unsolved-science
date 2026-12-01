# FORM-20619 — Lines, Slopes, and Linear-Space Characterization in Plane Arrangements

- **Problem ID**: `FORM-20619`
- **Source**: Alexandros Haridis (MIT), *"Some Open Problems Regarding the Number of Lines and Slopes in Arrangements that Determine Shapes"*, [`arXiv:2011.10700`](https://arxiv.org/abs/2011.10700) ([`doi:10.48550/arxiv.2011.10700`](https://doi.org/10.48550/arxiv.2011.10700)).
- **Standalone Repository**: [`sntntHb/form-20619-haridis-arrangements`](https://github.com/sntntHb/form-20619-haridis-arrangements)
- **Background & Attribution (including open PR `#2910`)**:
  - Open PR **`#2910`** (`albertojrigail`, currently open at filing time) formalizes Conjecture 1, Problem 1, Problem 2, and Section 4 linear-space classification over `ℝ²` using Lean 4.36.0 + Mathlib (`Form20619.lean`).
  - **What this independent contribution adds**:
    1. **Strictly zero-import Lean 4.36.0 core formalization** (`FORM20619Arrangements.lean`, 7,909 lines, 925 audited declarations, standard library only, zero Mathlib dependency) using only `[propext, Classical.choice, Quot.sound]`.
    2. **Arbitrary `LinearOrderedField K` generality**: All main geometric theorems hold over *any* ordered commutative field `K` (not specialized to `ℝ`), with explicit constructive realizations instantiated over `MyRat` ($\mathbb{Q}$).
    3. **`|T| = 2` equality classification & dual de Bruijn–Erdős bound**: `haridis_equality_case_T2_classification` proves that $|T| = 2 \land n = k + 1$ restricts $(k, n)$ to $\{(4, 5), (5, 6)\}$, and `dual_debruijn_erdos_no_parallel` proves $n \le k$ whenever no two lines are parallel.
    4. **Exact algebraic necessity of $\operatorname{char}(K) \neq 2$**: `quadrilateral_diagonals_not_all_parallel` proves over any `LinearOrderedField K` that the three opposite-vertex diagonals of a complete quadrilateral cannot all be parallel (eliminating $(k, n) = (6, 7)$), complemented by a formal **$\mathrm{AG}(2, 2)$ counterexample over $\mathbb{F}_2$** (`F2`, theorems `f2_ag22_violates_conjecture_1` and `f2_ag22_violates_linear_space_classification`) where $(k, n) = (4, 6)$ forms a linear space with all three diagonals parallel.
    5. **Deterministic exact-numeric & adversarial trace verifier**: `verify_adversarial_traces.py` (`trace_report.json`) checks exact rational (`fractions.Fraction`) and $\mathbb{F}_2$ realizations, complete quadrilaterals, and adversarial arrangements.
- **Explicit Scope**:
  - All general geometric theorems (`haridis_conjecture_1`, `dual_debruijn_erdos_no_parallel`, `haridis_slope_bounds`, `haridis_equality_case_T2_classification`, `debruijn_erdos_ordered_field`, `haridis_linear_space_classification`) assume $k = |P| \ge 3$ (`3 ≤ A.points.length`) and finite line/point lists with no concurrency and not all lines parallel (`Arrangement`).
  - Haridis Problem 1's pairwise upper bound $k \le \binom{n}{2}$ (equivalently the lower bound on $n$ in terms of $k$) and the $k = 2$ edge case are outside the scope of this formalization.

---

## Summary of Main Results

### 1. Line Count, Parallel-Free Bound, Slope Bounds, and $|T| = 2$ Classification (`Sections 5–6`)
For any `A : Arrangement K` over any `LinearOrderedField K` with $k = |P| \ge 3$ intersection points and $n = |L|$ lines:
- **`haridis_conjecture_1`** (line 2840): $n \le k + 1$.
- **`dual_debruijn_erdos_no_parallel`** (line 2993): if all pairs of lines in $L$ intersect (none parallel), then $n \le k$.
- **`haridis_slope_bounds`** (line 3124): $2 \le \mathrm{numSlopes}(A.\text{lines}) \le k$.
- **`haridis_equality_case_T2_classification`** (line 3604): if the transversal set $T$ has $|T| = 2$ and $n = k + 1$, then $(k = 4 \land n = 5) \lor (k = 5 \land n = 6)$.

### 2. Kelly's Sylvester–Gallai, de Bruijn–Erdős, Characteristic $\neq 2$, and Linear-Space Classification (`Section 7`)
- **`sylvester_gallai_ordered_field`** (line 4169): every non-collinear finite set $P \subset K^2$ determines an ordinary line containing exactly two points of $P$ (proved via Kelly's perpendicular-distance extremum over any `LinearOrderedField K`).
- **`debruijn_erdos_ordered_field`** (line 5115) & **`debruijn_erdos_equality_ordered_field`** (line 5121): every linear-space arrangement with $k \ge 3$ satisfies $k \le n$, with equality $n = k$ iff `IsNearPencil A`.
- **`quadrilateral_diagonals_not_all_parallel`** (line 5310): over any `LinearOrderedField K` ($\operatorname{char}(K) \neq 2$), the three diagonals joining opposite pairs of the $6$ vertices of a complete quadrilateral cannot all share the same direction.
- **`linear_space_n_eq_k_add_one_classification`** (line 6708): any linear space with $n = k + 1$ matches either `IsFiveSixConfigList` or `IsQuadConfigList`, where the latter is eliminated over $K$ by `quadrilateral_diagonals_not_all_parallel`.
- **`haridis_linear_space_classification`** (line 6741): `IsLinearSpace A → IsNearPencil A ∨ (k = 5 ∧ n = 6)`.
- **`haridis_linear_space_gt_five_iff_near_pencil`** (line 6780): for $5 < k$, `IsLinearSpace A ↔ IsNearPencil A`.

### 3. Constructive Sharpness Families (`MyRat`) and $\mathbb{F}_2$ Counterexample (`Section 8`)
- **`nearPencil_valid`** (line 7059): infinite near-pencil family ($n = k = m + 1$ for $m \ge 2$).
- **`augmentedNearPencil_valid`** (line 7161): infinite augmented near-pencil family attaining $n = k + 1$ ($k = m + 2, n = m + 3$).
- **`railtrack_valid`** (line 7273): infinite railtrack family attaining $\mathrm{numSlopes} = 2$.
- **`isolatedFivePoint_valid`** (line 7678): concrete `MyRat` realization of the isolated $(k, n) = (5, 6)$ linear space (rhombus + two diagonals) with $|T| = 2$.
- **`parallelogramOneDiag_valid`** (line 7723): concrete `MyRat` realization of $(k, n) = (4, 5)$ with $|T| = 2$.
- **`f2_ag22_violates_conjecture_1`** (line 7856) & **`f2_ag22_violates_linear_space_classification`** (line 7860): $\mathrm{AG}(2, 2)$ over `F2` ($\mathbb{F}_2$) produces $(k, n) = (4, 6)$ where all pairs of points span a line (`IsLinearSpace`), violating both $n \le k + 1$ and the $k \le 5$ / near-pencil classification when $\operatorname{char} = 2$.

---

## Theorem & Definition Index (`FORM20619Arrangements.lean`)

| Declaration | Line | Role |
|---|---:|---|
| `CommField`, `LinearOrderedField` | 13, 32 | Minimal algebraic & ordered field typeclasses |
| `Arrangement`, `IsLinearSpace`, `IsNearPencil` | 1152, 1162, 1168 | Arrangement, linear-space, and near-pencil definitions |
| `haridis_conjecture_1` | 2840 | Conjecture 1: $n \le k + 1$ for $k \ge 3$ |
| `dual_debruijn_erdos_no_parallel` | 2993 | No-parallel strengthening: $n \le k$ |
| `haridis_slope_bounds` | 3124 | Slope bounds: $2 \le \mathrm{numSlopes} \le k$ |
| `haridis_equality_case_T2_classification` | 3604 | $\|T\| = 2 \land n = k + 1 \implies (k, n) \in \{(4, 5), (5, 6)\}$ |
| `sylvester_gallai_ordered_field` | 4169 | Kelly's Sylvester–Gallai theorem over any `LinearOrderedField` |
| `debruijn_erdos_ordered_field`, `debruijn_erdos_equality_ordered_field` | 5115, 5121 | de Bruijn–Erdős ($k \le n$) and near-pencil equality |
| `quadrilateral_diagonals_not_all_parallel` | 5310 | Complete-quadrilateral diagonal obstruction in $\operatorname{char} \neq 2$ |
| `linear_space_n_eq_k_add_one_classification` | 6708 | $(5, 6)$ vs $(6, 7)$ dichotomy for $n = k + 1$ linear spaces |
| `haridis_linear_space_classification` | 6741 | Linear spaces with $k \ge 3$: near-pencil or $(k=5 \land n=6)$ |
| `haridis_linear_space_gt_five_iff_near_pencil` | 6780 | Equivalence `IsLinearSpace A ↔ IsNearPencil A` for $k > 5$ |
| `nearPencil_valid`, `augmentedNearPencil_valid`, `railtrack_valid` | 7059, 7161, 7273 | Infinite `MyRat` parametric sharpness families |
| `isolatedFivePoint_valid`, `parallelogramOneDiag_valid` | 7678, 7723 | Exact `(5, 6)` and `(4, 5)` witnesses over `MyRat` |
| `f2_ag22_violates_conjecture_1`, `f2_ag22_violates_linear_space_classification` | 7856, 7860 | Formal `F2` ($\mathbb{F}_2$) $\mathrm{AG}(2, 2)$ counterexample |

---

## Verification & Reproduction

All checks were run against `leanprover/lean4:v4.36.0` (pinned in `formal/lean-toolchain`):

1. **Direct Lean 4 compiler check** (zero errors, zero warnings):
   ```bash
   lean submissions/solutions/FORM-20619/artifacts/sntnthb-haridis-arrangements/FORM20619Arrangements.lean
   ```
   Result: exit code `0`.

2. **Full repository Lean verifier & axiom audit (`tools/lean_check.py`)**:
   ```bash
   python tools/lean_check.py --require-compile submissions/solutions/FORM-20619/artifacts/sntnthb-haridis-arrangements/FORM20619Arrangements.lean
   ```
   Result: exit code `0` — `[PASS] ... axiom audit passed on 925 declarations: only propext, Classical.choice, Quot.sound`.

3. **Submission schema check (`tools/unsolved.py`)**:
   ```bash
   python tools/unsolved.py check submissions/solutions/FORM-20619/sntnthb-haridis-arrangements.json
   ```

4. **Deterministic exact-numeric & adversarial trace verifier (`verify_adversarial_traces.py`)**:
   ```bash
   python3 submissions/solutions/FORM-20619/artifacts/sntnthb-haridis-arrangements/verify_adversarial_traces.py > trace_report.json
   ```
   Result: exit code `0`, `"all_criteria_passed": true`.
