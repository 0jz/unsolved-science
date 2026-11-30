# MATH-10110 Reduction: Structural Equivalences and Sharp Periodicity Certificates for Finite Octal Games

**Problem:** `MATH-10110` — *Are the nim-sequences of all finite octal games eventually periodic?* (R. K. Guy & C. A. B. Smith, *Math. Proc. Cambridge Philos. Soc.* 52(3):514–526, 1956, DOI `10.1017/S0305004100031509`).  
**Contribution type:** `reduction` (formalized in standalone Lean 4.36.0 + Mathlib `v4.36.0` with zero `sorry`, `admit`, `axiom`, or `native_decide`; standard axioms only).  
**Lean proof artifact:** [`OctalGamesReduction.lean`](./OctalGamesReduction.lean)

---

## 1. Formal Specification (`OctalGames`)

A finite octal game $0.d_1 d_2 \cdots d_k$ (`rules : List (Fin 8)`) defines its Sprague–Grundy sequence $g(n) = \operatorname{mex}(\mathcal{O}(n))$ by strong recursion (`grundy`, `grundy_eq`), where from a heap of size $n$ and digit $d_i$ ($1 \le i \le k$, $i \le n$):
- **bit 0** (`hasBit d_i 0`): if $n = i$, move to 0 heaps (Grundy value `0`);
- **bit 1** (`hasBit d_i 1`): if $n > i$, move to 1 heap of size $n - i$ (value $g(n-i)$);
- **bit 2** (`hasBit d_i 2`): if $n > i + 1$, split $n - i = a + b$ with $a, b \ge 1$ into 2 non-empty heaps (value $g(a) \oplus g(b)$).

---

## 2. Formalized Theorems in Lean 4.36.0

All results are proved in namespace `OctalGames` inside [`OctalGamesReduction.lean`](./OctalGamesReduction.lean):

1. **Complete Resolution of Non-Splitting Finite Octal Games (`nonSplitting_bounded`, `nonSplitting_eventually_periodic`):**
   - For every finite octal game `rules` of length $k$ without bit-2 splitting moves ($\forall d \in \text{rules},\, d < 4$, i.e. all $4^k$ subtraction-type octal games):
     $$g(n) \le k \quad \text{for all } n \in \mathbb{N},$$
     and $g$ is unconditionally eventually periodic with $n_0 \ge 1$, $p \ge 1$, and $n_0 + p \le 1 + (k+1)^k$.
   - This reduces `MATH-10110` completely to **splitting** finite octal games ($\exists d \in \text{rules},\, d \ge 4$).

2. **Sharp Guy–Smith Periodicity Certificate Theorem & Tightness Counterexample (`guy_smith_periodicity_general`, `guy_smith_periodicity`, `threshold_counterexample_04`):**
   - For any finite octal game `rules` of length $k$, any $n_0 \ge 0$, and $p \ge 1$:
     $$\Big(\forall n,\, n_0 \le n < 2\max(n_0, 1) + p + k - 1 \implies g(n+p) = g(n)\Big) \implies \forall n \ge n_0,\, g(n+p) = g(n).$$
   - At $n_0 \ge 1$, this recovers the Guy–Smith window $2n_0 + p + k - 1$.
   - At $n_0 = 0$, the threshold becomes $p + k + 1$, and `threshold_counterexample_04` formally proves that the naive window $2n_0 + p + k$ fails for octal game **`0.4`** (`rules = [4], k = 1, n_0 = 0, p = 1`): $g(0)=g(1)=g(2)=0$ agrees for $0 \le n < 2$, yet $g(3) = 1 \neq 0 = g(2)$.

3. **Exact Pair-XOR Equivalence (`eventuallyPeriodic_iff_bounded_and_pairXorPeriodic`):**
   - For every finite octal game `rules`:
     $$\text{EventuallyPeriodic}(\text{grundy rules}) \iff \Big(\exists B,\, \forall n,\, g(n) < B\Big) \;\wedge\; \text{EventuallyPeriodic}\!\big(m \mapsto \{ g(a) \oplus g(b) : a + b = m,\, a, b \ge 1 \}\big).$$

4. **Exact Cousin Shift Equivalences (`grundy_04_eq_shift_007`, `grundy_06_eq_shift_037`):**
   - `grundy_04_eq_shift_007`: $\forall n \in \mathbb{N},\; g_{0.4}(n + 1) = g_{0.07}(n)$ (equating `0.4` with Dawson's Kayles `0.07`).
   - `grundy_06_eq_shift_037`: $\forall n \in \mathbb{N},\; g_{0.6}(n + 1) = g_{0.37}(n)$ (reducing the open octal game `0.6` to `0.37`).

5. **Verified Kernel Periodicity Certificates (`periodic_035`, `periodic_007`, `periodic_04`, `periodic_077`):**
   - Using an $O(N^2)$ verified dynamic-programming evaluator (`grundyRev`, `grundyRev_spec`, `periodic_of_checkPeriodicWindow`) and pure kernel `decide` (no `native_decide`):
     - `periodic_035`: `0.35` has $n_0 = 1, p = 6$.
     - `periodic_007`: Dawson's Kayles `0.07` has $n_0 = 53, p = 34$.
     - `periodic_04`: `0.4` has $n_0 = 54, p = 34$ (via `grundy_04_eq_shift_007` and `periodic_007`).
     - `periodic_077`: Kayles `0.77` has $n_0 = 71, p = 12$.
