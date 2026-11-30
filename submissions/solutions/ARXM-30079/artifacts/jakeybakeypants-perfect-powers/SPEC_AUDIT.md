# ARXM-30079 Specification Audit: On Some Open Problems Concerning Perfect Powers

Contributor: **Jakeybakeypants**  
Source paper: Marco Ripà, *On some open problems concerning perfect powers*, arXiv:2205.10163v4  
Audit artifacts:
- Lean 4 baseline & formal targets: `submissions/solutions/ARXM-30079/artifacts/jakeybakeypants-perfect-powers/PerfectPowers.lean`
- Exact Python baseline verifier: `submissions/solutions/ARXM-30079/artifacts/jakeybakeypants-perfect-powers/verify_arxm30079.py`
- Exact JSON output: `submissions/solutions/ARXM-30079/artifacts/jakeybakeypants-perfect-powers/baseline_results.json`

## 1. Specification Loopholes in the Catalog Entry

1. **Truncated abstract instead of open problem statements.**  
   The catalog `statement` for `ARXM-30079` is a 350-character prefix of the arXiv abstract that breaks off mid-sentence (`"...conjecture involving..."`). It never states either actual open problem in `arXiv:2205.10163v4`:
   - **Subproblem A — Kashihara's open problem #30 (Part 2):** Does OEIS `A001292` contain any nontrivial perfect power $a^k$ ($a \ge 1, k \ge 2$) beyond $A001292(1) = 1$? (Conjectured: none.) Note also that Part 1 of Kashihara's #30 (trailing-digit probabilities $p(c) = (11-c)/55$ for $c \ne 0$, $p(0) = 1/55$) was already solved by Ripà (2011).
   - **Subproblem B — Ripà's Conjecture 3.1 (Section 3):** Does OEIS `A352991` contain any nontrivial $k$-th power $c^k$ with $k \ge 3$ beyond $A352991(1) = 1$? (Equivalently, are all nontrivial terms of `A353025` perfect squares? Section 3 also asks whether `A353025` has infinitely many squares, cubes, etc., and asks for the smallest nontrivial cube.)

2. **Conflation of already-proved paper results with the open frontier.**  
   Because the truncated catalog statement highlights *"We confirm his last conjecture up to the 100128-th term and provide a general theorem that rules out 4/9 of the candidates"*, a contributor could formalize Ripà's *already-proved* `Theorem 2.1` ($m \equiv 2, 3, 5, 6 \pmod 9$) or verify $m \le 447$ and claim a `+500` solution, while leaving the actual open frontier completely unresolved:
   - For `A001292`: all $m \ge 448$ with $m \equiv 0, 1, 4, 7, 8 \pmod 9$ ($5/9$ of residue classes, starting at `1236` digits).
   - For `A352991`: all $m \ge 22$ with $m \equiv 0, 1, 4, 7, 8 \pmod 9$ (starting at `35` digits; Ripà heuristically estimates the first cube around $10^{58}$–$10^{65}$).

3. **Trivial $n = 1$ witness loophole.**  
   Both `A001292(1) = 1` and `A352991(1) = 1` satisfy $1 = 1^k$ for every $k \ge 2$. Any formal specification that omits `1 < n` (or `1 < a`) is trivially falsified by $n = 1$ (proved formally in `ARXM30079.kashihara_without_nontrivial_guard_false` and `ARXM30079.ripa_conj_without_nontrivial_guard_false`).

4. **Nonexistent verifier and misclassified subfield.**  
   The catalog assigns `tier1_formal` / `exact_numeric_verifier` pointing to nonexistent `verifiers/pending/arxm-30079`, and classifies this elementary number theory / OEIS sequence problem under `Optimization & Operations Research` (`mathematics__optimization-operations-research`) instead of Number Theory. Moreover, an `exact_numeric_verifier` cannot establish universal non-existence over infinitely many $m$ by finite enumeration alone; it requires either a full formal proof over all $m \ge 2$ (`Lean 4` / `Coq`) or a verifiable nontrivial counterexample ($N = c^k$, $c > 1$).

5. **Reproducible errata in `arXiv:2205.10163v4` and OEIS cross-references.**  
   Exact integer verification (`verify_arxm30079.py`) and Lean 4 witnesses catch four concrete errata in the source paper and Appendix:
   - **Omitted #31 entry in Appendix table (Section 5):** The table claims to list the 42 nontrivial perfect squares in `A352991` up to $10^{16}$ (labels `1` to `42`), but jumps from label `30` (`735982641`) directly to `32` (`743816529`), listing only 41 squares and omitting `714653289 = 26733^2` (the 30th 9-digit square; `5` for $m=8$, `30` for $m=9$, `7` for $m=10$, total `42`). Verified in Lean by `ARXM30079.missing_appendix_square_witness`.
   - **Wrong $m$-attribution for `100676123^2`:** Appendix text states that `100676123^2 = 10135681742311129` (17 digits) is a permutation of $1\_2\_3\_\ldots\_16$ (which has 23 digits). In reality it is a valid disjoint permutation of $1\_2\_3\_\ldots\_13$ (`10|13|5|6|8|1|7|4|2|3|11|12|9`), proved in Lean by `ARXM30079.next_square_m13_witness`.
   - **Mathematica script #2 bug (`Conjecture 3.1` Appendix):** In `q[x_, k_, d_, m_]`, the script checks `StringContainsQ[ToString[x], ToString[i]]` on the *root* `x` instead of the *power* `y = x^k` (causing false negatives for every $m \ge 10$ even when `DigitCount[y] == d` passes), fails to reset `h = 3` per `k`, and checks only prime exponents $p \in [3, 29]$ (`Prime[2..10]`) plus `{2, 3, 5, 6, 7}^h` (missing prime exponents $31 \le p \le 109$ below $10^{33}$).
   - **Digit/exponent phrasing typos:** Theorem 2.1's proof states *"the residue modulo 9 of every perfect power belonging to A352991 cannot be 2 or 3 or 5 or 6"* (meaning $m \bmod 9 \notin \{2,3,5,6\}$, as the value itself is $\equiv 0$ or $1 \pmod 9$ by Corollary 2.2), and the OEIS `A001292` comment writes $10^{1035}$ where the paper correctly states $10^{1235}$ (`A007908(447)` has `1233` digits and `A007908(448)` has `1236` digits).

## 2. Formalized Lean 4 Baseline & Open Targets (`PerfectPowers.lean`)

The accompanying pure Lean 4 core file `PerfectPowers.lean` formalizes the definitions, loophole witnesses, and all analytic theorems already proved in `arXiv:2205.10163v4`, establishing a verified baseline so future contributors can target only the genuine open conjectures:

| Paper result / audit item | Lean declaration | Status |
|---|---|---|
| Base-10 concatenation & OEIS `A001292` / `A352991` | `concatList`, `InA001292`, `InA352991`, `A001292_subset_A352991` | Formalized + proved |
| Trivial `n = 1` loophole witnesses | `trivial_one_in_A001292`, `kashihara_without_nontrivial_guard_false`, `ripa_conj_without_nontrivial_guard_false` | Proved |
| Mod-9 congruence of concatenations | `concatList_mod_nine`, `a352991_mod_nine` | Proved |
| Exact 4/9 triangular residue characterization | `triangular_mod_nine_excluded_iff`, `triangular_mod_nine_allowed` | Proved |
| Theorem 2.1 (exclusion for `m % 9 ∈ {2,3,5,6}`) | `ripa_theorem_2_1`, `kashihara_mod_nine_excluded` | Proved |
| Corollary 2.2 (perfect powers mod 9 in `{0, 1}`) | `ripa_corollary_2_2` | Proved |
| Remark 2.1 (mod 100 and tens-digit parity) | `perfect_power_div_five_mod_100`, `perfect_power_mod_ten_six_tens_odd` | Proved |
| Appendix errata witnesses (`m=9` #31, `m=13`) | `missing_appendix_square_witness`, `next_square_m13_witness` | Proved |
| Genuine open targets (requiring `1 < n`) | `KashiharaConjecture`, `RipaConjecture3_1` | Open target `Prop`s |

## 3. Exact Numeric Baseline Verification (`verify_arxm30079.py`)

Running `python3 submissions/solutions/ARXM-30079/artifacts/jakeybakeypants-perfect-powers/verify_arxm30079.py` (Python 3.12 standard library, exact integer arithmetic, no floating-point approximation) checks in ~6.4 seconds:

- `A007908(447)` has `1233` digits; `A007908(448)` has `1236` digits (`> 10^1235`).
- All `100,127` nontrivial terms `A001292(2)..A001292(100128)` (`m = 2..447`): `200` of `446` blocks (`44,900` cyclic shifts) are excluded by `m % 9 ∈ {2, 3, 5, 6}`; the remaining `55,227` terms (`38,082` immediately ruled out by small-prime valuation `gcd(v_q) = 1`, all others verified via exact witness filters and integer `k`-th root checks) contain **0** perfect powers.
- Exact disjoint-token parser `can_partition_as_range` confirms `42` nontrivial squares in `A352991` for `m ≤ 10` (`5` at `m=8`, `30` at `m=9`, `7` at `m=10`), identifies `714653289 = 26733^2` as the missing item `#31`, confirms `100676123^2 = 10135681742311129` belongs to `m = 13` (not `m = 16`), and confirms **0** higher powers (`k ≥ 3`) for `m ≤ 13`.

## 4. Proposed Loophole-Free Specification (`ARXM-30079-B1`)

Split `ARXM-30079` cleanly into two well-defined targets (reclassifying subfield to Elementary Number Theory):
- **Track A (Kashihara's Problem #30 Part 2):** Prove `ARXM30079.KashiharaConjecture` (`∀ n, 1 < n → InA001292 n → ¬ IsPerfectPower n`) in Lean 4 with zero `sorry`/custom axioms, OR exhibit an explicit counterexample `(m, shift_index, a, k)` with `m ≥ 448`, `2 ≤ k`, `1 < a`, and exact integer equality `a^k = concat(rotate(1..m, shift_index))`.
- **Track B (Ripà's Conjecture 3.1):** Prove `ARXM30079.RipaConjecture3_1` (`∀ n, 1 < n → InA352991 n → ∀ a k, 3 ≤ k → a^k ≠ n`) in Lean 4 with zero `sorry`/custom axioms, OR exhibit an explicit counterexample `(m, perm, a, k)` with `m ≥ 22`, `3 ≤ k`, `1 < a`, `perm` a bijection of `{1..m}`, and exact integer equality `a^k = concat(perm)`.

## References
- Marco Ripà, *On some open problems concerning perfect powers*, arXiv:2205.10163v4 (<https://arxiv.org/abs/2205.10163>)
- OEIS A001292 (<https://oeis.org/A001292>), A007908 (<https://oeis.org/A007908>), A352991 (<https://oeis.org/A352991>), A353025 (<https://oeis.org/A353025>)
