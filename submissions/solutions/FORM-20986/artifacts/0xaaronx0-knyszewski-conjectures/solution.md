# FORM-20986: Lin's problem was solved in 2022; proofs and a disproof for the conjectures that remain

**Catalog source.** S.-W. Xu, B. Zhang, C.-P. Chen, *On an open problem concerning the reciprocal sum related to the
Riemann zeta-function*, J. Math. Inequal. 20 (2026) 1–16, doi:10.7153/jmi-2026-20-01 (read in full).
Their open problem, from Lin (J. Inequal. Appl. 2016:32): *is there an explicit computational formula for
⌊(Σ_{k≥n} k^{−s})^{−1}⌋ for integers s ≥ 4?* They solve s = 4, 5 and write that s ≥ 6 is unsolved "as far as we know".
They cite neither Hwang–Song nor Knyszewski.

## 0. Summary

**Spec issue (the posed problem is already solved).** F. Knyszewski, *Integral parts of reciprocals of the Hurwitz zeta
function and the polynomial families that arise in the study thereof*, J. Number Theory 238 (2022) 779–807
(doi:10.1016/j.jnt.2021.09.019; author's manuscript read in full) answers Lin's question for **every** integer s ≥ 2.

* **Theorem 1.** For every m ≥ 1, ⌊1/ζ(m+1, n)⌋ = ⌊Ξ_m(n)⌋ − c_m(n) for all n ≥ N_m. Here Ξ_m is an explicit
  polynomial and c_m ∈ {0,1} is an explicit τ_m-periodic correction.
* **Theorem 4.** It gives a practical way to compute N_m in each case.
* **Corollaries 1, 2 and 10.** These give complete formulas for s = 7 (all n ≥ 25), s = 9 and s = 6 (all n ≥ 830).

For s = 6, see also Hwang–Song (arXiv:1709.07994; n ≥ 829). Open PR #2339 additionally proves the s = 6 formula of
Xu–Zhang–Chen (Remark 4.2) for every n, in Lean.

**What remains open** are the conjectures in §12 of Knyszewski's paper about the quasiperiods τ_m. Conjecture 1 is his
refinement of the conjecture of Hwang and Song that the formula depends on n modulo a multiple of s − 2. This
submission settles most of them:

| Knyszewski §12 | status after this submission |
|---|---|
| Conj. 1, first half: (m−1) \| τ_m (= Hwang–Song's conjecture) | **PROVED for all m ≥ 2** (Theorem A) |
| Conj. 1, second half: m ∤ τ_m | computed true for m ≤ 59 |
| Conj. 2(1): ν_p(τ_{p(p−1)k+1}) = pk, all primes p | **PROVED** (Theorem B) |
| Conj. 2(2): ν_p(τ_{p(p−1)k+p+1}) = pk+1, p > 2 | **PROVED** (Theorem B) |
| Conj. 2(3): ν_2(τ_{4k+2}) = 2k−1 | computed true for m ≤ 59 |
| Conj. 2(4), first half: ν_5(τ_{20k+11}) = 5k+2 | **PROVED** (Theorem B) |
| Conj. 2(4), second half: ν_5(τ_{20k+16}) = 5k+2 | **FALSE for every k ≥ 0**: the value is 5k+3 (Theorem B). Knyszewski's table entry τ_16 = 382725 is wrong; the correct value is 1913625 = 3^7·5^3·7 |
| Conj. 3: K_m = 2⌊m/2⌋+2 | **PROVED for odd m** (Theorem C); for even m it is equivalent to ρ_{m+1} ≠ 0, computed for m ≤ 99 |
| Conj. 4: sign of ξ_{K_m}(m) | computed true for m ≤ 99 |
| Conj. 5: zeros of Ξ_m on the critical line | not studied |

We also give a closed-form effective threshold for every s, which makes Knyszewski's Theorem 1 fully effective
(Theorem D). Finally, we give complete all-n formulas with sharp thresholds for s = 4–13 and 15 (§6).

Status labels used below: **PROVED** means a complete proof is given here or in `technical_notes.md`. **COMPUTED** means
exact arithmetic by the attached scripts.

## 1. Notation; Ξ_m is our Q_s

Let s ≥ 2, m = s − 1, T_s(n) = ζ(s, n) = Σ_{k≥n} k^{−s} and N = n − 1/2.

* **Knyszewski's definitions.** By his Lemma 1 and Definition 1, the terms mξ_k(m)·n^{m−k} (k ≥ 0) are the terms of
  the asymptotic expansion of 1/ζ(m+1, n) in powers of n. By Definitions 2 and 3:
  * Ξ_m(x) = Σ_{k≤m} mξ_k(m) x^{m−k} is its polynomial part;
  * τ_m = min{d ≥ 1 : d·mξ_k(m) ∈ ℤ for 0 ≤ k ≤ m−1} is the common denominator of the non-constant coefficients;
  * K_m = min{k > m : ξ_k(m) ≠ 0}.
* **Our notation** (`technical_notes.md` §2–§4).
  * Q_s(n) is the polynomial part of the expansion of 1/T_s(n). By uniqueness of asymptotic expansions, **Ξ_{s−1} = Q_s**.
  * M_s is the least M ≥ 1 with Q_s(n+M) − Q_s(n) ∈ ℤ for all n ∈ ℤ.
  * In the midpoint variable, 1/T_s(n) ~ (s−1)N^{s−1}Σ_{j≥0} β_j N^{−2j}.
  * ρ_s is the first coefficient after the polynomial part: of N^{−1} for even s, of N^{−2} for odd s.
* **Checks.** `knyszewski_check.py` [2] confirms Ξ_m = Q_{m+1} against Knyszewski's displayed Ξ_1, …, Ξ_8. Check [3]
  confirms his τ-table for m ≤ 15. Q_s is computed by two independent expansions that agree for s ≤ 60 (check [1]).

## 2. M_s divides τ_{s−1} (Lemma K1, PROVED)

Write Q_s(x) = Σ_i q_i x^i and d = τ_{s−1}, so that d·q_i ∈ ℤ for every i ≥ 1. For every n ∈ ℤ,

  Q_s(n+d) − Q_s(n) = Σ_{i≥1} q_i((n+d)^i − n^i).

Each (n+d)^i − n^i lies in dℤ, so each term is an integer. Hence d is a period of Q_s mod 1. The periods form a subgroup
of ℤ (`technical_notes.md` §4, step 1), and M_s generates it. So M_s | τ_{s−1}. ∎

## 3. Theorem A: (s − 2) | τ_{s−1} for every s ≥ 3 (PROVED)

This is Knyszewski's Conjecture 1, first half ((m−1) | τ_m for all m ≥ 2). It is also the conjecture of Hwang and Song.

*Proof.*
1. `technical_notes.md` Theorem 3(iii) proves ∏_{p | s−2} p^{⌊(s−2)/(p−1)⌋} | M_s. That proof uses von Staudt–Clausen,
   Lucas, Kummer and a 2-adic Taylor argument; it was refereed twice independently and re-derived line by line.
2. Since 1 + e(p−1) ≤ p^e, every prime power p^e ∥ s−2 satisfies e ≤ ⌊(s−2)/(p−1)⌋. Hence (s−2) | M_s.
3. Lemma K1 gives M_s | τ_{s−1}. ∎

So the "minimal quasiperiod" (Knyszewski's term) of the formula is itself a multiple of s − 2. This is stronger than
the conjecture.

## 4. Theorem B: exact valuations of τ (PROVED)

**Lemma K2 (upper bounds).** For s ≥ 3:

* (a) v_p(τ_{s−1}) ≤ ⌊(s−2)/(p−1)⌋ for every odd prime p;
* (b) v_2(τ_{s−1}) ≤ s − 2.

*Proof.*

(a) Let P(X) = (s−1)Σ_{j≤m'} β_j X^{s−1−2j}, so that Q_s(n) = P(n − 1/2). By the valuation bound (★) of
`technical_notes.md` §3(c), v_p(β_j) ≥ −⌊2j/(p−1)⌋. The non-constant terms have j ≤ j* = ⌊(s−2)/2⌋, and
⌊2j*/(p−1)⌋ = ⌊(s−2)/(p−1)⌋ =: q*. For odd s this uses (p−1) ∤ (s−2). So p^{q*}·(non-constant part of P) lies in
ℤ_p[X]; this is step 1 of the proof of Theorem 3(i). Now substitute X = n − 1/2; since 1/2 ∈ ℤ_p, the result lies in
ℤ_p[n]. Remove the constant term. This gives p^{q*}(Q_s(n) − Q_s(0)) ∈ ℤ_p[n], that is, v_p(τ_{s−1}) ≤ q*.

(b) By (★★) of `technical_notes.md` §3(c), 4^jβ_j ∈ ℤ_2. Hence Q_s(n) = 2^{1−s}G(u) with u = 2n − 1 and
G(u) = (s−1)Σ_j 4^jβ_j u^{s−1−2j} ∈ ℤ_2[u]. Then

  G(2n−1) − G(−1) = Σ_{r≥1} (2n)^r G^{(r)}(−1)/r!,

and G^{(r)}/r! ∈ ℤ_2[u], so this lies in 2n·ℤ_2[n]. Therefore 2^{s−2}(Q_s(n) − Q_s(0)) ∈ ℤ_2[n]. ∎

**Theorem B.** For s ≥ 3:

* (i) If p is an odd prime with p | s−2, then v_p(τ_{s−1}) = ⌊(s−2)/(p−1)⌋.
* (ii) If s is even, then v_2(τ_{s−1}) = s − 2.

*Proof.* For the lower bounds, Lemma K1 gives M_s | τ_{s−1}, and `technical_notes.md` Theorem 3(i)–(ii) gives
v_p(M_s) = ⌊(s−2)/(p−1)⌋ and v_2(M_s) = s−2. The upper bounds are Lemma K2. ∎

**Consequences for Knyszewski's Conjecture 2.** Here m = s − 1, so s − 2 = m − 1.

* **2(1) holds for every prime p and k ≥ 0.** Here m = p(p−1)k + 1, so s − 2 = p(p−1)k. For k = 0 we have τ_1 = 1. For
  k ≥ 1 we have p | s−2, so:
  * for odd p, Theorem B(i) gives ν_p = ⌊p(p−1)k/(p−1)⌋ = pk;
  * for p = 2, s = 2k+2 is even and Theorem B(ii) gives ν_2 = s − 2 = 2k.
* **2(2) holds for every prime p > 2 and k ≥ 0.** Here s − 2 = p((p−1)k+1), so p | s−2, and
  ⌊(s−2)/(p−1)⌋ = pk + ⌊p/(p−1)⌋ = pk + 1.
* **2(4), first half, holds.** Here s − 2 = 20k + 10, so 5 | s−2, and ⌊(20k+10)/4⌋ = 5k + 2.
* **2(4), second half, is false for every k ≥ 0.** Here s − 2 = 20k + 15, so 5 | s−2, and Theorem B(i) gives
  ν_5(τ_{20k+16}) = ⌊(20k+15)/4⌋ = 5k + 3, not 5k + 2.
  * **Counterexample k = 0.** Xi_16 = Q_17 has the coefficient 18293842095104/637875 at n^3, with
    637875 = 3^6·5^3·7, and 690228660002624/1913625 at n^2.
  * So τ_16 = 1913625 = 3^7·5^3·7. Knyszewski's table gives 382725 = 3^7·5^2·7, which is wrong by a factor of 5.
  * The coefficients of Q_17 are confirmed numerically: |1/ζ(17, 10^{12}) − Q_17(10^{12})| = 3.34·10^{−13}
    (`knyszewski_check.py` [6], mpmath at 450 digits).
  * The conjectured "5k+2" was evidently read off the erroneous table entry.

## 5. Conjectures 3 and 4 (Theorem C, PROVED for odd m)

The coefficient of n^{−1} in the n-expansion equals the coefficient of N^{−1} in the N-expansion, because
c/N^k = c·n^{−k}(1 − 1/(2n))^{−k} contributes only to n^{−k}, n^{−k−1}, …. Similarly, the coefficient of n^{−2}
equals that of N^{−2} plus half that of N^{−1}.

* **Even s (odd m).** mξ_{m+1}(m), the n^{−1} coefficient, equals ρ_s. `technical_notes.md` Prop. 2.1 proves ρ_s ≠ 0 for
  every even s (indeed v_2(β_{s/2}) = −s). Hence K_m = m+1 = 2⌊m/2⌋+2. So **Conjecture 3 holds for every odd m**. ∎
* **Odd s (even m).** Only even powers of N occur, so the n^{−1} coefficient vanishes and the n^{−2} coefficient is ρ_s.
  Hence K_m = m+2 = 2⌊m/2⌋+2 if and only if ρ_s ≠ 0. `verify_lin.py` checks ρ_s ≠ 0 for s ≤ 100 (COMPUTED). The general
  case stays open.
* **Conjecture 4.** sign ξ_{K_m}(m) = sign ρ_s, and Knyszewski's criterion (positive iff m ≡ 0, 1 mod 4) is exactly
  sign ρ_s = (−1)^{⌊(s−1)/2⌋}. This is COMPUTED for s ≤ 100 (m ≤ 99) and stays open.

## 6. Theorem D (effective threshold) and complete formulas

* **Theorem D, PROVED** (`technical_notes.md` Theorem 2). For every s ≥ 2, ⌊1/T_s(n)⌋ = ⌊Q_s(n)⌋ whenever Q_s(n) ∉ ℤ
  and n exceeds a closed-form threshold. The threshold is given explicitly from the denominator bound
  D_s | 2^{s−1}∏_{3≤p≤s} p^{⌊(s−1)/(p−1)⌋}. An analogous explicit statement covers the integer values.
  * Knyszewski's Theorem 1 gives N_m only by existence.
  * His Theorem 4 is a criterion to be checked case by case.
* **Complete formulas, COMPUTED** (`technical_notes.md` §5, `verify_lin.py`, `data/`). For s = 4–13 and 15 there are
  complete formulas for all n ≥ 1 and the sharp threshold beyond which ⌊1/T_s(n)⌋ = ⌊Q_s(n)⌋:

  | s | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 15 |
  |---|---|---|---|---|---|---|---|---|---|---|---|
  | threshold | 2 | 4 | 782 | 25 | 791399 | 173 | 4973591 | 12127 | 90826611147 | 32620 | 1105505 |

  The rigorous decisions use exact rationals.
  * s = 7 (n ≥ 25) agrees with Knyszewski's Corollary 1.
  * s = 6 (782) is also in PR #2339.
  * Knyszewski's Corollary 10 for s = 6 states n ≥ 830; the true threshold is 782, and the formula fails at n = 781.

## 7. Reproduction (Python 3, standard library)

    python3 knyszewski_check.py 60   # < 1 min; checks [1]-[5]; [6] runs only if mpmath is installed
    python3 verify_lin.py            # about 100 s; 81 checks; Theorem 3 for s <= 70, rho_s for s <= 100, all formulas

Outputs are stored in `knyszewski_check_output.txt` (run with mpmath, so [6] is included) and
`verify_lin_output.txt`. Each ends with ALL CHECKS PASSED.

## 8. Literature read, and caveats

* **Read in full:**
  * the catalog source (Xu–Zhang–Chen 2026);
  * Knyszewski's author manuscript (revised version, the one linked from PR #2339);
  * Hwang–Song, arXiv:1709.07994.
* **Read as abstracts only:** Lee–Park (J. Korean Math. Soc. 2020), which has Q_s without effective bounds, and Lin 2016.
* **No earlier proof found.** I found no work that proves any of Knyszewski's §12 conjectures. This was checked through
  OpenAlex citations of Knyszewski and Lin 2016, and arXiv searches.
* **Journal version not seen.** The published JNT version of Knyszewski was not seen. If its table or conjecture
  numbering differs from the manuscript, the references above refer to the manuscript.
* **`technical_notes.md`** is the refereed working note behind Theorems 2 and 3. It was written before Knyszewski's
  paper could be read, so its literature and novelty paragraphs are superseded by §0 and §8 here. Its mathematics is
  unaffected.
