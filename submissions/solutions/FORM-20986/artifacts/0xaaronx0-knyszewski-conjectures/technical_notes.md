# Lin's problem on ⌊1/T_s(n)⌋: an effective general theorem, the period structure (Hwang–Song Question 2.2), and complete formulas for s = 6, 7, 8 (and 4, 5, 9–13, 15)

Notation used throughout:

- T_s(n) = Σ_{k≥n} k^{-s}, R_s(n) = 1/T_s(n), F_s(n) = ⌊R_s(n)⌋ (s ≥ 2 and n ≥ 1 are integers).
- N := n − 1/2, x := N^{-2}. We write (a)_r = a(a+1)⋯(a+r−1) and set (s)_{-1} := 1/(s−1).
- B_m are the Bernoulli numbers and B_m(1/2) = (2^{1−m} − 1)B_m.
- m := ⌊(s−1)/2⌋, and k := 1 if s is even, k := 2 if s is odd.
- Writing **P/C/Cj** marks a statement as PROVED (full proof given here), COMPUTED (by exact rational or integer arithmetic in `verify.py`, with no floating-point decisions), or CONJECTURED.

## 0. Summary of results

1. **(P) Exact expansion with explicit remainder (Lemma 1).** For every s ≥ 2, p ≥ 1 and n ≥ 1:
   - T_s(n) = N^{1−s}/(s−1) · (Σ_{j<p} a_j N^{−2j} + η), with a_j = B_{2j}(1/2)·C(s+2j−2, 2j).
   - The remainder obeys |η| ≤ C_p N^{−2p}, where C_p = 2ζ(2p)(s−1)_{2p}/(2π)^{2p}.

   Inverting gives R_s(n) ~ Σ_j e_j N^{s−1−2j}. We define:
   - Q_s(n) := Σ_{j≤m} e_j (n−1/2)^{s−1−2j}. This is a polynomial in n with rational coefficients, and it is exactly the polynomial part of the 1/n-expansion of R_s.
   - ρ_s := e_{m+1}. The next term of the expansion is ρ_s N^{−k}. In particular the 1/n coefficient vanishes for every odd s.

   **Priority.** Q_s is not new. Lee–Park (J. Korean Math. Soc. 2020) give, for every integer s ≥ 2, a polynomial f_{s,0} with Bernoulli-number coefficients such that R_s(n) − f_{s,0}(n) → 0. Two polynomials that both differ from R_s by o(1) are equal, so f_{s,0} = Q_s. We know their result only from the abstract (§1). Lemma 1 is the standard midpoint Euler–Maclaurin expansion; the new part here is the explicit remainder constants and what is built on them.
2. **(P) Effective floor theorem for every s (Theorem 2).** Explicit constants Λ_0(s), Λ_1(s) are given such that the following hold.
   - If (n−1/2)^k > 2(m+3)(s−1)Λ_0^{m+1}·D_s, then F_s(n) = ⌊Q_s(n)⌋ whenever Q_s(n) ∉ ℤ. Here D_s is the common denominator of Q_s, and D_s divides the explicit number 2^{s−1}∏_{3≤p≤s} p^{⌊(s−1)/(p−1)⌋}.
   - When Q_s(n) ∈ ℤ, F_s(n) = Q_s(n) − [ρ_s<0] for n beyond an explicit bound.
   - ρ_s ≠ 0 is **proved for all even s**, by a 2-adic argument. For odd s it is COMPUTED for s ≤ 100.
   - For every s, some coefficient after the polynomial part is nonzero (P). So the integer case is always decided by the sign of the first nonzero later coefficient.
3. **(P) Period structure, answering Hwang–Song Question 2.2 affirmatively for every s ≥ 3 (Theorem 3, Corollary 4).**
   - Let M_s be the least modulus such that Q_s(n+M_s) − Q_s(n) ∈ ℤ for all n. Then M_s is exactly the least modulus L for which F_s(Lm+b) is, for all large n, a polynomial in m on every residue class.
   - For every prime p | s−2, v_p(M_s) = ⌊(s−2)/(p−1)⌋. In particular ∏_{p | s−2} p^{⌊(s−2)/(p−1)⌋} divides M_s, so **(s−2) | M_s**.
   - In addition, v_2(M_s) = s−2 for every even s, and v_p(M_s) ≤ ⌊(s−2)/(p−1)⌋ for every odd p. Hence every prime factor of M_s is smaller than s.
   - The class polynomials have integer coefficients for the modulus l(s−2) with l = D_s/(s−2).
   - **What was already known.** That F_s is eventually quasi-polynomial with *some* period (for example D_s) follows at once from Lee–Park's asymptotic f_{s,0} = Q_s, though not effectively, and only off the n with Q_s(n) ∈ ℤ. In the weak reading of Question 2.2 ("is F_s eventually determined by n modulo some multiple of s−2?") the answer was therefore implicit in Lee–Park. The new content is the divisibility (s−2) | M_s for the *least* period, the exact p-parts for p | s−2, and the effective version.
4. **(C, rigorous) Complete formulas for all n ≥ 1 for s = 4, …, 13 and s = 15.** Two statements hold in each case:
   - (A) F_s(n) = ⌊Q_s(n)⌋ for all n ≥ N\*_s, and N\*_s is sharp.
   - (B) F_s(n) = ⌊Q_s(n) + ρ_s (n−1/2)^{−k}⌋ for **all** n ≥ 1 except an explicit finite set X_s.

   | s | N\*_s (sharp) | # failures of (A) below N\*_s | X_s |
   |---|---|---|---|
   | 6 | **782** | 51 | {1,…,5} |
   | 7 | **25** | 17 | {1,…,7} |
   | 8 | **791 399** | 2153 | {1,…,12, 14, 16, 17, 20, 37, 39, 97} |

   For s = 6 this confirms Hwang–Song's theorem (stated for n ≥ 829) and lowers its threshold to the optimal value 782. We found no earlier treatment of s = 7 or s = 8 (or of s = 9–13, 15) in the sources we could access. Knyszewski (J. Number Theory 2022), which studies integral parts of reciprocals of Hurwitz zeta tails, could not be read and may overlap (§1).
5. **(C) Literature remark.** The s = 4 formula as quoted in the introduction of Hwang–Song is wrong for every n ≡ 1 (mod 4), n ≥ 5. For example F_4(5) = 280, while the quoted formula gives 279. A corrected version is given in §5 (paragraph s = 4).

## 1. Literature status

**Read in full.** Hwang–Song, arXiv:1709.07994v1 (2017, 7 pp., LaTeX source downloaded from arXiv). What it contains:

- **Theorem 2.1 (s = 6).** For n ≥ 829,
  f(n) = 5n^5 − (25/2)n^4 + (75/4)n^3 − (125/8)n^2 + (185/48)n − 5n_{48}/48 − ⌊(35−5n_{48})/48⌋ for even n, and
  f(n) = 5n^5 − (25/2)n^4 + (75/4)n^3 − (125/8)n^2 + (185/48)n − (5n_{48}+18)/48 − ⌊(17−5n_{48})/48⌋ for odd n.
  Here n_{48} = n mod 48.
- **How it is proved.** The method is a telescoping sandwich: 1/(p(k)+c) − 1/(p(k+1)+c) < Σ_{i=1}^{48}(48k+i)^{−6} < 1/p(k) − 1/p(k+1), with c = 0.999999999999999999. This is carried out only for the two classes n ≡ 1, 2 (mod 48), with m ≥ 18. The remaining 46 classes are said to follow "by a similar argument". The monotonicity of the auxiliary functions g and h is asserted as "a direct computation" and is not shown.
- **Appendix (s = 5).** For n ≥ 4, F_5(3m) = 324m^4−216m^3+84m^2−16m−1, F_5(3m+1) = 324m^4+216m^3+84m^2+16m−1 and F_5(3m+2) = 324m^4+648m^3+516m^2+192m+26. The proof uses the same method, with numerical values marked "≈".
- **Question 2.2 (verbatim).** "Let s ≥ 7 be an integer. Does [(Σ_{k≥n} k^{−s})^{−1}] depend on the residue of n modulo a multiple of s−2? If so, (for all but finitely many integers n,) is [(Σ_{k≥n} k^{−s})^{−1}] a polynomial in m with integer coefficients when n = l(s−2)m + b with 0 ≤ b < l(s−2) for some positive integer l?"
  The motivating examples are s = 6, l = 12 and s = 5, l = 1.

We verified (C) that the right-hand side of their Theorem 2.1 equals ⌊Q_6(n)⌋ in every residue class mod 48. Their two class polynomials also equal ⌊Q_6(48m+1)⌋ and ⌊Q_6(48m+2)⌋. Their s = 5 formula holds exactly for n ≥ 4.

**Abstracts or quotations only** (full texts are on blocked publisher sites):

- Lin, J. Inequal. Appl. 2016:32. It proves F_2 = n−1 and F_3 = 2n(n−1), and poses the problem.
- Xu, JIA 2016:132. It treats s = 4 and 5.
- Lin–Li, J. Math. Inequal. 11 (2017). It treats s = 4. We know its formula only through the quotation in Hwang–Song; see item 5 of §0.
- Kim–Song, JIA 2018. It treats s = 1/2, 1/3, 1/4. The "s = 12, 13, 14" in the OpenAlex abstract is an OCR artifact; the arXiv abstract of 1803.00221 reads 1/2, 1/3, 1/4.
- Hwang–Song, JIA 2019. It treats s = 1/p and 2/p.
- **Lee–Park, "Asymptotic behavior of the inverse of tails of Hurwitz zeta function", J. Korean Math. Soc. 57(6) (2020) 1535–1549, doi 10.4134/jkms.j190789.** Abstract read (OpenAlex): "for any positive integer s ≥ 2 and 0 ≤ a < 1, we give an algorithm for finding a simple form of f_{s,a}(n) such that lim_{n→∞} {(Σ_{k≥n}(k+a)^{−s})^{−1} − f_{s,a}(n)} = 0. We show that f_{s,a}(n) is a polynomial in n−a of order s−1. All coefficients of f_{s,a}(n) are represented in terms of Bernoulli numbers."
  - For a = 0, uniqueness gives f_{s,0} = Q_s. So **Q_s, and the non-effective statement "F_s(n) = ⌊Q_s(n)⌋ for all large n with Q_s(n) ∉ ℤ", are due to (or immediate from) Lee–Park.**
  - The abstract mentions no error bounds, thresholds, floor formulas or periods.
- **Knyszewski, "Integral parts of reciprocals of the Hurwitz zeta function and the polynomial families that arise in the study thereof", J. Number Theory 238 (2022) 779–807 (online 2021), doi 10.1016/j.jnt.2021.09.019.** OpenAlex has no abstract and no repository copy, and there is no arXiv version. The publisher and the mirrors we tried are blocked from here, so we have only the title, the OpenAlex keywords ("Hurwitz zeta function", "Bernoulli numbers", "polynomial families", "asymptotic evaluation") and its reference list (Lin 2016, Xu 2016, Lin–Li 2017, Rahman–Schmeisser *Analytic Theory of Polynomials*, a note on the n-th derivative of a product, a Bernoulli-number primer). The title suggests it treats ⌊1/ζ(s, n+a)⌋-type questions for general s via polynomial families. **It may overlap with any of our results (Theorem 2, Theorem 3, Corollary 4, the s ≥ 7 tables), and we cannot rule this out.**
- Pan–Wu, "The inverses of tails of the generalized Riemann zeta function within the range of integers", AIMS Math. 8(12) (2023) 28558–28568, doi 10.3934/math.20231461. Abstract: asymptotic polynomials for (Σ_{k≥n} k^{−r}(k+t)^{−s})^{−1}, r, s, t positive integers. Non-effective; no floor formula in the abstract.
- Pan–Wu, AIMS Math. 2024 (doi 10.3934/math.2024803). It extends this to complex parameters (B\*_{r,s,t} with lim (R − B\*) = 0), Hurwitz zeta, Re s < 0 and Dirichlet L-functions. Non-effective; no floor formula in the abstract.
- Stević, "On integer parts of the reciprocal remainders of some sums", J. Inequal. Appl. 2022:139, doi 10.1186/s13660-022-02879-w. Abstract: generalizations of the s = 2, 3 results, a short proof for ζ(3), historical remarks and links to linear difference equations. Nothing on s ≥ 4 in the abstract.
- Kuhapatanakul–Nilasinwong, Research in Mathematics 2022 (modified 2-series tails, (2k)^4 and (2k−1)^4), and Li–Yan, arXiv:2106.10001 (alternating zeta tails, s = 1, …, 4). Abstracts only; neither concerns integer s ≥ 5 for T_s.
- Xu–Zhang–Chen, J. Math. Inequal. 20(1) (2026) 1–16. We saw only the title (OpenAlex lists no abstract). Abstract snippets found by an earlier scouting pass in this session say it solves s = 4, 5 and that "the open problem has not yet been solved for s ≥ 6".

**Searches.**
- arXiv API: "reciprocal sum" with zeta, "zeta function tails", title "reciprocal sum", author Knyszewski, title words Hurwitz + tails, and abstract words reciprocal + Hurwitz + tails. The only hits were Hwang–Song 1709.07994, Kim–Song 1803.00221, Hwang–Song 1904.03060 (rational s in the critical strip), Li–Yan 2106.10001, and an unrelated paper by an author named Knyszewski.
- OpenAlex: keyword search, plus the full citation lists of Lin 2016 (17 citing works: those listed above, papers on reciprocal sums of Fibonacci and recurrence sequences and of the Mathieu series, and two unrelated items), of Lee–Park (4 citing works: the two Pan–Wu papers and two on Fibonacci reciprocal sums), and of Xu–Zhang–Chen 2026 (none).
- Outcome: apart from the possibly overlapping but unread Knyszewski 2022, **nothing found in accessible sources** gives a floor formula for integer s ≥ 7, an effective threshold valid for all s, or a treatment of Question 2.2.
- Full texts of Lee–Park, Knyszewski, Pan–Wu, Stević and Xu–Zhang–Chen are on hosts blocked from this environment (koreascience.kr, sciencedirect.com, aimspress.com, springeropen.com).

## 2. The expansion with an explicit remainder

**Lemma 1 (P).** Let s ≥ 2 and p ≥ 1 be integers, n ≥ 1 and N = n − 1/2. Then

T_s(n) = Σ_{j=0}^{p−1} B_{2j}(1/2)·(s)_{2j−1}/(2j)! · N^{1−s−2j} + E,  |E| ≤ 2ζ(2p)(s)_{2p−1} / ((2π)^{2p} N^{s+2p−1}).

Equivalently, (s−1)N^{s−1}T_s(n) = Σ_{j<p} a_j x^j + η with |η| ≤ C_p x^p, where a_j = B_{2j}(1/2)C(s+2j−2,2j) and C_p = 2ζ(2p)(s−1)_{2p}/(2π)^{2p}.

*Proof.*
1. Integral form. Since k^{−s} = Γ(s)^{−1}∫_0^∞ t^{s−1}e^{−kt}dt, summing over k ≥ n (Tonelli) and using e^{−nt}/(1−e^{−t}) = e^{−Nt}/(2 sinh(t/2)) gives
   T_s(n) = Γ(s)^{−1}∫_0^∞ t^{s−2}e^{−Nt} φ(t/2) dt, with φ(y) := y/sinh y.
2. Partial fractions. The Mittag-Leffler expansion 1/sinh y = 1/y + Σ_{k≥1}(−1)^k 2y/(y²+k²π²) gives φ(y) = 1 + 2Σ_{k≥1}(−1)^k u_k/(1+u_k) with u_k = y²/(k²π²).
3. Exact remainder. For u ≥ 0, u/(1+u) = Σ_{i=1}^{p−1}(−1)^{i−1}u^i + (−1)^{p−1}u^p/(1+u). Summing over k (all sums converge absolutely), we get for every real y
   φ(y) = Σ_{i<p} φ_i y^{2i} + r_p(y), where |r_p(y)| ≤ 2Σ_k u_k^p = 2ζ(2p)(y/π)^{2p}.
   The φ_i are the Taylor coefficients of φ. Since (t/2)/sinh(t/2) = Σ_i B_{2i}(1/2)t^{2i}/(2i)!, we have φ_i (t/2)^{2i} = B_{2i}(1/2)t^{2i}/(2i)!.
4. Integrate term by term. ∫_0^∞ t^{s−2+2j}e^{−Nt}dt = Γ(s−1+2j)/N^{s−1+2j} and Γ(s−1+2j)/Γ(s) = (s)_{2j−1}. The remainder satisfies |E| ≤ Γ(s)^{−1}∫ t^{s−2}e^{−Nt}·2ζ(2p)(t/(2π))^{2p}dt = 2ζ(2p)(s)_{2p−1}/((2π)^{2p}N^{s−1+2p}).
5. The second form follows from (s−1)(s)_{2j−1}/(2j)! = (s−1)_{2j}/(2j)! = C(s+2j−2, 2j). ∎

**Definitions.**
- Let β_j be defined by 1/(Σ_{j≥0} a_j y^j) = Σ_j β_j y^j as formal power series (a_0 = 1). Then β_j = −Σ_{i=1}^{j} a_iβ_{j−i}, so β_j depends only on a_1, …, a_j.
- e_j := (s−1)β_j and Q_s(n) := Σ_{j≤m} e_j N^{s−1−2j}. This is a polynomial in n of degree s−1 with leading coefficient s−1, because every exponent s−1−2j with j ≤ m is ≥ 0.
- ρ_s := e_{m+1}. It is the coefficient of N^{−1} for even s and of N^{−2} for odd s.

Exact values (C):
- Q_2 = n − 1/2 and ρ_2 = 1/12. Q_3 = 2n² − 2n + 1 and ρ_3 = −1/6.
- Q_6 = 5n^5 − 25/2 n^4 + 75/4 n^3 − 125/8 n^2 + 185/48 n + 25/96 and ρ_6 = 1625/192.
- Q_7 = 6n^6 − 18n^5 + 33n^4 − 36n^3 + 177/10 n^2 − 27/10 n + 75/4 and ρ_7 = −19377/200.
- Q_8 = 7n^7 − 49/2 n^6 + 637/12 n^5 − 1715/24 n^4 + 7399/144 n^3 − 1715/96 n^2 + 69685/1728 n − 65611/3456 and ρ_8 = −23764069/103680.
- Q_9 = 8n^8 − 32n^7 + 80n^6 − 128n^5 + 120n^4 − 64n^3 + (624n² − 512n − 3324)/7 and ρ_9 = 90304/21.
- `verify.py` also checks, for s ≤ 30, that Q_s agrees with the polynomial part of the direct 1/n-expansion. In that expansion the 1/n coefficient equals ρ_s for even s and is 0 for odd s.

Symmetry (P): every exponent s−1−2j has the parity of s−1, so Q_s is even in N for odd s and odd in N for even s. Hence Q_s(1−n) = (−1)^{s−1}Q_s(n).

## 3. Effective floor theorem for every s

**Lemma 2 (P, inversion with explicit bounds).** Let 0 ≤ μ ≤ p−1, A(y) = Σ_{j<p} a_j y^j, S_μ(y) = Σ_{j≤μ} β_j y^j, and γ_k = Σ_{i+j=k, i≤p−1, j≤μ} a_iβ_j.

(a) Algebraic identity: 1 − S_μ A = −Σ_{k=μ+1}^{μ+p−1} γ_k y^k. Hence, if A(x)+η > 0,
1/(A(x)+η) − S_μ(x) = −[Σ_k γ_k x^k + S_μ(x)η]/(A(x)+η).

(b) Uniform bound. Put
- σ := (s+p−3/2)/(2π), c := 1 + π²/3, z := cσ²x.

If z ≤ 1/4, then
|R_s(n) − Σ_{j≤μ} e_j N^{s−1−2j}| ≤ 2(μ+3)(s−1)·N^{s−1}·z^{μ+1}.

*Proof.*
(a) For k ≤ μ the coefficient of y^k in S_μA equals that in (Σβ_jy^j)(Σa_iy^i) = 1, because only indices ≤ k ≤ μ ≤ p−1 occur.

(b) The argument proceeds in steps.
1. Bound on a_j. |B_{2j}| = 2ζ(2j)(2j)!/(2π)^{2j}, so |a_j| ≤ 2ζ(2j)(s−1)_{2j}/(2π)^{2j}. By AM–GM, (s−1)_{2j} ≤ (s+j−3/2)^{2j}. Hence for 1 ≤ j ≤ p, |a_j| ≤ (π²/3)σ^{2j}. Likewise C_p ≤ (π²/3)σ^{2p}.
2. Majorant for β_j. By induction |β_j| ≤ b_j, where Σb_jy^j = 1/(1 − Σ_{i≥1}(π²/3)σ^{2i}y^i) = (1−σ²y)/(1−cσ²y). So b_j = c^{j−1}(c−1)σ^{2j} ≤ (cσ²)^j.
3. Termwise bounds. Put t = σ²x. Then |a_ix^i| ≤ (π²/3)t^i ≤ z^i, |β_jx^j| ≤ z^j and |γ_kx^k| ≤ (k+1)z^k. Also |S_μ| ≤ 1/(1−z) and |S_μη| ≤ z^p/(1−z) ≤ z^{μ+1}/(1−z).
4. Denominator. A+η ≥ 1 − (π²/3)t/(1−t) ≥ 1 − (π²/3)/(3+4π²/3) > 3/4, using t ≤ 1/(4c).
5. Numerator. It is at most z^{μ+1}[(μ+3)/(1−z) + z/(1−z)²] ≤ z^{μ+1}[(4/3)(μ+3) + 4/9].
6. Combining 4 and 5 gives |1/(A+η) − S_μ| ≤ (4/3)z^{μ+1}[(4/3)(μ+3)+4/9] ≤ 2(μ+3)z^{μ+1}.
7. Finally, R_s(n) = (s−1)N^{s−1}/(A+η) and (s−1)N^{s−1}S_μ(x) = Σ_{j≤μ}e_jN^{s−1−2j}. ∎

**Theorem 2 (P).** Let s ≥ 2 and set
- Λ_0 := (1+π²/3)·((s+m−1/2)/(2π))²,
- Λ_1 := (1+π²/3)·((s+m+1/2)/(2π))².

(a) Non-integer case. If N ≥ 2√Λ_0 and N^k > 2(m+3)(s−1)Λ_0^{m+1}D_s, then F_s(n) = ⌊Q_s(n)⌋ whenever Q_s(n) ∉ ℤ.

(b) Integer case. If ρ_s ≠ 0, N ≥ 2√Λ_1, N² > 2(m+4)(s−1)Λ_1^{m+2}/|ρ_s| and N^k > 2|ρ_s|, then F_s(n) = Q_s(n) − [ρ_s < 0] whenever Q_s(n) ∈ ℤ.

(c) Denominator bound. D_s divides 𝔇_s := 2^{s−1}∏_{3≤p≤s, p prime} p^{⌊(s−1)/(p−1)⌋}. So (a) holds for every N with N ≥ 2√Λ_0 and N > (2(m+3)(s−1)Λ_0^{m+1}𝔇_s)^{1/k} (strict inequality, since D_s ≤ 𝔇_s and (a) needs N^k > 2(m+3)(s−1)Λ_0^{m+1}D_s). This is a closed-form effective threshold.

*Proof.*

(a) Apply Lemma 2 with μ = m and p = m+1. Then σ = (s+m−1/2)/(2π), z = Λ_0/N² ≤ 1/4, and N^{s−1}z^{m+1} = Λ_0^{m+1}N^{−k}. So |R_s − Q_s| < 1/D_s. If Q_s(n) ∉ ℤ, its distance to ℤ is at least 1/D_s, so ⌊R_s⌋ = ⌊Q_s⌋.

(b) Apply Lemma 2 with μ = m+1 and p = m+2. Then |R_s − Q_s − ρ_sN^{−k}| ≤ 2(m+4)(s−1)Λ_1^{m+2}N^{−k−2} < |ρ_s|N^{−k}. Hence R_s − Q_s has the sign of ρ_s and absolute value < 2|ρ_s|N^{−k} < 1.

(c) We bound the valuations of the coefficients.
- Odd primes. By von Staudt–Clausen, v_p(B_{2j}) ≥ −1, with equality only if (p−1) | 2j. The factor 2^{1−2j}−1 is a p-unit or better, and the binomial coefficient is an integer. So v_p(a_j) ≥ −1, and a_j can have p in its denominator only when h := (p−1)/2 divides j. β_j is a sum over compositions of j of ±∏a_{k_i}, and a composition of j has at most ⌊j/h⌋ parts divisible by h. Hence **v_p(β_j) ≥ −⌊2j/(p−1)⌋** (★).
- p = 2. For j ≥ 1, 4^j a_j = 2B_{2j}(1−2^{2j−1})C(s+2j−2,2j), and 2B_{2j} is a 2-adic unit. So 4^j a_j ∈ ℤ_2, and therefore **4^jβ_j ∈ ℤ_2** (★★).
- Assembling Q_s. For p odd, (n−1/2)^d has p-integral coefficients. For p = 2 they have v_2 ≥ −d. With 2j ≤ s−1 the bound on D_s follows. ∎

**Proposition 2.1 (P): ρ_s ≠ 0 for every even s; indeed v_2(β_{s/2}) = −s.**

*Proof.*
1. Reduce mod 2. By (★★), 4^jβ_j mod 2 is the coefficient of y^j in 1/Σ_k C(s−2+2k, 2k)y^k over 𝔽_2, since 4^ka_k ≡ C(s+2k−2,2k) mod 2.
2. Lucas' theorem. For even s, C(s−2+2k,2k) ≡ C((s−2)/2 + k, k) mod 2. Hence Σ_k C(s−2+2k,2k)y^k ≡ (1−y)^{−s/2}.
3. Invert. Therefore 4^jβ_j ≡ C(s/2, j) mod 2, and at j = s/2 this is 1. ∎

For odd s the same computation gives 4^jβ_j ≡ C((s−1)/2, j) mod 2, which vanishes at j = (s+1)/2. So the argument does not decide odd s.

**Proposition 2.2 (P).** For every s ≥ 2, not all e_j with j > m vanish.

*Proof.*
1. Suppose they all vanish. Lemma 2 with arbitrary μ gives R_s(n) = Q_s(n) + O(N^{−K}) for every K.
2. Since T_s(n) − T_s(n+1) = n^{−s}, the rational function n^{−s} − 1/Q_s(n) + 1/Q_s(n+1) is O(n^{−K}) for every K, so it vanishes identically.
3. Poles give a contradiction. The right side, n^{−s}, has a pole of order s at 0. The left side, 1/Q_s(n) − 1/Q_s(n+1), has only poles of order ≤ deg Q_s = s−1. ∎

So in Theorem 2(b) one may always replace ρ_s by the first nonzero e_j (j > m), with the exponent N^{s−1−2j} and Lemma 2 with μ = j. This yields the floor in the integer case for all large n, for every s.

**Computed (C):**
- ρ_s ≠ 0 and sign(ρ_s) = (−1)^{⌊(s−1)/2⌋} for 2 ≤ s ≤ 100 (verify.py); an exploratory run extends this to s ≤ 130.
- Q_s takes integer values only in the following cases, among the s checked (s ≤ 13; for s = 12 all residues were checked): always for s = 3, and for s = 9 exactly when n ≡ 3, 5 (mod 7).

**Conjecture (Cj).** sign(ρ_s) = (−1)^{⌊(s−1)/2⌋} for all s ≥ 2. In particular ρ_s ≠ 0 for odd s.

The uniform constants are crude. At the 33 sample points of verify.py §6 (2 ≤ s ≤ 12, three n each, near the smallest admissible n), the actual error |R_s − Q_s| is between 4.5·10^{−6} and 5.7·10^{−2} times the bound of Theorem 2(a), and the ratio falls as s grows. The per-s constants K_s in §5 (Method, step 1) are sharper: they are computed with the exact a_j, β_j and γ_k in Lemma 2(a).

## 4. The period, and the answer to Hwang–Song Question 2.2

Let M_s be the least M ≥ 1 with Q_s(n+M) − Q_s(n) ∈ ℤ for all n ∈ ℤ. Then M_s | D_s, and M_s = ∏_p p^{f_p}, where f_p is the least f such that Q_s(n+p^f) − Q_s(n) ∈ ℤ_{(p)} for all n.

*Proof (P).*
1. Subgroups. For a prime p let H_p := {h ∈ ℤ : Q_s(n+h) − Q_s(n) ∈ ℤ_{(p)} for all n ∈ ℤ}, and let H := {h ∈ ℤ : Q_s(n+h) − Q_s(n) ∈ ℤ for all n ∈ ℤ}.
   - H_p is a subgroup of ℤ. It contains 0, and for h, h′ ∈ H_p we have Q(n+h+h′) − Q(n) = [Q((n+h)+h′) − Q(n+h)] + [Q(n+h) − Q(n)] ∈ ℤ_{(p)} and Q(n−h) − Q(n) = −[Q((n−h)+h) − Q(n−h)] ∈ ℤ_{(p)}.
   - The same argument shows H is a subgroup.
2. H_p contains p^{v_p(D_s)}. Write Q_s(n) = Σ_i q_i n^i, so v_p(q_i) ≥ −v_p(D_s). For any h, (n+h)^i − n^i ∈ hℤ, so for h = p^{v_p(D_s)} every term q_i((n+h)^i − n^i) is p-integral. Hence H_p = p^{f_p}ℤ with f_p ≤ v_p(D_s), and f_p is the least f with p^f ∈ H_p. For p ∤ D_s, f_p = 0.
3. H is the intersection. A rational number is an integer iff it lies in ℤ_{(p)} for every p. So H = ∩_p H_p = ∩_p p^{f_p}ℤ = (∏_p p^{f_p})ℤ, and therefore M_s = ∏_p p^{f_p}.
4. M_s | D_s. Step 2 with h = D_s shows D_s ∈ H. ∎

verify.py §2 also confirms by brute force, for s ≤ 16, that the least divisor M of D_s with Q_s(n+M) − Q_s(n) ∈ ℤ equals ∏_p p^{f_p}.

**Theorem 3 (P).** Let s ≥ 3.
(i) For every odd prime p, v_p(M_s) ≤ ⌊(s−2)/(p−1)⌋, with equality when p | s−2.
(ii) If s is even, v_2(M_s) = s−2.
(iii) Consequently ∏_{p | s−2} p^{⌊(s−2)/(p−1)⌋} divides M_s. In particular (s−2) | M_s, because p^e | s−2 implies 1 + e(p−1) ≤ p^e ≤ s−2. Moreover every prime factor of M_s is less than s.

*Proof of (ii).*
1. Change of variable. Let u = 2n−1, which is odd. By (★★), Q_s(n) = 2^{1−s}G(u), where G(u) = (s−1)Σ_{j<s/2} γ_j u^{s−1−2j} ∈ ℤ_2[u] and γ_j = 4^jβ_j ≡ C(s/2, j) mod 2 (Prop. 2.1).
2. Taylor expansion. Q_s(n+h) − Q_s(n) = 2^{1−s}Σ_{r≥1}(2h)^r G^{(r)}(u)/r!, and G^{(r)}/r! ∈ ℤ_2[u].
3. The derivative is odd. For odd u, G′(u) ≡ Σ_{j<s/2} γ_j ≡ Σ_{j<s/2}C(s/2, j) = 2^{s/2} − 1 ≡ 1 (mod 2), because s−1 and s−1−2j are odd.
4. Valuation. The r = 1 term has valuation exactly 1 + v_2(h), and all other terms have larger valuation. So v_2(Q_s(n+h) − Q_s(n)) = v_2(h) − (s−2) for every n. This is ≥ 0 iff v_2(h) ≥ s−2.

*Proof of (i).* Let p be odd and h = (p−1)/2. Since 1/2 is a p-adic unit, write Q_s(n) = P(N) with P(X) = Σ_{j≤m} e_j X^{s−1−2j}, and let N run over ℤ_p. The nonconstant terms have j ≤ j\* := ⌊(s−2)/2⌋. Put q\* := ⌊(s−2)/(p−1)⌋, which equals ⌊2j\*/(p−1)⌋; when s is odd this uses (p−1) ∤ (s−2).
1. Upper bound. By (★), p^{q\*}·(nonconstant part of P) ∈ ℤ_p[X]. For H = p^{q\*}, (N+H)^d − N^d ∈ Hℤ_p[N], so P(N+H) − P(N) ∈ ℤ_p. Hence f_p ≤ q\*.
2. The coefficient a_h when p | s−2, s−2 = pt. a_h = B_{p−1}(1/2)·C(s+p−3, p−1). We have pB_{p−1} ≡ −1 (von Staudt–Clausen) and 2^{2−p} − 1 ≡ 1 (Fermat) mod p. By Lucas, C(pt+p−1, p−1) ≡ C(t,0)C(p−1,p−1) = 1. So p·a_h ≡ −1 (mod p).
   By Kummer's theorem this binomial coefficient is a p-unit iff p | s−2. This is exactly where s−2 enters.
3. Exact valuation of β_{q\*h}. A composition of q\*h with q\* parts that have p in the denominator must be (h, …, h). So p^{q\*}β_{q\*h} ≡ (−p a_h)^{q\*} ≡ 1 (mod p), i.e. v_p(β_{q\*h}) = −q\*.
   The corresponding exponent is d\* = s−1−q\*(p−1) = r+1, with r := s−2−q\*(p−1) ∈ [0, p−2]. So 1 ≤ d\* ≤ p−1.
4. The reduced polynomial. Let f ∈ 𝔽_p[X] be the reduction of p^{q\*}·(nonconstant part of P). Its coefficient of X^{r+1} is (s−1)·1 ≡ 1 (as s ≡ 2). All its monomials have degree in [1, r+1] ⊂ [1, p−1]: a monomial X^{s−1−2j} survives only if ⌊j/h⌋ = q\*. So f is a nonzero polynomial of degree r+1 < p with no constant term. Since 1 ≤ r+1 ≤ p−1, the leading coefficient of f′ is r+1 ≢ 0. So f′ ≠ 0 has degree ≤ p−2 < p and does not vanish identically on 𝔽_p.
5. Case q\* ≥ 2. Take H = p^{q\*−1}. Then
   p^{q\*}(P(N+H) − P(N)) = H·p^{q\*}P′(N) + Σ_{r≥2}H^r·(p-integral) ≡ p^{q\*−1}f′(N̄) (mod p^{q\*}),
   because 2(q\*−1) ≥ q\*. Choosing N̄ with f′(N̄) ≠ 0 gives v_p(P(N+H) − P(N)) = −1. So f_p > q\*−1.
6. Case q\* = 1 (equivalently s−2 = p). Here pP(N+1) − pP(N) ≡ f(N̄+1) − f(N̄) (mod p). If this vanished for all N̄ ∈ 𝔽_p, then f would be constant on 𝔽_p. That is impossible for a polynomial of degree between 1 and p−1. So f_p ≥ 1. ∎

**Corollary 4 (P; answer to Question 2.2).** Let s ≥ 3. By Theorem 2 together with Prop. 2.2, there is an effective N(s) such that for n ≥ N(s):

F_s(n) = Q_s(n) − φ_s(n),  where φ_s(n) = {Q_s(n)} if Q_s(n) ∉ ℤ, and φ_s(n) = [ρ′_s < 0] if Q_s(n) ∈ ℤ.

Here ρ′_s is the first nonzero e_j with j > m; ρ′_s = ρ_s for even s, and for odd s ≤ 100. φ_s(n) ≡ Q_s(n) (mod 1) depends only on n mod M_s. Hence:

(a) Exact set of good moduli. F_s is, for all large n, a polynomial in m on every class n = Lm + b if and only if M_s | L.
   - (⇐) is clear.
   - (⇒): φ_s is bounded, so on each class it must be eventually constant. Then Q_s(n+L) − Q_s(n) ∈ ℤ for all large n, hence (Newton interpolation) for all n.

   By Theorem 3, M_s is always a multiple of s−2, and the p-part of M_s is exactly p^{⌊(s−2)/(p−1)⌋} for every p | s−2. So **the first part of Question 2.2 has a positive answer for every s ≥ 3**, and the residue dependence cannot be reduced below a multiple of ∏_{p|s−2}p^{⌊(s−2)/(p−1)⌋}.
(b) Integer coefficients. For L a multiple of D_s, F_s(Lm+b) = [Q_s(b) − φ_s(b)] + Σ_{r≥1} m^r L^r Q_s^{(r)}(b)/r! ∈ ℤ[m]. Since (s−2) | M_s | D_s, the second part of Question 2.2 also has a positive answer, with l = D_s/(s−2).
   The least modulus L_s giving integer coefficients is COMPUTED: L_s = M_s for 2 ≤ s ≤ 16, except L_7 = 10 = 2M_7. So for s = 7 one needs l = 2.

**How Question 2.2 is read, and what is new.**
- Weak reading: "is F_s eventually determined by n modulo some multiple of s−2, with polynomial class formulas?" Once one knows that F_s is eventually a quasi-polynomial with some period P, this is trivially true (take P(s−2)). That eventual quasi-polynomial structure follows non-effectively from Lee–Park's f_{s,0} = Q_s (§1), at least on the n with Q_s(n) ∉ ℤ. So in this reading the answer was implicit in the 2020 literature, though nobody had stated it.
- Strong reading, which we adopt: "is the *intrinsic* modulus, the least period M_s, a multiple of s−2?" This is what Theorem 3 proves, together with the exact p-parts p^{⌊(s−2)/(p−1)⌋} for p | s−2.
- Integer-coefficient part. Integer coefficients for the modulus l(s−2) with l = D_s/(s−2) (part (b)) is elementary once D_s is known. The value L_s of the least such modulus is computed only for s ≤ 16.

COMPUTED values (s: D_s / M_s / L_s):
- 4: 8/4/4; 5: 9/3/3; 6: 96/48/48; 7: 20/5/10; 8: 3456/1728/1728; 9: 7/7/7;
- 10: 512/256/256; 11: 3888/648/648; 12: 460800/230400/230400; 13: 330/55/55;
- 14: 29859840/14929920/14929920; 15: 22464/11232/11232; 16: 1605632/802816/802816.

In particular l = M_s/(s−2) = 12 (s=6), 2 (s=7, with L_7 = 10), 288 (s=8), 1 (s=9), 32 (s=10), 72 (s=11). Theorem 3 (i)–(iii), the identity p^{q\*}β_{q\*h} ≡ 1, and the 2-adic congruences are additionally COMPUTED for all s ≤ 70 (and s ≤ 130 in an exploratory run).

## 5. Complete formulas for all n ≥ 1 (s = 4, …, 13, 15)

### Method (all steps exact)

1. **Sharp per-s error constant.** Fix n_1 = max(30, 3s), N_1 = n_1 − 1/2 and p = m+4. Lemma 2(a) with the exact coefficients, |η| ≤ C_p x^p, ζ(2p) ≤ 1 + 2^{−2p} + 2^{1−2p}/(2p−1), and a Machin enclosure of π gives a rational K_s such that |R_s(n) − Q_s(n) − ρ_sN^{−k}| ≤ K_s N^{−k−2} for all N ≥ N_1. Examples: K_6 = 36.452, K_7 = 645.835, K_8 = 1775.54.
2. **Small n (n < n_1).** F_s(n) is computed from a rational enclosure of T_s(n), namely an exact partial sum plus the Lemma 1 tail at a cutoff, with p up to 40.
3. **n ≥ n_1.** We have F_s(n) = ⌊Q_s(n)⌋ + ⌊z + E⌋, with z = r_b/D_s + ρ_sN^{−k}, b = n mod M_s, r_b = D_s{Q_s(b)} and |E| ≤ K_sN^{−k−2}.
   - Whenever ⌊z−δ⌋ = ⌊z+δ⌋ (δ = K_sN^{−k−2}), the value is certified by integer arithmetic.
   - Otherwise ("near-tie") step 2 is applied to that n.
   - Two enumeration strategies are run. They share the primitives (Q_s, K_s and the enclosure of step 2), so they guard against logic errors in the enumeration, not against errors in those primitives:
     - (a) Enumerating every n up to the point beyond which |ρ_s|N^{−k} + δ is smaller than every gap r_b/D_s or 1 − r_b/D_s. Beyond that point the class formula provably holds.
     - (b) Enumerating up to the point where |ρ_s|N^{−k} + δ < 1/2, and then treating each residue class analytically. Along a class the status "exception / undecided / fine" is monotone once 3K_s/N² < |ρ_s|.
     - Both strategies were run and agree for s = 4–11 and 13. **For s = 12 and 15 only strategy (b) was run** in verify.py, since (a) would need about 9·10^10 and 10^6 enumerated values respectively.
4. **Independent cross-check (verify.py §9).** A second pipeline shares no primitive with steps 1–3 except exact Fraction arithmetic. It uses:
   - Bernoulli numbers from the Akiyama–Tanigawa algorithm;
   - Q_s and ρ_s by inverting the 1/n expansion;
   - a π-free enclosure of T_s(n) by the integer-point Euler–Maclaurin formula with remainder bound |R| ≤ 2|B_{2q}|(s)_{2q−1}/((2q)! K^{s+2q−1}) (DLMF 2.10.1).

   It reproduces the following exactly:
   - every failure list (n, F_s(n) − ⌊Q_s(n)⌋) and every X_s ∩ [1, n_end) for s = 4–9, 11, 13 over the whole enumeration range of strategy (a), which is 799 649 values for s = 8;
   - X_s ∩ [1, 40000) and the failure count there for s = 10, X_s ∩ [1, 40000) for s = 12 and 15, and all larger elements of X_s pointwise;
   - the behaviour at N\*_s − 1 (fails) and N\*_s (holds) for all 11 values of s.

   The analytic tail constant K_s of step 1 is only checked against this second pipeline at sample points (n_1 ≤ n ≤ 10^7). Its correctness rests on the proof of Lemma 2(a) and Lemma 1.

### Results (C, rigorous)

| s | M_s | k | ρ_s | N\*_s | #{n < N\*_s : F_s(n) ≠ ⌊Q_s(n)⌋} | \|X_s\| |
|---|---|---|---|---|---|---|
| 4 | 4 | 1 | −9/16 | 2 | 1 | 0 |
| 5 | 3 | 2 | 88/27 | 4 | 3 | 2 |
| 6 | 48 | 1 | 1625/192 | 782 | 51 | 5 |
| 7 | 5 | 2 | −19377/200 | 25 | 17 | 7 |
| 8 | 1728 | 1 | −23764069/103680 | 791 399 | 2153 | 19 |
| 9 | 7 | 2 | 90304/21 | 173 | 89 | 18 |
| 10 | 256 | 1 | 9947691/1024 | 4 973 591 | 72 933 | 109 |
| 11 | 648 | 2 | −6272105275/23328 | 12 127 | 1159 | 57 |
| 12 | 230400 | 1 | −8174397636823/13824000 | 90 826 611 147 | 7 604 921 | 315 |
| 13 | 55 | 2 | 1241340612/55 | 32 620 | 10 096 | 196 |
| 15 | 11232 | 2 | −330304268200781/134784 | 1 105 505 | 95 128 | 665 |

How to read the table:
- (A) F_s(n) = ⌊Q_s(n)⌋ for all n ≥ N\*_s, and this fails at n = N\*_s − 1.
  - For s = 9 the classes n ≡ 3, 5 (mod 7), where Q_9(n) ∈ ℤ, are included. There ρ_9 > 0, so F_9 = Q_9.
  - For n ≥ N\*_s, F_s(n) = Q_s(n) − r_b/D_s with b = n mod M_s. On n = L_s m + b this is a polynomial in m with integer coefficients.
- (B) F_s(n) = ⌊Q_s(n) + ρ_s(n−1/2)^{−k}⌋ for all n ≥ 1 except n ∈ X_s. All X_s are listed in `data/Xs.txt`.

Size of N\*_s. To leading order, n fails exactly when |ρ_s|N^{−k} exceeds the gap r_b/D_s (for ρ_s < 0) or 1 − r_b/D_s (for ρ_s > 0). So N\*_s ≈ (|ρ_s|D_s/r_min)^{1/k}, where r_min is the least r_b > 0 (ρ_s < 0) or the least D_s − r_b (ρ_s > 0).
- For 6 ≤ s ≤ 15 (s ≠ 14), N\*_s − 1/2 lies within a factor (0.95, 1.001) of this prediction (C, verify.py §8).
- r_min = 1, 3, 1, 1, 1, 7, 3, 7, 45 for s = 6, …, 13, 15.
- So even s have N\*_s of order |ρ_s|D_s/r_min, and odd s of order (|ρ_s|D_s/r_min)^{1/2}.

### The cases s = 6, 7, 8 explicitly

**s = 6 (C).**
- For every n ≥ 6: F_6(n) = ⌊Q_6(n) + 1625/(96(2n−1))⌋, with Q_6 as in §2. The formula fails exactly for n = 1, …, 5, where F_6 = 0, 57, 582, 2887, 9786.
- For every n ≥ 782: F_6(n) = ⌊Q_6(n)⌋ = Q_6(n) − r_b/96, with b = n mod 48. Here (r_0, …, r_47) = (25, 71, 45, 91, 65, 15, 85, 35, 9, 55, 29, 75, 49, 95, 69, 19, 89, 39, 13, 59, 33, 79, 53, 3, 73, 23, 93, 43, 17, 63, 37, 83, 57, 7, 77, 27, 1, 47, 21, 67, 41, 87, 61, 11, 81, 31, 5, 51). These are all 48 odd residues mod 96, each once.
- This is exactly Hwang–Song's Theorem 2.1, now proved for all n ≥ 782. It is false at n = 781, where F_6(781) = ⌊Q_6(781)⌋ + 1.
- The 51 values n < 782 with F_6(n) = ⌊Q_6(n)⌋ + 1 (for n ≥ 7) are listed in `data/s6.txt`.

**s = 7 (C; first case of Question 2.2).**
- Q_7(n) = 6n^6 − 18n^5 + 33n^4 − 36n^3 + 177/10 n^2 − 27/10 n + 75/4. Its fractional part is 3/4, 3/4, 3/20, 19/20, 3/20 for n ≡ 0, 1, 2, 3, 4 (mod 5).
- For every n ≥ 8: F_7(n) = ⌊Q_7(n) − 19377/(50(2n−1)²)⌋. The formula fails for n = 1, …, 7, where F_7 = 0, 119, 1862, 12573, 54069, 175597, 471118.
- For every n ≥ 25: F_7(n) = ⌊Q_7(n)⌋. This fails at n = 24.
- The exceptions n < 25 are n = 1–12, 14, 17, 19, 22, 24. For them F_7(n) < ⌊Q_7(n)⌋, by exactly 1 when n ≥ 10.
- Integer-coefficient form (l = 2, L = 10), valid for n = 10m+b ≥ 25:
  - b=0: 6000000m^6 − 1800000m^5 + 330000m^4 − 36000m^3 + 1770m^2 − 27m + 18
  - b=1: 6000000m^6 + 1800000m^5 + 330000m^4 + 36000m^3 + 1770m^2 + 27m + 18
  - b=2: 6000000m^6 + 5400000m^5 + 2130000m^4 + 468000m^3 + 59370m^2 + 4041m + 132
  - b=3: 6000000m^6 + 9000000m^5 + 5730000m^4 + 1980000m^3 + 390570m^2 + 41535m + 1870
  - b=4: 6000000m^6 + 12600000m^5 + 11130000m^4 + 5292000m^3 + 1427370m^2 + 206829m + 12579
  - b=5: 6000000m^6 + 16200000m^5 + 18330000m^4 + 11124000m^3 + 3817770m^2 + 702243m + 54072
  - b=6: 6000000m^6 + 19800000m^5 + 27330000m^4 + 20196000m^3 + 8425770m^2 + 1881297m + 175599
  - b=7: 6000000m^6 + 23400000m^5 + 38130000m^4 + 33228000m^3 + 16331370m^2 + 4291911m + 471120
  - b=8: 6000000m^6 + 27000000m^5 + 50730000m^4 + 50940000m^3 + 28830570m^2 + 8719605m + 1100905
  - b=9: 6000000m^6 + 30600000m^5 + 65130000m^4 + 74052000m^3 + 47435370m^2 + 16230699m + 2317461

  With modulus 5 the class polynomials are integer-valued but not integer-coefficient.

**s = 8 (C).**
- For every n ≥ 1 except X_8 = {1, …, 12, 14, 16, 17, 20, 37, 39, 97}: F_8(n) = ⌊Q_8(n) − 23764069/(51840(2n−1))⌋.
- For every n ≥ 791 399: F_8(n) = ⌊Q_8(n)⌋ = Q_8(n) − r_b/3456, with b = n mod 1728. The table of r_b is in `data/s8.txt`.
- This fails at n = 791 398 and at 2152 other n. The full list is in `data/s8.txt`. For n > 215 each of them has F_8(n) = ⌊Q_8(n)⌋ − 1.

**s = 9 (C).** For every n ≥ 173, F_9(n) = 8n^8 − 32n^7 + 80n^6 − 128n^5 + 120n^4 − 64n^3 + ⌊(624n² − 512n − 3324)/7⌋. This fails at n = 172. Here M_9 = L_9 = 7 = s−2, so l = 1, as in s = 5.

**s = 4 (C).** For n ≥ 2, F_4(2m) = 24m^3 − 18m^2 + ⌊(15m−3)/2⌋ and F_4(2m−1) = 24m^3 − 54m^2 + ⌊3(116m−33)/8⌋; at n = 1, F_4(1) = 0. The odd-n formula quoted by Hwang–Song, 24m^3 − 54m^2 + ⌊3(58m−17)/4⌋, differs from this exactly when m is odd, i.e. n ≡ 1 (mod 4), n ≥ 5. (Their even-n formula is correct.) We cannot tell whether the error is in the original Lin–Li paper or only in the quotation.

## 6. What is proved, what is computed, and what is missing

**PROVED for all s.**
- Lemma 1 (exact expansion with remainder), Lemma 2 and Theorem 2 (explicit effective threshold).
- ρ_s ≠ 0 for even s (Prop. 2.1).
- Existence of a first nonzero later coefficient (Prop. 2.2).
- Theorem 3 and Corollary 4, which give a positive answer to both parts of Hwang–Song Question 2.2. The sharper fact is that the p-part of the minimal period is p^{⌊(s−2)/(p−1)⌋} for every p | s−2.

**Relation to the literature.**
- The polynomial Q_s and the non-effective eventual statement F_s = ⌊Q_s⌋ (off integer values) are due to, or immediate from, Lee–Park 2020.
- What we add, as far as the accessible literature shows:
  - explicit constants and thresholds (Lemma 2, Theorem 2);
  - the treatment of integer values of Q_s (Props. 2.1, 2.2);
  - the exact p-adic structure of the least period (Theorem 3), and hence (s−2) | M_s;
  - the complete all-n tables with sharp thresholds for s = 4–13 and 15.
- Knyszewski (JNT 2022) could not be read and may overlap with any of these.

**COMPUTED (rigorous, exact arithmetic).**
- All values of Q_s, ρ_s, D_s, M_s and L_s listed above.
- Complete determinations for all n ≥ 1 for s = 4, …, 13 and s = 15, including the sharp thresholds N\*_s and the exception sets X_s.
- Consistency checks of the theorems for s ≤ 70 or 100.

**CONJECTURED.**
- sign(ρ_s) = (−1)^{⌊(s−1)/2⌋}, so ρ_s ≠ 0, for all odd s. This only matters for odd s with Q_s(n) ∈ ℤ for some n, and even then Prop. 2.2 keeps Theorem 2 valid with the first nonzero later coefficient.
- Observed but unproved: v_2(β_{(s+1)/2}) = −(s+1)/2 for s ≡ 3 (mod 4), s ≤ 40.

**Missing or limits.**
1. The uniform threshold in Theorem 2 is explicit but very crude, roughly (cs)^{s}·𝔇_s. Sharp thresholds were computed only for s ≤ 13 and s = 15.
   - For s = 14 and s ≥ 16 the same certified procedure applies. Its cost is ≈ 2|ρ_s| enumerated values for even s (≈ 10^8 for s = 14), plus M_s residue classes, and it was not run.
2. We did not prove that Q_s(n) ∉ ℤ for general s. Integer values do occur, for s = 3 and s = 9.
3. We could not read the full texts of Lin 2016, Xu 2016, Lin–Li 2017, Lee–Park 2020, Knyszewski 2022, Pan–Wu 2023/2024, Stević 2022 or Xu–Zhang–Chen 2026. Our statements about them rest on abstracts (none exists for Knyszewski) and on Hwang–Song's quotations. In particular, priority for Theorems 2–3 and for the s ≥ 7 tables is claimed only relative to what we could read.
4. The analytic tail constant K_s (§5, step 1) is computed by one implementation only. The second pipeline checks it at sample points, and it rests on the proofs of Lemmas 1–2. For s = 12 and 15 the enumeration used one strategy only, (b).

## 7. Reproduction

- Command: `python3 verify.py > verify_output.txt` (stdlib only, Python ≥ 3.8; about 100 s here, of which 60 s is the independent s = 8 scan in §9).
- It prints 81 `[OK]` lines and ends with `ALL CHECKS PASSED`.
- It writes `data/s6.txt`, `data/s7.txt`, `data/s8.txt` (residue tables and the complete exception lists) and `data/Xs.txt`.
- The exploratory scripts used during the work are in `work/` (core.py, rig.py, allN.py, explore*.py). They are not needed for verification.
- A non-rigorous cross-check with mpmath's Hurwitz zeta at 300 digits agrees with every sharp threshold N\*_s (values at N\*_s − 1 and N\*_s).
- `dl/rev/` holds the OpenAlex and arXiv records used for the revised literature section (§1). `work/oa_show.py` prints them (run with `python3 -I`).

## 8. Response to referees

Both referees re-derived the proofs and reproduced every computed number with independent code. The revision changes no mathematical result. It changes the literature status, two proofs' level of detail, and some wording. Point by point:

**Referee 1 (proof).**
1. *Lee–Park 2020 and Pan–Wu 2023 missing.* Accepted. Both are now cited (§1), Q_s is credited to Lee–Park (§0 item 1, §6), and the novelty list is reworded.
2. *M_s = ∏ p^{f_p} too terse.* Accepted. §4 now gives the subgroup proof the referee suggests: H_p is a subgroup of ℤ containing p^{v_p(D_s)}, and H = ∩H_p. verify.py §2 adds a brute-force check of minimality over the divisors of D_s for s ≤ 16.
3. *Theorem 2(c) needs a strict inequality.* Accepted and fixed.
4. *Dangling "Theorem 4" and the unsupported ratio claim.* Accepted.
   - The reference now points to §5, Method, step 1.
   - verify.py §6 now prints the ratios: 4.5·10^{−6} to 5.7·10^{−2} at its 33 sample points, and the text quotes exactly that range.
   - The referee's maximum of about 0.064 came from a wider stress test over all admissible (μ, p), which is consistent with these numbers.
5. *"Two independent implementations" overstated.* Accepted. They are now called two enumeration strategies with shared primitives (§5). In addition, verify.py §9 adds a genuinely independent second pipeline: Akiyama–Tanigawa Bernoulli numbers, the 1/n expansion, and a π-free integer-point Euler–Maclaurin enclosure. This pipeline reproduces the full enumerations for s = 4–9, 11 and 13, and the partial checks for s = 10, 12 and 15 listed in §5, Method, step 4. The tail constant K_s is only sample-checked.
6. *N\*_s ≈ |ρ_s|D_s is off by r_min.* Accepted. §5 now states N\*_s ≈ (|ρ_s|D_s/r_min)^{1/k}, and verify.py §8 checks that it is accurate to within a factor (0.95, 1.001) for 6 ≤ s ≤ 15, s ≠ 14.

**Referee 2 (compute).**
1. *Lee–Park, Knyszewski, Pan–Wu 2023 and Stević 2022 missing.* Accepted, and all four are now cited.
   - We fetched their OpenAlex records ourselves (dl/rev/). Knyszewski has no abstract, no repository copy and no arXiv version, and its publisher is blocked here. We list it explicitly as possibly overlapping with everything new here.
   - "First results for s ≥ 7" and "nothing on Question 2.2" are now "not found in accessible sources; Knyszewski 2022 not read".
   - One nuance. Lee–Park's o(1) statement gives F_s = ⌊Q_s⌋ eventually only on the n with Q_s(n) ∉ ℤ. When Q_s(n) ∈ ℤ, which happens for s = 3 and s = 9, deciding F_s needs the sign of the first nonzero later coefficient (Prop. 2.1/2.2, Theorem 2(b)). So "eventual quasi-polynomial behaviour for every s" needs slightly more than Lee–Park's abstract states, although it is a small step.
2. *Q2.2 reading.* Accepted. Corollary 4 now has a paragraph "How Question 2.2 is read, and what is new". It says the weak reading was implicit in Lee–Park, and that the new content is (s−2) | M_s with the exact p-parts.
3. *ρ_s ≠ 0 for odd s only computed.* Agreed. The caveat is kept unchanged.
4. *s = 12, 15 rest on one enumeration strategy.* Accepted. This is now stated in §5 and §6.
   - Strategy (a) cannot be run for s = 12 (about 9·10^10 values).
   - The independent pipeline of §9 checks X_s ∩ [1, 40000), all larger elements of X_s, and the threshold pair N\*_s − 1, N\*_s for s = 12 and 15.

We found no point on which a referee is mathematically wrong.
