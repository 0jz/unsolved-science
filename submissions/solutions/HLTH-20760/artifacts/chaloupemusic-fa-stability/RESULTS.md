# HLTH-20760: local stability of the FA endemic point, proved for n = 1 and for the paper's SAIRS-FA example

**Source.** Avram, Adenane, Halanay, Symmetry 14(5):995 (2022), arXiv 2205.03700.
- The Remark after Lemma 1 (`SAIR2.tex`) conjectures that the endemic point of the "first approximation" (FA)
  model is locally asymptotically stable whenever R0 > 1.
- The authors say that the order-four Routh-Hurwitz computation for SAIRS "seemed to exceed our machine power".
- Related results by the same group, arXiv 2605.24629, give a Lyapunov function only for one susceptible class
  without feedback. FA has two non-infection compartments, S and R, with vaccination γs and waning γr, so it is
  not covered there.

**Result.** For the FA model with Λ > 0 and R0 > 1, the endemic point is locally asymptotically stable in two cases:
1. **n = 1:** SIRS with vaccination, waning and disease deaths; 3 variables (i, s, r).
2. **SAIRS-FA, the paper's main example (n = 2):** infection matrix A = [[−γe, 0], [ei, −γ]],
   α = (er, γ) with er = γe − ei, B = (βe, βi), and deaths δ ≥ 0 on the I class; 4 variables (e, i, s, r).

In both cases every parameter other than Λ and R0 is any nonnegative value.

**Not proved:**
- general n;
- other n = 2 structures, for example a non-triangular A;
- the full (non-FA) model with the quadratic δ·i terms;
- Λ = 0;
- global stability.

We found no prior proof in the sources above. Say "no prior proof found", not "first".

## Method
Write R0 = 1 + ρ with ρ > 0. The endemic point is solved exactly.
- **Contact rates (n = 2).** They are parametrised by weights x, y ≥ 0:
  - β_e = x·T/((x+y)v2) and β_i = y·T/((x+y)e_i);
  - T = R0·v0·v1·v2/(Λ+γr);
  - v0 = Λ+γr+γs, v1 = Λ+γe, v2 = Λ+γ+δ.
- **Hurwitz conditions.**
  - Order 3: c1 > 0, c3 > 0 and c1c2 − c3 > 0.
  - Order 4: a1, a3, a4 > 0 and H3 = a3(a1a2 − a3) − a1²a4 > 0, which also forces H2 = a1a2 − a3 > 0.
- **Certificate.** Each quantity is a ratio of two polynomials in the parameters and ρ whose coefficients are
  **all positive integers**, so it is strictly positive whenever Λ > 0 and ρ > 0.

| Case | Quantity | Numerator terms (denominator terms) |
|---|---|---|
| n = 1 | c1, c2, c3, c1c2 − c3 | 22, 37, 9, 239 |
| n = 2 | a1 | 169 (28) |
| n = 2 | a2 | 391 (28) |
| n = 2 | a3 | 505 (28) |
| n = 2 | a4 | 27 (1) |
| n = 2 | H2 | 8,053 (234) |
| n = 2 | H3 | 126,819 (1,116), degree 21 |

For n = 1, c3 = Λρ(Λ+γ+δ)(Λ+γr+γs), consistent with the determinant law.

The boundaries x = 0 (β_e = 0), y = 0 (β_i = 0), γr = 0, γs = 0, er = 0, γ = 0 and δ = 0 are all covered. Some
monomial survives in every numerator and denominator there; only Λ = 0 or ρ = 0 makes a numerator vanish.

## Files
- `n1.py`, `n2.py`: the sympy derivation that produced the certificates. The n = 2, δ > 0 run takes about 44 min.
- `cert_n1.json`, `cert_n2d0.json` (δ = 0), `cert_n2.json` with `cert_n2_H3num_part0.json` and `part1.json`.
  - The H3 numerator is split into two parts to keep each file under 2 MB.
  - The verifier reassembles the parts and checks the sha256 of the original:
    3f5dfc6d8f3a3c2eaae7f2660b2e11a726204bdab8130fffee0dac3ef92b4a8e.
- `verify_cert.py`, which uses only the standard library (json and fractions). It checks two things:
  1. every coefficient is a positive integer;
  2. at 40 exact rational points per file, numerator/denominator equals the Hurwitz quantity computed directly
     from the Jacobian at the endemic point. The endemic point is checked to be an exact fixed point first.
- `independent_n1.py`, `independent_n2.py`: an independent derivation by a separate contradicter, with its own
  Jacobian and its own fixed point, never using the paper's formula.

**Reproduce:**
- `python3 -I -B verify_cert.py cert_n1.json cert_n2d0.json cert_n2.json` (about 35 s; stdlib only).
- For a full re-derivation: `pip install sympy`, then `python3 independent_n2.py`. H3 takes about 33 min.

## Verification record
- The independent contradicter re-derived every quantity with its own sympy code. Its numerators and denominators
  are **exactly equal** to the certificate polynomials, for n = 1 and for n = 2 with δ > 0, H3 included.
- The contradicter also compared the certificate with sympy's own characteristic polynomial at 220 random exact
  points (78 of them with some zero parameters). All matched.
- It found the model to match the LaTeX: `SAIR1.tex` l.336-343 and the Lemma at l.351.
- Six mutant certificates were all rejected: a sign flip, a coefficient +1, a dropped term, a doubled denominator.
- The orchestrator re-ran `verify_cert.py` on all three certificates, and a mutated reassembled certificate failed
  the sha256 check.
- An exact-arithmetic hill-climb (22,285 restarts, 1.37 M exact evaluations) found no point where a Hurwitz
  quantity changes sign.

## Paper errata found along the way (exact checks)
- **Missing factor Λ in the endemic-point lemma.** In eq. `endSA` (`SAIR1.tex`), the (e, i) vector should read
  K·(v2, ei) with K = Λ(Λ+γr)/(Λ·v3 + γr·δ·ei)·(1 − 1/R0), where v3 = (v1+γr)v2 + γr·ei.
  - The printed second and third lines both lack the factor Λ.
  - Only the final form Λ(R0−1)v0v1v2/(…) is correct, so the lemma is internally inconsistent.
- **Sign of the determinant (already reported in PR #1787).** Lemma `l:id` (`SAIR2.tex`) prints
  Det J_ee = Λv0v1v2(1 − R0). The correct value is Λv0v1v2(R0 − 1).
