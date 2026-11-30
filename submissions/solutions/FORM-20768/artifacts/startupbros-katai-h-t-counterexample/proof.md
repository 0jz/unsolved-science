# Counterexample to Kátai's Conjectures 1 and 2 (H_t, bounded t)

Source: I. Kátai, "Open problems originated in our research work with Zoltán Daróczy",
Publ. Math. Debrecen 2009 (doi:10.5486/pmd.2009.4342), §3.

## The problem, verbatim

> Let t_0 = 1, t_ν ∈ C (ν = 1, ...) be bounded, t = (t_0, t_1, ...). Let l^1 be the linear space of the sequences b ∈ C^∞ for which Σ_ν |b_ν| < ∞. The scalar product of a bounded sequence c and a b ∈ l^1 is defined by cb = bc = Σ_{ν=0}^∞ b_ν c_ν. Let H_t = {b ∈ l^1 | σ^l(b)t = 0, l = 0, 1, 2, ...}. [...] R(z) = t_0 + t_1 z + ... , |t_ν| be bounded. [...] Conjecture 1. H̄_t^(e) = H_t. [...] Conjecture 2. Assume that R(z) ≠ 0 in |z| < 1. Then H_t = {0}.

(σ is the left shift, σ(c) = (c_1, c_2, ...). H_t^(e) is the span of the elementary solutions b_ν = ν^j ρ^ν for roots ρ of R, |ρ|<1; its closure is H̄_t^(e).)

Prior work credited: I. Kátai, "Open problems originated in our research work with Zoltán Daróczy",
Publ. Math. Debrecen 2009, doi:10.5486/pmd.2009.4342.

## Answer (both conjectures are false as stated)

Take t_n = [z^n] R(z), R(z) = exp(-2z/(1-z)). Then t_0 = 1, t is bounded, R has no zero in |z|<1,
and H_t ≠ {0}. So Conjecture 2 fails. R has no roots, so H_t^(e) = {0} ≠ H_t, and Conjecture 1
fails for this t. (The conjecture allows arbitrary bounded t; nothing in the statement restricts t
to Rényi–Parry data. If the authors meant only such t, this does not address that reading.)

## Proof

**Notation.** w(z) = (1+z)/(1-z), Re w > 0 on the disc D. S(z) = e^{-w(z)} is a singular inner
function (|S| = 1 a.e. on T, S(0) = e^{-1}) and R = e·S since w = 1 + 2z/(1-z). So R ∈ H^∞, |R| ≤ e,
R(0) = 1, R ≠ 0 on D, and |t_n| ≤ ‖R‖_{H^2} ≤ e (Cauchy–Schwarz): t is bounded. 

**Step 1: reformulation.** For b ∈ l^1 put f = Σ conj(b_n) z^n ∈ H^2 (Wiener algebra). Then
σ^l(b)t = Σ_v b_{v+l} t_v = ⟨z^l R, f⟩_{H^2}. Thus b ∈ H_t iff f ⊥ z^l R for all l ≥ 0, iff f ⊥ R·P for all
polynomials P, iff f ⊥ S H^2 (polynomials are dense in H^2 and multiplication by R is bounded), iff
f ∈ K_S := H^2 ⊖ S H^2. Hence H_t ≠ {0} iff K_S contains a nonzero f with absolutely summable
Taylor coefficients.

**Step 2: an explicit f.** Fix M = 6 and φ(s) = s^M(1-s)^M ≥ 0 on [0,1]. Define, for z ∈ D,

  F(z) = ∫_0^1 φ(s) e^{-s w(z)} ds,   f(z) = F(z)/(1-z).

*Decay of F.* Since φ^{(j)}(0) = φ^{(j)}(1) = 0 for j < M, M integrations
by parts give, for Re x ≥ 0 and N ≤ M, ∫φ e^{-sx} ds = x^{-N} ∫ φ^{(N)} e^{-sx} ds, so
|F(z)| ≤ C |w(z)|^{-N}, and also |F| ≤ ‖φ‖_1. The same holds for F_1(x) := ∫ s φ(s) e^{-sx} ds
(this is -d/dx of ∫φe^{-sx}; its integrand sφ also vanishes to order M at 0 and 1... order M at 1,
order M+1 at 0), so |F_1| ≤ C|w|^{-N}.

*Size near z = 1.* On D, |w| = |1+z|/|1-z| ≥ (2-|1-z|)/|1-z|, so |w| ≥ 1/|1-z| when |1-z| ≤ 1.
Hence |F| ≤ C|1-z|^N there, and F is bounded on D everywhere.

*f is smooth enough.* f' = F_z/(1-z) + F/(1-z)², with F_z = -w'(z) F_1(w) and w'(z) = 2/(1-z)²,
so |f'| ≤ C|1-z|^{-3}|F_1| + C|1-z|^{-2}|F|·... ≤ C|1-z|^{N-3} (N=6: bounded) for |1-z| ≤ 1,
and f' is bounded on {|1-z| ≥ 1} since F, F_1 are bounded. So f' ∈ H^∞ ⊂ H^2, i.e. Σ n²|f_n|² < ∞,
and by Cauchy–Schwarz Σ|f_n| ≤ |f_0| + (Σ n²|f_n|²)^{1/2}(Σ n^{-2})^{1/2} < ∞. So f ∈ Wiener algebra.

*f ≠ 0.* For real x > 0, F = ∫φ e^{-sx}ds > 0 (φ ≥ 0, φ ≢ 0), so f ≠ 0.

**Step 3: f ∈ K_S.** Let h ∈ H^2. Using |S| = 1 a.e. on T and 1/(1-z̄) = -z/(1-z) on T,

 ⟨S h, f⟩ = ∫_T S h conj(f) dm = -∫_T h(z) · z/(1-z) · G(z) dm

G(z) = ∫_0^1 φ(s) e^{-(1-s) w(z)} ds = ∫_0^1 φ(1-u) e^{-u w(z)} du, where Fubini applies
because everything is bounded. φ(1-u) = φ(u) has the same boundary vanishing, so G is bounded
analytic and |G| ≤ C|1-z|^N near 1 (Step 2 argument), hence G/(1-z) ∈ H^∞. Then z h G/(1-z) ∈ H^2 ⊂ H^1 and
its mean over T equals its value at 0, which is 0. So f ⊥ S H^2 and f ∈ K_S.

(Here the boundary value of f on T is the nontangential limit, fine since f ∈ Wiener algebra, and the
identity conj(e^{-s w}) = e^{-s·conj(w)} = e^{+s w} on T, since Re w = 0 on T\{1}, was used.)

**Step 4.** b_n := conj(f_n) = f_n (real) is a nonzero element of l^1 with σ^l(b)t = 0 for all l ≥ 0.
So H_t ≠ {0} although R has no zero in D. ∎

## Calibration

R = 1-z/2 (root outside D) admits no nonzero l^1 solution, R = 1-2z has the elementary solution
(1/2)^ν.

The proof is Steps 1-4, which are analytic and were not formalized in Lean.
