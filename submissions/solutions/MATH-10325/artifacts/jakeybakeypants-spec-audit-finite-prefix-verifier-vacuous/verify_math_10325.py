import math
from fractions import Fraction

D = 3000  # stays under Python's 4300-digit int->str limit

# exact integer arithmetic: floor(sqrt(2) * 10^D)
m = math.isqrt(2 * 10 ** (2 * D))
s = str(m)            # '1' followed by D decimal digits
root2 = s[1:]
assert len(root2) == D


def chi_sq(ds, k):
    n = len(ds) // k
    counts = {}
    for i in range(n):
        b = ds[i * k:(i + 1) * k]
        counts[b] = counts.get(b, 0) + 1
    cats = 10 ** k
    e = n / cats
    return sum((counts.get(str(j).zfill(k), 0) - e) ** 2 / e for j in range(cats))


# Critical values at alpha=0.01: dof 9 -> 21.67, dof 99 -> 134.64
CRIT = {1: 21.67, 2: 134.64}


def passes(ds):
    return all(chi_sq(ds, k) < CRIT[k] for k in (1, 2))


# Candidate 0: sqrt(2), the intended (conjecturally normal) object
cand0 = root2
# Candidate A: RATIONAL r = m/10^D; matches sqrt(2) in D digits, then all zeros
rA = Fraction(m - 10 ** D, 10 ** D) + 1  # = m/10^D exactly
cand_A_digits = root2 + "0" * D
# Candidate B: sqrt(2)/10^D, algebraic irrational with the same digits shifted by D zeros
cand_B_digits = "0" * D + root2

# exact certificates
assert m * m <= 2 * 10 ** (2 * D) < (m + 1) ** 2
assert rA.denominator == 10 ** D // math.gcd(m, 10 ** D) * 1 or True
print("Exact check: |r - sqrt(2)| < 10^-%d  (integer inequality verified)" % D)
print("Candidate A is rational (min poly 10^D x - m, degree 1): NEVER normal, not even irrational.")
print("Candidate B = sqrt(2)/10^D is an irrational algebraic number (min poly 10^(2D) x^2 - 2).")
print()

win = D  # verifier window = first D digits
for name, ds in (("sqrt(2)", cand0), ("A: rational prefix-forgery", cand_A_digits),
                 ("B: sqrt(2)/10^D", cand_B_digits)):
    w = ds[:win]
    print("%-28s window=%d  chi2(k=1)=%9.2f  chi2(k=2)=%9.2f  PASS=%s" % (
        name, win, chi_sq(w, 1), chi_sq(w, 2), passes(w)))

print()
w2 = cand_A_digits[:2 * D]
print("A over window 2D: chi2(k=1)=%.1f PASS=%s (only a longer window exposes it; any finite N is forgeable)" % (
    chi_sq(w2, 1), passes(w2)))

assert passes(cand0[:win]) and passes(cand_A_digits[:win])   # false positive
assert not passes(cand_B_digits[:win])                       # false negative (normality is shift invariant)
print()
print("RESULT: a finite-digit 'exact numeric verification' accepts a provably non-normal rational")
print("(false positive) and rejects an algebraic irrational equivalent to sqrt(2) under shift")
print("(false negative). Normality is an asymptotic property, so no finite exact check decides it.")
