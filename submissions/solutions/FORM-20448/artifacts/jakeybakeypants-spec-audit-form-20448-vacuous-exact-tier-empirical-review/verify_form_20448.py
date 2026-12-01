import random
from fractions import Fraction

# FORM-20448: a literature review of behavioural profiling for smartphone security,
# catalogued as tier1_formal / exact_numeric_verifier ("zero approximation").
# Behavioural profiling is an empirical, statistical task (FAR / FRR / EER on
# sampled sensor data). The spec names no theorem, no dataset, no population
# distribution and no held-out protocol. An exact-arithmetic check on a fixed
# dataset can therefore be passed by a memoriser that has no generalisation.

def sample(rng, n, mu):
    return [round(rng.gauss(mu, 1.0), 6) for _ in range(n)]

# Stand-in for the "submitted" evaluation set (fixed, contributor-chosen)
rng = random.Random(20448)
genuine = sample(rng, 500, 0.0)
memo = set(genuine)
impostor = [x for x in sample(rng, 500, 1.0) if x not in memo]

def memoriser(x):
    return x in memo

def count(fn, xs):
    return sum(1 for x in xs if fn(x))

# Exact rational arithmetic, zero approximation, on the contributor's own data
far_fit = Fraction(count(memoriser, impostor), len(impostor))
frr_fit = Fraction(len(genuine) - count(memoriser, genuine), len(genuine))
print("Memoriser on submitted set: FAR =", far_fit, " FRR =", frr_fit)
assert far_fit == 0 and frr_fit == 0   # an exact-zero error rate passes the stated criterion

# Fresh data from the SAME distributions (no held-out protocol in the spec)
rng2 = random.Random(777)
gen2 = sample(rng2, 5000, 0.0)
imp2 = sample(rng2, 5000, 1.0)
far_new = Fraction(count(memoriser, imp2), len(imp2))
frr_new = Fraction(len(gen2) - count(memoriser, gen2), len(gen2))
print("Memoriser on fresh data:   FAR = %.4f  FRR = %.4f" % (float(far_new), float(frr_new)))

# Honest one-threshold detector (accept if x < 0.5); Bayes EER ~ 0.3085 for d'=1
honest = lambda x: x < 0.5
far_h = Fraction(count(honest, imp2), len(imp2))
frr_h = Fraction(len(gen2) - count(honest, gen2), len(gen2))
print("Honest detector fresh:     FAR = %.4f  FRR = %.4f" % (float(far_h), float(frr_h)))
print("Honest detector on submitted set: FAR = %.4f FRR = %.4f" % (
    count(honest, impostor) / len(impostor),
    (len(genuine) - count(honest, genuine)) / len(genuine)))

# The memoriser 'beats' the information-theoretic floor (~0.31) on the verified set
# but is useless in deployment (FRR near 1).
assert float(frr_new) > 0.95
assert float(far_h) > 0.2 and float(frr_h) > 0.2

# The 'exact numeric' check also has no target: any self-consistent claim passes.
def exact_numeric_verifier(claimed, recomputed):
    return Fraction(claimed) == Fraction(recomputed)

print("Verifier accepts self-computed claim 0/1 == 0/1:", exact_numeric_verifier(Fraction(0, 1), far_fit))
assert exact_numeric_verifier(Fraction(0, 1), far_fit)

print("RESULT: exact-zero 'verification' is reached by a non-generalising memoriser; "
      "tier1_formal/exact_numeric_verifier does not fit this empirical, statistical problem.")
