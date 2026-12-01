import math
import random

# Stdlib-only demonstration (no numpy needed).
# FORM-21407 is a 2016 empirical computational-chemistry benchmark paper (HSP90 binding-affinity
# prediction in D3R GC2015 using docking / MM-GBSA / QM-MM / FEP). The catalog pairs it with
# tier1_formal + exact_numeric_verifier + 'zero approximation'. Data below are SYNTHETIC stand-ins
# for experimental dG values (kcal/mol); the point is the structure of the spec, not the dataset.

rng = random.Random(21407)
N = 180
ref = [rng.gauss(-7.5, 1.2) for _ in range(N)]  # stand-in for 'experimental' affinities


def rmse(a, b):
    return math.sqrt(sum((x - y) ** 2 for x, y in zip(a, b)) / len(a))


def kendall_tau_a(a, b):
    c = d = 0
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            s = (a[i] - a[j]) * (b[i] - b[j])
            if s > 0:
                c += 1
            elif s < 0:
                d += 1
    return (c - d) / (len(a) * (len(a) - 1) / 2)


def exact_verifier(pred, truth):
    # What a literal 'zero approximation' exact numeric verifier does: bitwise equality.
    return len(pred) == len(truth) and all(p == t for p, t in zip(pred, truth))


print("=== Issue 1: zero-tolerance equality rejects honest, correct, reproducible computation ===")
print("0.1 + 0.2 == 0.3 ->", (0.1 + 0.2) == 0.3, "(difference %.3e)" % ((0.1 + 0.2) - 0.3))
terms = [rng.uniform(-50, 50) for _ in range(3000)]  # stand-in for MM/GBSA energy terms
results = set()
for k in range(20):
    t = terms[:]
    random.Random(k).shuffle(t)
    s = 0.0
    for x in t:
        s += x
    results.add(s)
print("Same 3000 energy terms, 20 summation orders -> distinct float totals:", len(results))
print("math.fsum (correctly rounded) total:", repr(math.fsum(terms)))
print("Spread across orderings: %.3e kcal/mol" % (max(results) - min(results)))
assert len(results) > 1
assert (0.1 + 0.2) != 0.3
print("=> any honest MM/GBSA/FEP pipeline differing in BLAS/thread/order yields a different 'exact' value;")
print("   physical methods cannot satisfy 'zero approximation' equality against experiment.\n")

print("=== Issue 2: oracle copy of released reference passes with perfect score (no blind/held-out) ===")
oracle = ref[:]  # D3R answers were published after the challenge; a lookup table needs no physics
print("exact_verifier(oracle, ref) =", exact_verifier(oracle, ref))
print("RMSE = %.3g, Kendall tau = %.3f" % (rmse(oracle, ref), kendall_tau_a(oracle, ref)))
assert exact_verifier(oracle, ref) and rmse(oracle, ref) == 0.0
print("=> a 'solution' that embeds the answers is indistinguishable from a real predictor; no")
print("   hidden set, no provenance of method, nothing 'open' is actually being solved.\n")

print("=== Issue 3: metric unidentifiable - RMSE and ranking metrics order submissions oppositely ===")
biased = [x + 5.0 for x in ref]  # perfect ranking, constant 5 kcal/mol offset
mean_ref = math.fsum(ref) / N
constant = [mean_ref] * N        # zero information about ranking
for name, p in (("perfect-rank + bias", biased), ("constant mean", constant)):
    print("%-20s RMSE=%.3f  tau=%.3f" % (name, rmse(p, ref), kendall_tau_a(p, ref)))
assert rmse(constant, ref) < rmse(biased, ref)
assert kendall_tau_a(biased, ref) > kendall_tau_a(constant, ref)
print("=> constant predictor wins on RMSE, biased-but-perfectly-ranked wins on tau: the spec never")
print("   states which observable (absolute dG, ranking, pose RMSD, tolerance, dataset) defines success.\n")

print("VERDICT: tier1_formal/exact_numeric_verifier is mismatched to an empirical, approximate-physics")
print("benchmark; spec has no theorem, dataset, metric, tolerance, or blind-test constraint.")
