from fractions import Fraction as F
import itertools

# FORM-20692: 'Large Language Models and the Environment: Open Problems and Potential Solutions'
# Catalog: tier1_formal / exact_numeric_verifier / 'Formal proof or exact algebraic/numeric
# verification with zero approximation'. The statement is only a catalog template and
# contains no formal proposition, no target quantity, no parameters and no acceptance predicate.
#
# This script models the verification criterion literally (exact rational equality) and shows:
#  (1) a vacuous claim unrelated to the source paper passes, so the criterion has no content;
#  (2) the paper's actual subject (LLM energy/carbon) is empirical, depends on unspecified
#      parameters, and mutually contradictory 'exact' claims all pass, so nothing is identifiable.

def exact_numeric_verifier(lhs, rhs):
    # criterion as written: exact equality, zero approximation. Takes NO problem-specific target.
    return F(lhs) == F(rhs)

# --- (1) Vacuous pass: trivial identities satisfy the stated criterion ---
trivial_claims = [(F(1) + F(1), 2), (F(1, 3) * 3, 1), (F(7, 2) - F(3, 2), 2)]
print('Vacuous claims accepted by criterion:', [exact_numeric_verifier(a, b) for a, b in trivial_claims])
assert all(exact_numeric_verifier(a, b) for a, b in trivial_claims)

# --- (2) Unidentifiable observable: emissions per 1000 LLM queries ---
# Spec never fixes: energy per query, PUE, grid carbon intensity, hardware, batching, scope
# (training vs inference vs embodied). All values below are within published ranges.
energy_wh_per_query = [F(3, 10), F(1), F(3)]    # Wh/query
pue = [F(11, 10), F(3, 2)]                       # datacenter overhead
carbon_g_per_kwh = [F(20), F(400), F(800)]       # gCO2/kWh grid intensity

results = set()
for e, p, c in itertools.product(energy_wh_per_query, pue, carbon_g_per_kwh):
    grams_per_1000 = e * p * c   # Wh * PUE * g/kWh = mWh-scale; 1000 queries -> /1000*1000 cancels
    results.add(grams_per_1000)

vals = sorted(results)
print('Distinct exact answers:', len(vals))
print('Min = %s g, Max = %s g per 1000 queries' % (vals[0], vals[-1]))
spread = vals[-1] / vals[0]
print('Max/min spread factor: %s (~%.0fx)' % (spread, float(spread)))

# Every one of these passes the 'exact, zero approximation' check against itself, and pairs of
# mutually contradictory claims are both accepted because no ground-truth target exists.
contradictory_pairs = [(a, b) for a in vals for b in vals if a != b]
accepted = sum(1 for a, b in contradictory_pairs
               if exact_numeric_verifier(a, a) and exact_numeric_verifier(b, b))
print('Contradictory claim pairs both accepted:', accepted, 'of', len(contradictory_pairs))
assert spread > 100 and accepted == len(contradictory_pairs)
print('PROOF: criterion is vacuous (no target) and the empirical subject is unidentifiable; tier1_formal mismatch.')
