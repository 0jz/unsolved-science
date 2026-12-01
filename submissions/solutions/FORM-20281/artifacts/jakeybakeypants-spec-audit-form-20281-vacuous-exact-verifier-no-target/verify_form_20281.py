import random
from fractions import Fraction

# FORM-20281 spec audit.
# The catalog entry has no concrete statement. Its title concerns agent-based
# models (ABMs) in industrial and labor dynamics, which are empirical and
# simulation-based. Its verification block asks for tier1_formal /
# exact_numeric_verifier, namely 'Formal proof or exact algebraic/numeric
# verification with zero approximation'. No target quantity, model, parameter
# set, theorem or reference value is given.
# This script implements a literal reading of that criterion: an exact
# Fraction comparison of a self-declared claim against a self-run computation.
# It then shows that the criterion certifies (1) a trivial identity, and
# (2) two mutually contradictory 'findings' about the same ABM, each from a
# different seed.


def literal_exact_verifier(declared_value, recomputed_value):
    """Zero-approximation check: exact rational equality, nothing else."""
    return Fraction(declared_value) == Fraction(recomputed_value)


# (1) Trivial 'exact algebraic verification' passes the stated criterion.
trivial_ok = literal_exact_verifier(Fraction(2) + Fraction(2), 4)
print('trivial identity 2+2=4 certified as exact verification:', trivial_ok)


# (2) Toy labor ABM with integer-only dynamics (exactly reproducible).
def run_abm(seed, n=40, steps=300):
    r = random.Random(seed)
    employed = [i < n // 2 for i in range(n)]
    start = Fraction(employed.count(False), n)
    for _ in range(steps):
        i = r.randrange(n)
        if employed[i]:
            if r.randrange(100) < 50:   # separation
                employed[i] = False
        else:
            if r.randrange(100) < 50:   # hiring
                employed[i] = True
    end = Fraction(employed.count(False), n)
    return start, end


# The model is symmetric (stationary unemployment 50%), so there is no true
# directional effect. The spec fixes neither seed, replicate count, nor
# statistic.
seeds_up = None
seeds_down = None
for s in range(2000):
    a, b = run_abm(s)
    if seeds_up is None and b > a:
        seeds_up = s
    if seeds_down is None and b < a:
        seeds_down = s
    if seeds_up is not None and seeds_down is not None:
        break

assert seeds_up is not None and seeds_down is not None

a1, b1 = run_abm(seeds_up)
a2, b2 = run_abm(seeds_down)

# Claim A: 'ABM shows unemployment RISES'. The declared value is the
# seed-specific final rate.
claimA = literal_exact_verifier(b1, run_abm(seeds_up)[1]) and b1 > a1
# Claim B: 'ABM shows unemployment FALLS'.
claimB = literal_exact_verifier(b2, run_abm(seeds_down)[1]) and b2 > -1 and b2 < a2

print('seed %d: unemployment %s -> %s (rise)  certified exact: %s' % (seeds_up, a1, b1, claimA))
print('seed %d: unemployment %s -> %s (fall)  certified exact: %s' % (seeds_down, a2, b2, claimB))
assert claimA and claimB

# Population-level view: the directions are symmetric, so any single-seed
# 'result' is cherry-picking.
up = down = flat = 0
for s in range(300):
    a, b = run_abm(s)
    if b > a:
        up += 1
    elif b < a:
        down += 1
    else:
        flat += 1
print('over 300 seeds: rise=%d fall=%d flat=%d' % (up, down, flat))
assert up > 50 and down > 50

print('RESULT: the exact_numeric_verifier criterion, as written, certifies a trivial identity')
print('and two contradictory ABM conclusions. It has no target quantity, model spec, seed policy,')
print('or reference value, and exact reproducibility of one seeded run is not a scientific result.')
