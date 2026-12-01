from fractions import Fraction
import random

# FORM-20166: systematic review of explainable multimodal fusion for breast carcinoma
# diagnosis, but tier1_formal / exact_numeric_verifier / 'zero approximation'.
# The spec defines no formal object, no dataset, no metric and no explanation definition.
# Stdlib only (fractions, random).

# ---- Demo 1: explanation (modality attribution) is not identifiable ----
# Two modalities A (imaging) and B (e.g. a co-registered or derived feature) that are
# exactly redundant. Every convex fusion weight gives bit-identical predictions and
# EXACT accuracy 1, but the modality attribution share ranges over all of [0,1].
xa = [Fraction(i, 7) - Fraction(1, 2) for i in range(-10, 11)]
xb = list(xa)
y = [1 if v > 0 else 0 for v in xa]
print('Demo 1: exact-rational fusion with redundant modalities')
shares = []
acc_set = set()
pred_sets = set()
for a in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]:
    w = (a, 1 - a)
    pred = tuple(1 if (w[0] * p + w[1] * q) > 0 else 0 for p, q in zip(xa, xb))
    acc = Fraction(sum(int(p == t) for p, t in zip(pred, y)), len(y))
    ma = sum(abs(v) for v in xa) / len(xa)
    mb = sum(abs(v) for v in xb) / len(xb)
    share_a = (w[0] * ma) / (w[0] * ma + w[1] * mb)
    shares.append(share_a)
    acc_set.add(acc)
    pred_sets.add(pred)
    print('  w_A=%s exact accuracy=%s  attribution share of modality A=%s' % (a, acc, share_a))
assert len(acc_set) == 1 and len(pred_sets) == 1
assert min(shares) == 0 and max(shares) == 1
print('  => identical predictions, exact accuracy identical, yet explanation share spans 0..1.')
print('  An exact verifier cannot decide which explanation is correct: no ground truth is defined.')

# ---- Demo 2: exact-match check on a fixed tiny test set is gameable ----
# 'Zero approximation' accuracy 8/8 on a fixed 8-case test set, achieved by a model with
# NO information (random guesses) via seed search.
n = 8
labels = [random.Random(12345).randint(0, 1) for _ in range(n)]
found = None
for seed in range(200000):
    r = random.Random(seed)
    guess = [r.randint(0, 1) for _ in range(n)]
    if guess == labels:
        found = seed
        break
assert found is not None
acc = Fraction(sum(1 for _ in range(n)), n)
print('Demo 2: random-guess model with seed=%d scores exact accuracy %s on fixed test set' % (found, acc))
# Same seed on a fresh test set does not generalize.
fresh = [random.Random(999).randint(0, 1) for _ in range(1000)]
r = random.Random(found)
g = [r.randint(0, 1) for _ in range(1000)]
fresh_acc = sum(int(p == t) for p, t in zip(g, fresh)) / 1000
print('  same seeded model on 1000 fresh cases: accuracy=%.3f (chance level)' % fresh_acc)
assert 0.4 < fresh_acc < 0.6

# ---- Demo 3: vacuous 'exact' claim passes ----
claim_lhs, claim_rhs = Fraction(1, 3) + Fraction(1, 6), Fraction(1, 2)
print('Demo 3: arbitrary exact identity 1/3+1/6 == 1/2 passes zero-approximation check:', claim_lhs == claim_rhs)
print('  Nothing in the spec ties such a check to breast carcinoma, fusion, or explainability.')
print('RESULT: spec admits trivial / gameable exact submissions and cannot verify the review problem.')
