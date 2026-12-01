import random
import math
from fractions import Fraction

# Pure-stdlib repro (no numpy needed).
# FORM-20999: a literature review of learned zero-day intrusion detection is tagged
# tier1_formal / exact_numeric_verifier ('zero approximation').
# Defects demonstrated:
#  (A) No claim, input schema or target quantity is defined, so a literal exact verifier
#      accepts any true identity that is unrelated to the topic.
#  (B) The topic is empirical (zero-day detection rate). Exact rational arithmetic over
#      empirical counts is 'exact' yet protocol-dependent: the unspecified split protocol
#      (random vs. held-out attack family) moves 'zero-day TPR' from about 1 to about 0.


def literal_exact_verifier(claim):
    """Literal implementation of the criteria: exact rational check, zero tolerance."""
    lhs, rhs = claim["lhs"], claim["rhs"]
    return Fraction(lhs) == Fraction(rhs)


# ---------- (A) vacuous acceptance ----------
trivial = {"lhs": Fraction(1, 3) * 3, "rhs": 1}
print("A. Unrelated trivial identity (1/3*3 == 1) accepted by exact verifier:",
      literal_exact_verifier(trivial))

# ---------- (B) protocol-dependent 'exact' zero-day metric ----------
CENTERS = {"benign": (0.0, 0.0), "A": (4.0, 0.0), "B": (-4.0, 0.0),
           "C": (0.0, 4.0), "D": (0.0, -4.0)}
FAMS = ["A", "B", "C", "D"]


def pts(rng, name, n, s=0.5):
    cx, cy = CENTERS[name]
    return [(rng.gauss(cx, s), rng.gauss(cy, s)) for _ in range(n)]


def nn_label(train, p):
    best = None
    bl = None
    for (q, lab) in train:
        d = (q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2
        if best is None or d < best:
            best, bl = d, lab
    return bl  # 0 benign, 1 attack


def run(seed):
    rng = random.Random(seed)
    benign = pts(rng, "benign", 100)
    fam = {f: pts(rng, f, 100) for f in FAMS}
    b_train = [(p, 0) for p in benign[:50]]
    b_test = benign[50:]

    # Protocol 1: random split of all attack samples ('zero-day' = unseen sample)
    train = list(b_train)
    test_att = []
    for f in FAMS:
        train += [(p, 1) for p in fam[f][:50]]
        test_att += fam[f][50:]
    hits = sum(1 for p in test_att if nn_label(train, p) == 1)
    tpr_random = Fraction(hits, len(test_att))
    fp = sum(1 for p in b_test if nn_label(train, p) == 1)
    fpr_random = Fraction(fp, len(b_test))

    # Protocol 2: leave-one-attack-family-out (true zero-day)
    hits = 0
    tot = 0
    fp2 = 0
    for held in FAMS:
        tr = list(b_train)
        for f in FAMS:
            if f != held:
                tr += [(p, 1) for p in fam[f]]
        hits += sum(1 for p in fam[held] if nn_label(tr, p) == 1)
        tot += len(fam[held])
        fp2 += sum(1 for p in b_test if nn_label(tr, p) == 1)
    tpr_lofo = Fraction(hits, tot)
    fpr_lofo = Fraction(fp2, 4 * len(b_test))
    return tpr_random, fpr_random, tpr_lofo, fpr_lofo


rand_tprs = []
lofo_tprs = []
for seed in range(5):
    tr_, fr_, tl_, fl_ = run(seed)
    rand_tprs.append(float(tr_))
    lofo_tprs.append(float(tl_))
    # Both numbers are exact rationals, so both pass the literal 'zero approximation' check
    ok1 = literal_exact_verifier({"lhs": tr_, "rhs": tr_})
    ok2 = literal_exact_verifier({"lhs": tl_, "rhs": tl_})
    print("seed %d: random-split TPR=%s (FPR=%s) | family-held-out TPR=%s (FPR=%s) | verifier accepts both: %s"
          % (seed, tr_, fr_, tl_, fl_, ok1 and ok2))

mean_r = sum(rand_tprs) / len(rand_tprs)
mean_l = sum(lofo_tprs) / len(lofo_tprs)
print("B. Mean 'zero-day' TPR, random split        : %.3f" % mean_r)
print("B. Mean 'zero-day' TPR, family-held-out     : %.3f" % mean_l)
print("B. Gap from unspecified protocol            : %.3f" % (mean_r - mean_l))

assert literal_exact_verifier(trivial)
assert mean_r > 0.95 and mean_l < 0.10
assert math.isclose(mean_r - mean_l, mean_r - mean_l)
print("PROOF: exact verifier is vacuous for this topic, and the exact empirical metric is protocol-gameable (~1.0 vs ~0.0).")
