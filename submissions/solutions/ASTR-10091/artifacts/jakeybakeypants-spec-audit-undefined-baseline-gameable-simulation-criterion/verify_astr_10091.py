import random
import math

# Stdlib-only demonstration (no numpy/scipy needed).
# ASTR-10091 criterion: 'Reproducible simulation or fixed-seed benchmark container
# objectively beating the public baseline.' No dataset, metric, baseline, prior,
# hidden test set, or Mars ground truth is defined. Three concrete exploits follow.

def gen(seed, n=200, prev=0.5):
    rng = random.Random(seed)
    rows = []
    for _ in range(n):
        y = 1 if rng.random() < prev else 0
        x = tuple(round(rng.gauss(0.5 * y, 1.0), 6) for _ in range(3))
        rows.append((x, y))
    return rows

def acc(pred, rows):
    return sum(1 for x, y in rows if pred(x) == y) / len(rows)

print('=== Exploit A: fixed-seed benchmark can be memorized ===')
PUBLIC_SEED = 1234
public = gen(PUBLIC_SEED)
fresh = gen(98765)
table = {x: y for x, y in public}
memorizer = lambda x: table.get(x, 1)
honest = lambda x: 1 if sum(x) > 0.75 else 0
A_pub_mem = acc(memorizer, public)
A_pub_hon = acc(honest, public)
A_fresh_mem = acc(memorizer, fresh)
A_fresh_hon = acc(honest, fresh)
print(f'public seed : memorizer={A_pub_mem:.3f} honest-baseline={A_pub_hon:.3f}')
print(f'fresh seed  : memorizer={A_fresh_mem:.3f} honest-baseline={A_fresh_hon:.3f}')
assert A_pub_mem == 1.0 and A_pub_mem > A_pub_hon
assert A_fresh_mem < A_fresh_hon
print('=> lookup table with zero science "objectively beats" baseline on the fixed seed, fails on any fresh seed.')

print()
print('=== Exploit B: metric unspecified; constant "no biosignature" wins on accuracy ===')
rare = gen(7, n=100000, prev=0.02)
const0 = lambda x: 0
B_acc = acc(const0, rare)
tp = sum(1 for x, y in rare if const0(x) == 1 and y == 1)
pos = sum(1 for x, y in rare if y == 1)
B_recall = tp / pos
NAIVE_BASELINE = 0.95
print(f'constant predictor accuracy={B_acc:.4f} (baseline {NAIVE_BASELINE}), recall={B_recall:.3f}, positives={pos}')
assert B_acc > NAIVE_BASELINE and B_recall == 0.0
print('=> beats the baseline while detecting zero biosignatures.')

print()
print('=== Exploit C: yes/no answer is set by the unspecified prior, not by data ===')
def posterior(prior, lr):
    return prior * lr / (prior * lr + (1 - prior))
LR = 3.0  # same ambiguous evidence for every prior
priors = [1e-4, 1e-3, 1e-2, 0.1, 0.5, 0.9]
posts = []
for p in priors:
    q = posterior(p, LR)
    posts.append(q)
    print(f'prior={p:<7g} -> P(life | same data)={q:.4f} -> verdict={"LIFE" if q > 0.5 else "NO LIFE"}')
assert min(posts) < 0.01 and max(posts) > 0.9
print(f'=> posterior spans {min(posts):.4f}..{max(posts):.4f} on identical evidence; both verdicts are "reproducible" and none is checkable against Mars ground truth.')

print()
print('RESULT: spec is gameable (A,B) and its output is prior-determined (C); no ground truth exists for tier2_simulation.')
