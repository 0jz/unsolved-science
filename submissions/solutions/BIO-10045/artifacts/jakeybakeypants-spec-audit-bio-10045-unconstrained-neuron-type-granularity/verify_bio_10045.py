from itertools import product
from statistics import fmean

# Synthetic records contain two stable markers and a functional response.
def cohort(replicates):
    return [(a, b, float(a)) for a, b in product((0, 1), repeat=2)
            for _ in range(replicates)]

train, test = cohort(64), cohort(128)

def evaluate(name, key):
    groups = {}
    for row in train:
        groups.setdefault(key(row), []).append(row[2])
    means = {label: fmean(values) for label, values in groups.items()}
    support = dict.fromkeys(means, 0)
    predictions = []
    for row in test:
        label = key(row)
        support[label] += 1
        predictions.append(means[label])
    mse = fmean((p - row[2]) ** 2 for p, row in zip(predictions, test))
    print(f'{name}: types={len(means)}, coverage={sum(support.values()) / len(test):.1%}, '
          f'minimum held-out support={min(support.values())}, functional MSE={mse:.6f}')
    return len(means), predictions, mse

coarse, coarse_predictions, coarse_mse = evaluate('Primary marker only', lambda row: row[:1])
fine, fine_predictions, fine_mse = evaluate('Both markers', lambda row: row[:2])
changed = sum(a != b for a, b in zip(coarse_predictions, fine_predictions))
assert (coarse, fine, changed, coarse_mse, fine_mse) == (2, 4, 0, 0, 0)
print(f'Type count increases by {fine / coarse - 1:.0%}; '
      f'{changed}/{len(test)} held-out predictions change.')
