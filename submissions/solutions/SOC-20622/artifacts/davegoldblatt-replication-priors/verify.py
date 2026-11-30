"""Compare paired evidence categories and separately vary the prior model odds."""
from collections import Counter
from csv import DictReader
from fractions import Fraction as F
from pathlib import Path

with Path(__file__).with_name("factors.csv").open() as f:
    data = [(int(r["effect"]), F(r["confirmatory_BF01"]), F(r["exploratory_BF0r"]))
            for r in DictReader(f)]
assert [i for i, _, _ in data] == list(range(1, 18))


def category(bf, threshold):
    if bf == 1 and threshold == 1:
        return 'equal'
    if bf >= threshold:
        return 'null'
    if bf <= 1 / threshold:
        return 'alternative'
    return 'middle'


def compare(threshold):
    transitions = Counter()
    changed = []
    for i, confirmatory, exploratory in data:
        before = category(confirmatory, threshold)
        after = category(exploratory, threshold)
        transitions[before, after] += 1
        if before != after:
            changed.append((i, before, after))
    before_counts = Counter()
    after_counts = Counter()
    for (before, after), number in transitions.items():
        before_counts[before] += number
        after_counts[after] += number
    print(f'Factor threshold {threshold}: {dict(before_counts)} -> {dict(after_counts)}')
    print(f'Paired transitions {dict(transitions)}; effects changing category {changed}')
    return transitions, changed


one, changes_one = compare(F(1))
assert one == {('null','null'):11, ('null','alternative'):5, ('alternative','alternative'):1}
assert changes_one == [(i, 'null', 'alternative') for i in range(12, 17)]
three, changes_three = compare(F(3))
assert three == {('null','null'):8, ('middle','middle'):7, ('middle','null'):1, ('middle','alternative'):1}
assert changes_three == [(7, 'middle', 'alternative'), (11, 'middle', 'null')]

# The source prints two decimals. Check distances to every classification boundary.
for threshold in (F(1, 3), F(1), F(3)):
    distance = min(abs(bf-threshold) for _, a, b in data for bf in (a, b))
    assert distance > F(1, 200)
    print(f'Nearest reported factor to {threshold} is {distance} away')

# Posterior alternative:null odds equal t/BF when prior alternative:null odds are t.
for t in (F(1,3), F(1), F(3)):
    confirmatory = sum(bf < t for _, bf, _ in data)
    exploratory = sum(bf < t for _, _, bf in data)
    print(f'Prior alternative:null {t}: alternative more probable for {confirmatory} and {exploratory} effects')
