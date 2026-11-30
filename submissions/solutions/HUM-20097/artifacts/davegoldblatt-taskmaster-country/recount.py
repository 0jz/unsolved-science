"""Rescore Figure 1, Arnold, Zenodo version 24058855. Python standard library."""
from fractions import Fraction

# Original rows and columns: Australia, New Zealand, UK, UK Junior, Sweden, Denmark.
counts = (
    (22, 11, 0, 0, 0, 0),
    (22, 36, 1, 1, 0, 0),
    (0, 9, 137, 36, 0, 0),
    (0, 1, 1, 6, 0, 0),
    (1, 0, 0, 0, 11, 0),
    (0, 0, 0, 0, 0, 8),
)
country = (0, 1, 2, 2, 3, 4)
merged = [[0] * 5 for _ in range(5)]
for true, row in enumerate(counts):
    for pred, n in enumerate(row):
        merged[country[true]][country[pred]] += n

if tuple(map(sum, counts)) != (33, 60, 182, 8, 12, 8):
    raise ValueError("transcription disagrees with Table 1")
scores = []
for table in (counts, merged):
    total = sum(map(sum, table))
    correct = sum(row[i] for i, row in enumerate(table))
    balanced = sum(Fraction(row[i], sum(row)) for i, row in enumerate(table)) / len(table)
    scores.append((correct, total, balanced))
    print(f"{len(table)} labels: correct {correct}/{total}, balanced recall {balanced}")
if scores[0][:2] != (220, 303) or scores[1] != (257, 303, Fraction(4709, 5700)):
    raise ValueError("unexpected score")
