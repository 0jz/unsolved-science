"""Score the same synthetic label predictions at different levels of specificity."""
from fractions import Fraction

def accuracy(truth, guesses):
    return Fraction(sum(x == y for x, y in zip(truth, guesses)), len(truth))

classes = [1, 2, 3, 4]
assert accuracy([True] * 4, [True] * 4) == 1
assert accuracy(classes, [1] * 4) == Fraction(1, 4)
labels = ["acute", "chronic", "B", "C", "D"]
swapped = [labels[1], labels[0], *labels[2:]]
parent = {"acute": 1, "chronic": 1, "B": 2, "C": 3, "D": 4}
assert accuracy(labels, swapped) == Fraction(3, 5)
assert accuracy(list(map(parent.get, labels)), list(map(parent.get, swapped))) == 1
print("Five-label accuracy", accuracy(labels, swapped))
