from fractions import Fraction


def f1(matches, predicted_count, gold_count):
    return Fraction(2 * matches, predicted_count + gold_count)


def scores(gold, predictions):
    counts = [
        (len(expected & predicted), len(predicted), len(expected))
        for expected, predicted in zip(gold, predictions, strict=True)
    ]
    macro = sum(f1(*row) for row in counts) / len(counts)
    micro = f1(*(sum(column) for column in zip(*counts, strict=True)))
    return macro, micro


gold = [
    {'soil moisture'},
    {'root growth', 'leaf area', 'seed mass', 'stem length', 'water uptake',
     'canopy cover', 'flower count', 'plant height', 'grain yield'},
]
decoys = [
    {'field trial'},
    {'study site', 'sample bag', 'field notebook', 'plot marker', 'trial date',
     'storage box', 'lab bench', 'data sheet', 'plant label'},
]
documents = [expected | extra for expected, extra in zip(gold, decoys, strict=True)]
predictions_a = [gold[0], {'root growth'} | (decoys[1] - {'plant label'})]
predictions_b = [decoys[0], (gold[1] - {'root growth'}) | {'plant label'}]

for predictions in (predictions_a, predictions_b):
    for predicted, expected, document in zip(predictions, gold, documents, strict=True):
        assert predicted <= document
        assert len(predicted) == len(expected)

macro_a, micro_a = scores(gold, predictions_a)
macro_b, micro_b = scores(gold, predictions_b)
assert (macro_a, macro_b) == (Fraction(5, 9), Fraction(4, 9))
assert (micro_a, micro_b) == (Fraction(1, 5), Fraction(4, 5))
cutoff = Fraction(1, 2)
assert macro_a >= cutoff > macro_b
assert micro_b >= cutoff > micro_a
print(f'Document-macro F1: A={macro_a}, B={macro_b}. A ranks first.')
print(f'Corpus-micro F1:   A={micro_a}, B={micro_b}. B ranks first.')
print(f'At an illustrative cutoff of {cutoff}, macro accepts only A and micro accepts only B.')
