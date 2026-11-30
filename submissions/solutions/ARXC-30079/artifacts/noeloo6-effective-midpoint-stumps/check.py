"""Check the stump counts, primal and dual certificates using exact arithmetic."""
from fractions import Fraction
from itertools import groupby, product


def dictionary(labels):
    cuts = [i for i in range(1, len(labels)) if labels[i-1] != labels[i]]
    def cut(i, a):
        return tuple(a if j < i else -a for j in range(len(labels)))
    raw = {cut(i, a) for i in [0, *cuts] for a in [-1, 1]}
    aligned = {cut(i, labels[i-1]) for i in cuts}
    if labels[0] == labels[-1]:
        aligned.add(tuple([labels[0]] * len(labels)))
    return raw, aligned


def check_word(labels):
    raw, predicted = dictionary(labels)
    mistakes = {h: {j for j, (a,b) in enumerate(zip(h,labels)) if a != b}
                for h in raw}
    minimal = {h for h in raw if not any(s < mistakes[h] for s in mistakes.values())}
    lengths = [len(list(group)) for _, group in groupby(labels)]
    r = len(lengths)
    q = r - (r % 2 == 0)
    assert len(raw) == 2*r and len(minimal) == q and minimal == predicted
    assert [sum(h[j] for h in minimal) for j in range(len(labels))] == list(labels)
    weights = []
    for i, length in enumerate(lengths):
        half = r % 2 == 0 and i in (0,r-1)
        weights.extend([Fraction(1, (2 if half else 1)*q*length)] * length)
    assert sum(weights) == 1
    def edge(h):
        return sum(a*b*w for a,b,w in zip(h, labels, weights))
    assert max(map(edge,raw)) == Fraction(1,q)
    assert {edge(h) for h in minimal} == {Fraction(1,q)}


def trajectory(labels, initial):
    """Use AdaBoost's rational two-block weight update, with fixed tie-breaking."""
    raw, expected = dictionary(labels)
    weights = [Fraction(v,sum(initial)) for v in initial]
    used = set()
    for t in range(1,11):
        error, h = min((sum(w for a,b,w in zip(h,labels,weights) if a != b),h)
                       for h in raw)
        used.add(h)
        if used == expected:
            return t
        assert 0 < error < Fraction(1,2)
        weights = [w / (2*(error if a != b else 1-error))
                   for w,a,b in zip(weights,h,labels)]
        assert sum(weights) == 1
    raise AssertionError("chosen example did not saturate in ten rounds")


if __name__ == "__main__":
    count = 0
    for m in range(1,10):
        for word in product([-1,1], repeat=m):
            check_word(word)
            count += 1
    examples = [((1,-1,1),[2,3,4]), ((1,-1,1,-1),[1,1,1,1]),
                ((1,-1,1,-1,1),[1,1,1,1,1]), ((1,1,-1,1,-1),[2,1,3,2,1])]
    print(f"{count} label words certified; exact saturation rounds:",
          [trajectory(*example) for example in examples])
