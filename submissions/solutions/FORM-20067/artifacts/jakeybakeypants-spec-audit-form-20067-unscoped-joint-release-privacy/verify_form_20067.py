from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

N = 8
NAMES = tuple(f'person-{i}' for i in range(N))
FILES = ('notice', 'order')


def audit(use_linked_bucket):
    counts = [defaultdict(Counter) for _ in range(3)]
    removed = retained = checks = worlds = 0
    for person, region, independent_bucket, ruling in product(
        range(N), range(N), range(N), ('granted', 'denied')
    ):
        name = NAMES[person]
        linked_bucket = (region + person) % N
        source = (
            (FILES[0], name, ruling, region),
            (FILES[1], name, ruling, independent_bucket, linked_bucket),
        )
        notice, order = source
        released = (
            (notice[0], notice[2], notice[3]),
            (order[0], order[2], order[4 if use_linked_bucket else 3]),
        )
        for original, public in zip(source, released):
            removed += original[1] not in public
            retained += original[2] == public[1]
            checks += 1
        for table, view in zip(counts, (released[0], released[1], released)):
            table[view][person] += 1
        worlds += 1
    scores = tuple(
        Fraction(sum(max(row.values()) for row in table.values()), worlds)
        for table in counts
    )
    public_distribution = {
        view: Fraction(sum(row.values()), worlds)
        for view, row in counts[2].items()
    }
    return (Fraction(removed, checks), Fraction(retained, checks),
            scores, public_distribution, worlds)


def main():
    safe = audit(False)
    revealing = audit(True)
    assert safe[0:2] == revealing[0:2] == (1, 1)
    assert safe[3] == revealing[3]
    prior = Fraction(1, N)
    assert safe[2] == (prior, prior, prior)
    assert revealing[2] == (prior, prior, 1)
    print(f'Exactly enumerated {safe[4]} equiprobable synthetic worlds per policy.')
    print('Both policies: direct-name removal = 1; ruling preservation = 1.')
    print(f'Full public release-pair distributions identical: {len(safe[3])} views.')
    for label, result in (('independent', safe), ('linked', revealing)):
        notice, order, joint = result[2]
        print(f'{label}: optimal identity accuracy for notice = {notice}, '
              f'order = {order}, joint = {joint}')
    print(f'Exact gap in joint identity accuracy: {revealing[2][2] - safe[2][2]}')


if __name__ == '__main__':
    main()
