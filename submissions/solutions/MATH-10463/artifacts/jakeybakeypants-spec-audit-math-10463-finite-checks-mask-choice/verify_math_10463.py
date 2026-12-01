from itertools import product
from math import prod


def main():
    cutoff = 5
    maps_checked = surjections_checked = sections_found = 0
    for domain_size in range(cutoff + 1):
        for codomain_size in range(cutoff + 1):
            for mapping in product(range(codomain_size), repeat=domain_size):
                maps_checked += 1
                fibers = [[] for _ in range(codomain_size)]
                for x, y in enumerate(mapping):
                    fibers[y].append(x)
                if not all(fibers):
                    continue
                surjections_checked += 1
                section = tuple(fiber[0] for fiber in fibers)
                assert len(set(section)) == codomain_size
                assert tuple(mapping[x] for x in section) == tuple(range(codomain_size))
                section_count = sum(
                    tuple(mapping[x] for x in candidate) == tuple(range(codomain_size))
                    for candidate in product(*fibers)
                )
                assert section_count == prod(map(len, fibers))
                sections_found += 1

    assert surjections_checked == sections_found
    print(f'Exact functions enumerated: {maps_checked}')
    print(f'Finite surjections checked: {surjections_checked}')
    print(f'Right inverses constructed without assuming PP: {sections_found}')
    print(f'Failures of the bounded AC conclusion: {surjections_checked - sections_found}')
    print('At every finite cutoff, the least index in each nonempty fiber defines a right inverse in ZF.')


if __name__ == '__main__':
    main()
