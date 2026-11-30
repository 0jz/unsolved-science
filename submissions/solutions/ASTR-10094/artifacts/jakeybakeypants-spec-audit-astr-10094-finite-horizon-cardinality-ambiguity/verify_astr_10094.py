from fractions import Fraction
from itertools import product
from math import comb


def main():
    origin = (0, 0, 0)
    side = 9
    observed = set(product(range(-2, 3), repeat=3)) - {origin}
    periodic_images = {tuple(x % side for x in cell) for cell in observed}
    assert len(periodic_images) == len(observed) and origin not in periodic_images

    # Each occupied cell contributes one distinct extraterrestrial genus.
    # Independence and the injective map give identical full observation laws.
    occupancy = Fraction(1, 10)
    detection_given_occupancy = Fraction(1, 100)
    detection = occupancy * detection_given_occupancy

    def count_pmf(n):
        return [comb(n, k) * detection**k * (1 - detection)**(n - k)
                for k in range(n + 1)]

    finite = count_pmf(len(periodic_images))
    infinite = count_pmf(len(observed))
    assert sum(finite) == sum(infinite) == 1
    tv = sum(abs(a - b) for a, b in zip(finite, infinite)) / 2
    assert tv == 0

    print(f'Observable cells: {len(observed)}')
    print(f'Probability of zero detections in both models: {float(finite[0]):.6%}')
    print(f'Detection-count total variation distance: {tv}')
    print('Full observable-map total variation distance: 0 by identical product laws')
    print('Optimal equal-prior classification accuracy from the full map: 50%')
    print(f'Finite periodic model: at most {side**3 - 1} extraterrestrial genera')
    # For each starting point on an infinite ray, the probability that all
    # subsequent cells are empty is lim_{m -> infinity} (1 - occupancy)**m = 0.
    # The event of finitely many occupied cells is a countable union of such events.
    print('Infinite lattice model: infinitely many genera almost surely')


if __name__ == '__main__':
    main()
