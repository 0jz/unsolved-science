"""Exact graph-domain and upper-bound regression checks for FORM-22086."""

import argparse
import json
from itertools import combinations, permutations
from urllib.error import URLError
from urllib.request import urlopen

DOI = "10.1016/j.laa.2012.05.006"
N = 4


def cycle_count(edges, *, induced):
    count = 0
    for a, b, c, d in combinations(range(N), 4):
        # Anchor the least vertex and select one direction per cycle.
        for x, y, z in permutations((b, c, d)):
            if x > z:
                continue
            cycle = ((a, x), (x, y), (y, z), (z, a))
            chords = ((a, y), (x, z))
            if all(frozenset(edge) in edges for edge in cycle) and (
                not induced or all(frozenset(edge) not in edges for edge in chords)
            ):
                count += 1
    return count


def cubic(x):
    return x**3 - x**2 - (N - 1) * x + 1


def exact_checks():
    empty = set()
    complete = set(map(frozenset, combinations(range(N), 2)))
    extremizer = set(map(frozenset, ((0, 1), (0, 2), (0, 3), (1, 2))))
    assert cycle_count(empty, induced=False) == 0
    assert cycle_count(extremizer, induced=False) == 0
    ordinary = cycle_count(complete, induced=False)
    induced = cycle_count(complete, induced=True)
    assert (ordinary, induced) == (3, 0)

    # The empty adjacency matrix is zero. K4 is 3-regular, so its
    # all-ones eigenvector and maximum row sum give spectral radius 3.
    assert (cubic(0), cubic(2), cubic(3)) == (1, -1, 10)
    # p'(x) = (x - 2)(3x + 4) + 5 > 0 for x >= 2.
    # Therefore the largest root r lies strictly between 2 and 3.
    # On the extremizer, the vector (r, r/(r-1), r/(r-1), 1)
    # has eigenvalue r: the center equation is p(r)=0 after clearing
    # the denominator, and the three other equations follow directly.
    print("E4: ordinary C4 count=0, rho=0, p(0)=1")
    print("K4: ordinary C4 count=3, induced C4 count=0, rho=3, p(3)=10")
    print("Extremizer: ordinary C4 count=0, 2 < rho=r_max < 3; p(2)=-1, p(3)=10")


def check_crossref():
    with urlopen("https://api.crossref.org/works/" + DOI, timeout=10) as response:
        record = json.load(response)["message"]
    assert record["DOI"].lower() == DOI
    assert [author["family"] for author in record["author"]] == ["Zhai", "Wang"]
    assert record["issued"]["date-parts"][0][0] == 2012
    print(f"Crossref verified: {record['title'][0]} ({DOI})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="run only the exact checks")
    args = parser.parse_args()
    exact_checks()
    if not args.offline:
        try:
            check_crossref()
        except URLError as error:
            parser.exit(1, f"Crossref lookup failed: {error}\n")


if __name__ == "__main__":
    main()
