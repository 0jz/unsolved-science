"""Show how a floating-point endpoint check can miss even Goldbach inputs."""

import argparse
import json
from math import isqrt, ulp
from urllib.request import Request, urlopen

DOI = "10.1090/s0025-5718-2013-02787-1"
PUBLISHED_BOUND = 4 * 10**18


def crossref_check():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience FORM-21998 reproducibility"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)["message"]
    assert record["DOI"].casefold() == DOI
    assert record["title"][0].casefold().startswith(
        "empirical verification of the even goldbach conjecture"
    )
    print("Crossref verified:", record["title"][0])


def has_exact_coverage(intervals, bound):
    """Check that inclusive, ordered chunks partition the even targets 4..bound."""
    next_even = 4
    for start, end in intervals:
        if start != next_even or end < start or end > bound or end % 2:
            return False
        next_even = end + 2
    return next_even == bound + 2


def is_prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def valid_partition(target, left, right):
    return left + right == target and is_prime(left) and is_prime(right)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the integer witness only")
    args = parser.parse_args()
    if not args.offline:
        crossref_check()

    start = PUBLISHED_BOUND + 2
    end = PUBLISHED_BOUND + 4
    first_unchecked = PUBLISHED_BOUND + 6
    requested = PUBLISHED_BOUND + 8
    assert end - start == 2 and requested - first_unchecked == 2
    assert float(end) == float(requested) == float(PUBLISHED_BOUND)
    assert ulp(float(requested)) == 512
    assert not has_exact_coverage([(4, PUBLISHED_BOUND), (start, end)], requested)
    assert has_exact_coverage([(4, PUBLISHED_BOUND), (start, requested)], requested)
    assert not has_exact_coverage(
        [(4, PUBLISHED_BOUND), (start, end), (requested, requested)], requested
    )
    assert has_exact_coverage([(4, 20), (22, 40)], 40)
    assert valid_partition(4, 2, 2)
    assert valid_partition(22, 3, 19)
    assert not valid_partition(22, 7, 15)
    print(f"binary64 ULP: {int(ulp(float(requested)))}")
    print(f"Requested bound {requested} aliases observed bound {end} in binary64")
    print(f"Integer coverage rejects the missing targets {first_unchecked} and {requested}")
    print("[PASS] exact coverage and small witness checks")


if __name__ == "__main__":
    main()
