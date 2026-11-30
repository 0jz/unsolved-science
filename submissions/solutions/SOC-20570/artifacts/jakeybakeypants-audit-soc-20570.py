"""Check source identity and reproduce the post-assignment selection reversal."""

import argparse
import json
import sys
from fractions import Fraction
from urllib.error import URLError
from urllib.request import Request, urlopen

DOI = "10.1111/j.1540-6520.2010.00425.x"
TITLE = "Entrepreneurship as Method: Open Questions for an Entrepreneurial Future"


def check_source():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "SOC-20570-spec-audit/1.0"},
    )
    with urlopen(request, timeout=15) as response:
        item = json.load(response)["message"]
    identity = (
        item["DOI"].lower(),
        item["title"][0].strip().casefold(),
        item["published-print"]["date-parts"][0][0],
        tuple(author["family"] for author in item["author"]),
    )
    expected = DOI, TITLE.casefold(), 2011, ("Sarasvathy", "Venkataraman")
    if identity != expected:
        raise ValueError(f"Unexpected source identity: {identity!r}")
    print(f"Crossref verified: {DOI} (print year 2011)")


def check_reversal():
    # Each row describes a matched pair of identical potential outcomes. The
    # randomized allocation gives each arm one participant from each pair.
    # Observations in each arm are (stakeholder commitment, transfer pass).
    observed_pairs = (
        ((1, 1), (1, 1)),
        ((1, 1), (1, 1)),
        ((1, 1), (1, 1)),
        ((1, 0), (1, 1)),
        ((0, 0), (1, 1)),
        ((0, 0), (1, 0)),
        ((0, 0), (1, 0)),
        ((0, 0), (1, 0)),
    )
    all_rates = []
    committed_rates = []
    for arm, rows in zip(("control", "training"), zip(*observed_pairs)):
        passes = sum(passed for _, passed in rows)
        commitments = sum(committed for committed, _ in rows)
        committed_passes = sum(passed for committed, passed in rows if committed)
        all_rates.append(Fraction(passes, len(rows)))
        committed_rates.append(Fraction(committed_passes, commitments))
        print(
            f"{arm}: all assigned {passes}/{len(rows)}, "
            f"committed only {committed_passes}/{commitments}"
        )
    itt = all_rates[1] - all_rates[0]
    selected = committed_rates[1] - committed_rates[0]
    if (itt, selected) != (Fraction(1, 4), Fraction(-1, 8)):
        raise ValueError(f"Unexpected fixture contrasts: {(itt, selected)!r}")
    print(f"Training minus control: all assigned +{itt}, committed only {selected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Skip Crossref only")
    args = parser.parse_args()

    check_reversal()
    if not args.offline:
        try:
            check_source()
        except (URLError, TimeoutError, ValueError, KeyError, IndexError) as exc:
            print(f"Crossref verification failed: {exc}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
