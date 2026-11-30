#!/usr/bin/env python3
"""Reproduce the synthetic HUM-20069 assessment aggregation reversal."""

import argparse
from fractions import Fraction
import json
from urllib.error import URLError
from urllib.request import Request, urlopen

DOI = "10.1285/i22390359v24p203"
TITLE_WORDS = "great ideas and burning open questions"


def verify_source():
    lookups = (
        ("Crossref", f"https://api.crossref.org/works/{DOI}"),
        ("OpenAlex", f"https://api.openalex.org/works/https://doi.org/{DOI}"),
    )
    errors = []
    for service, url in lookups:
        try:
            with urlopen(Request(url, headers={"User-Agent": "UnsolvedScience-HUM-20069/1.0"}), timeout=12) as response:
                record = json.load(response)
            if service == "Crossref":
                work = record["message"]
                identifier = work["DOI"]
                title = work["title"][0]
            else:
                identifier = record["doi"].removeprefix("https://doi.org/")
                title = record["display_name"]
            if identifier.casefold() != DOI or TITLE_WORDS not in title.casefold():
                raise ValueError("unexpected DOI or title")
        except (URLError, OSError, ValueError, KeyError, IndexError, TypeError, AttributeError) as error:
            errors.append(f"{service}: {error}")
            continue
        print(f"Verified source via {service}: {identifier} | {title}")
        return
    raise SystemExit("Live source lookup failed. " + " | ".join(errors))


def pooled(counts):
    return Fraction(sum(successes for successes, _ in counts),
                    sum(attempts for _, attempts in counts))


def exact_check():
    # Hypothetical task successes and attempts, ordered by predeclared context.
    candidate = ((72, 90), (1, 10))
    baseline = ((9, 10), (18, 90))
    context_deltas = tuple(
        Fraction(*trial) - Fraction(*control)
        for trial, control in zip(candidate, baseline, strict=True)
    )
    pooled_delta = pooled(candidate) - pooled(baseline)
    standardized_delta = sum(context_deltas) / len(context_deltas)
    expected = ((Fraction(-1, 10), Fraction(-1, 10)), Fraction(23, 50), Fraction(-1, 10))
    if (context_deltas, pooled_delta, standardized_delta) != expected:
        raise SystemExit("Synthetic regression check failed.")
    print("Context-specific candidate-minus-baseline differences:", *context_deltas)
    print(f"Pooled difference: {pooled_delta}; accept={pooled_delta > 0}")
    print(f"Equal-context difference: {standardized_delta}; accept={standardized_delta > 0}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Skip DOI lookup.")
    args = parser.parse_args()
    exact_check()
    if not args.offline:
        verify_source()


if __name__ == "__main__":
    main()
