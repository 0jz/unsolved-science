#!/usr/bin/env python3
"""Verify source identity and demonstrate partnership-effect nonidentification."""

import argparse
from fractions import Fraction
from itertools import product
import json
import re
from urllib.request import Request, urlopen

DOI = "10.3102/0013189x16631750"
TITLE = "Research–Practice Partnerships in Education: Outcomes, Dynamics, and Open Questions"
# Each district has two same-size classrooms. The intervention trial is within
# partnered districts. Scores and assignments are synthetic.
DISTRICTS = (
    (True, 50, (False, True)),
    (True, 52, (True, False)),
    (False, 39, (False, False)),
    (False, 43, (False, False)),
)


def normalized_title(title):
    return " ".join(re.findall(r"[a-z]+", title.casefold()))


def check_source():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience-SpecAudit-SOC-20569/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)["message"]

    assert work["DOI"].casefold() == DOI
    # Crossref currently puts the article subtitle in a distinct field.
    full_title = " ".join(work["title"] + work.get("subtitle", []))
    assert normalized_title(full_title) == normalized_title(TITLE)
    assert work["published"]["date-parts"][0][0] == 2016
    print(f"Crossref: {work['DOI']} | {full_title} | 2016")


def classroom_score(observed_partnership, observed_no_curriculum, partnership,
                    curriculum, partnership_effect):
    # Set the unobserved no-partnership baseline to keep the observed
    # no-curriculum outcome identical as the causal partnership effect varies.
    baseline = observed_no_curriculum - observed_partnership * partnership_effect
    return baseline + partnership * partnership_effect + 10 * curriculum


def observed_scores(partnership_effect, district_placements):
    return tuple(
        (district, partnered, curriculum,
         classroom_score(partnered, baseline, partnered, curriculum, partnership_effect))
        for district, ((partnered, baseline, _), placements) in enumerate(
            zip(DISTRICTS, district_placements, strict=True)
        )
        for curriculum in placements
    )


def mean(values):
    return Fraction(sum(values), len(values))


def fixed_curriculum_partnership_effect(partnership_effect):
    return mean([
        classroom_score(partnered, baseline, True, False, partnership_effect)
        - classroom_score(partnered, baseline, False, False, partnership_effect)
        for partnered, baseline, _ in DISTRICTS
    ])


def verify_witness():
    trial_choices = [
        (placements, placements[::-1]) if partnered else (placements,)
        for partnered, _, placements in DISTRICTS
    ]
    # Both worlds have the same outcomes under each possible randomization.
    for placements in product(*trial_choices):
        assert observed_scores(5, placements) == observed_scores(-5, placements)
    positive = observed_scores(5, [placements for _, _, placements in DISTRICTS])
    trial_gap = mean([
        score for _, partnered, curriculum, score in positive if partnered and curriculum
    ]) - mean([
        score for _, partnered, curriculum, score in positive if partnered and not curriculum
    ])
    crude_gap = mean([
        score for _, partnered, curriculum, score in positive if partnered and not curriculum
    ]) - mean([
        score for _, partnered, curriculum, score in positive if not partnered and not curriculum
    ])
    assert trial_gap == crude_gap == 10
    assert fixed_curriculum_partnership_effect(5) == 5
    assert fixed_curriculum_partnership_effect(-5) == -5
    print("Both worlds: intervention trial gap +10 and crude partnership gap +10.")
    print("True partnership effect with curriculum held fixed: +5 versus -5.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_witness()


if __name__ == "__main__":
    main()
