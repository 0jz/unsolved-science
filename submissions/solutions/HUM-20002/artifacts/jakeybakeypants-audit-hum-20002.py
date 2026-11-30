#!/usr/bin/env python3
"""Compare image reprojection with metric scale in a synthetic site survey."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen

DOI = "10.1080/02757540600572321"

# Synthetic geometry in metres. Both cameras have identical orientation and
# use normalized image coordinates. These points do not represent a site.
CAMERAS = ((0, 0, 0), (2, 0, 0))
POINTS = ((1, 0, 5), (4, 0, 5), (2, 2, 7))


def check_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)["message"]
    title = record["title"][0].casefold()
    if record["DOI"].lower() != DOI or not title.startswith("innovative technologies in underwater"):
        raise ValueError("Crossref returned an unexpected article record")
    print(f"Crossref DOI and title confirmed for {DOI}")


def project(point, camera):
    x, y, z = (Fraction(p) - c for p, c in zip(point, camera, strict=True))
    assert z > 0
    return (x / z, y / z)


def scaled(points, factor):
    return tuple(tuple(factor * coordinate for coordinate in point) for point in points)


def check_scale():
    enlargement = Fraction(3, 2)
    scaled_points = scaled(POINTS, enlargement)
    scaled_cameras = scaled(CAMERAS, enlargement)

    for camera, scaled_camera in zip(CAMERAS, scaled_cameras, strict=True):
        baseline_image = tuple(project(point, camera) for point in POINTS)
        scaled_image = tuple(project(point, scaled_camera) for point in scaled_points)
        assert baseline_image == scaled_image
    assert project(POINTS[0], CAMERAS[0]) != project(POINTS[0], CAMERAS[1])

    spacing = POINTS[1][0] - POINTS[0][0]
    scaled_spacing = scaled_points[1][0] - scaled_points[0][0]
    assert spacing == 3 and scaled_spacing == Fraction(9, 2)
    print(f"[PASS] Identical two-view images admit metric spacings {spacing} m and {scaled_spacing} m")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Check the synthetic geometry only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_scale()
