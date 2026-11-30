#!/usr/bin/env python3
"""
ASTR-10003 -- "Why does the magnetosphere of Saturn rotate at a rate close to
that at which the planet's clouds rotate?"

Quantifies the three rotation rates that the question conflates, so that "close"
becomes a number and the definitional circularity becomes explicit.

Rates used
----------
  deep interior     10h33m34s +/- 55s   Militzer et al. 2019 (gravity + oblateness)
                    10h33m38s +112/-89  Mankovich et al. 2019 (ring seismology)
                    634.7 min 5/95%     Mankovich et al. 2023
  System III        defined by the Saturn kilometric radiation period
                    10h39m22.4s         Voyager (Desch & Kaiser 1981; System III 1965.0)
  SKR, Cassini      10h45m45s (2004) -> 10h47m06s (2009)   Gurnett et al. 2007, 2009

The point: cloud-tracked winds are quoted *relative to* System III, and System III
is itself defined by the magnetospheric radio period, so "the magnetosphere rotates
at the rate the clouds rotate" is partly a statement about a choice of frame.
"""
import json
import os
import numpy as np

GM_SATURN = 3.7931208e16        # m^3 s^-2
RE_SATURN = 60268.0e3           # m, 1-bar equatorial radius
MAG_TILT_MAX_DEG = 0.1          # Cassini MAG: field axisymmetric to within uncertainty

CLOCKS = {
    "interior_militzer_2019": 10 * 3600 + 33 * 60 + 34,
    "interior_mankovich_2019": 10 * 3600 + 33 * 60 + 38,
    "interior_mankovich_2023_median": 634.7 * 60,
    "systemIII_skr_voyager": 10 * 3600 + 39 * 60 + 22.4,
    "skr_cassini_2004": 10 * 3600 + 45 * 60 + 45,
    "skr_cassini_2009": 10 * 3600 + 47 * 60 + 6,
}

SIGMA = {"interior_militzer_2019": 55.0}


def omega(period_s):
    return 2.0 * np.pi / period_s


def hms(seconds):
    s = float(seconds)
    h = int(s // 3600)
    m = int((s - 3600 * h) // 60)
    return "%dh%02dm%05.2fs" % (h, m, s - 3600 * h - 60 * m)


def main():
    ref = CLOCKS["interior_militzer_2019"]
    rows = []
    for name, P in CLOCKS.items():
        dP = P - ref
        rows.append(dict(
            clock=name, period_s=P, period_hms=hms(P),
            offset_from_interior_s=dP, offset_from_interior_hms=hms(abs(dP)),
            frac_offset=dP / ref,
            omega_rad_s=omega(P),
            # speed at the equatorial 1-bar radius implied by re-framing
            equatorial_velocity_m_s=(omega(ref) - omega(P)) * RE_SATURN,
        ))

    out = dict(
        problem="ASTR-10003",
        equatorial_radius_m=RE_SATURN,
        GM=GM_SATURN,
        reference="deep interior, Militzer et al. 2019",
        magnetic_axis_tilt_upper_deg=MAG_TILT_MAX_DEG,
        clocks=rows,
    )

    # how big is the SKR drift compared with the interior uncertainty?
    drift = CLOCKS["skr_cassini_2009"] - CLOCKS["systemIII_skr_voyager"]
    out["skr_drift_1980_to_2009_s"] = drift
    out["skr_drift_frac"] = drift / CLOCKS["systemIII_skr_voyager"]
    out["skr_drift_over_interior_sigma"] = drift / SIGMA["interior_militzer_2019"]
    out["interior_sigma_frac"] = SIGMA["interior_militzer_2019"] / ref

    # the interior period is inconsistent with every SKR period, in sigma
    out["tension_with_skr"] = {
        name: (CLOCKS[name] - ref) / SIGMA["interior_militzer_2019"]
        for name in CLOCKS if name.startswith("systemIII") or name.startswith("skr")
    }

    here = os.path.dirname(os.path.abspath(__file__))
    os.makedirs(os.path.join(here, "artifacts"), exist_ok=True)
    path = os.path.join(here, "artifacts", "astr10003_clocks.json")
    with open(path, "w") as fh:
        json.dump(out, fh, indent=2)

    print("%-32s %-14s %10s %10s" % ("clock", "period", "dP vs int (s)", "dP/P"))
    for r in rows:
        print("%-32s %-14s %10.1f %9.2f%%"
              % (r["clock"], r["period_hms"], r["offset_from_interior_s"],
                 100 * r["frac_offset"]))
    print()
    print("SKR drift 1980->2009: %.1f s (%.2f%%), = %.1f sigma of the interior period"
          % (drift, 100 * out["skr_drift_frac"], out["skr_drift_over_interior_sigma"]))
    print("interior 1-sigma precision: %.3f%%" % (100 * out["interior_sigma_frac"]))
    print("tension (sigma) with each SKR period:", {
        k: round(v, 1) for k, v in out["tension_with_skr"].items()})
    print("wrote", path)


if __name__ == "__main__":
    main()
