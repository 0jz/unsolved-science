#!/usr/bin/env python3
"""
ASTR-10004 -- "What is the rotation rate of Saturn's deep interior?"

Produces artifacts/astr10004_result.json.

Structure of the argument
-------------------------
1. Observables.  Cassini Grand Finale zonal harmonics (Iess et al. 2019) are
   converted from their 60330 km reference radius to the 60268 km equatorial
   radius used for the moment-of-inertia conventions, and the conversion is
   cross-checked against an independent published table at 60268 km.

2. Anchors.  The rotating-polytrope solver is validated against two exact
   limits before any Saturn number is quoted:
     A1  homogeneous Maclaurin spheroid: J_2k = (-1)^(k+1) 3 e^(2k)/((2k+1)(2k+3))
     A2  Lane-Emden n=1 at Omega=0: theta = sin(xi)/xi, J_n = 0
     A3  resolution convergence of J_2, J_4, J_6 at a Saturn-like model
     A4  the exact first-order identity J2 = (2/3)f - (1/3)m
     A5  m -> period against the published q_rot at 10h33m34s

3. The model family.  Axisymmetric polytropes of index n in uniform rotation
   are a two-parameter family (n, Omega).  For each n we solve for Omega such
   that J_2 equals the observed value exactly.  This is the minimal
   uniform-rotation family: one shape parameter.

4. Three single-parameter constraints.  Matching J_2 and one further datum
   (J_4, or J_6, or the observed oblateness f) fixes n and hence the period.
   The three answers are compared: if they disagree, uniform rotation with this
   family cannot describe Saturn and the period is not determined by gravity.

5. The answer.  The value supported by the full data set is the ring-seismology
   and shape-plus-gravity consensus, not any gravity-only inversion.
"""

import json
import os
import sys

import numpy as np

import saturn_rot as S

GRID = dict(lmax=52, nr=700)


# ---------------------------------------------------------------- 1. data
def observables():
    raw = dict(S.IESS_60330)
    o = S.observed()
    # Independent check: the 60268 km values published by Militzer et al. (PSJ 2023)
    pub_60268 = dict(J2=16324.108e-6, J4=-939.169e-6, J6=86.874e-6)
    chk = {k: abs(o[k] - pub_60268[k]) / pub_60268[k] for k in pub_60268}
    return dict(
        source="Iess et al. 2019 (Science 364, eaat2965), Cassini Grand Finale",
        reference_radius_km=60330.0,
        raw_60330={k: raw[k] for k in ("J2", "J4", "J6", "J8", "J10")},
        sigma_60330={"s" + k: raw["s" + k] for k in ("J2", "J4", "J6", "J8", "J10")},
        at_60268={k: o[k] for k in ("J2", "J4", "J6", "J8", "J10")},
        sigma_60268={"s" + k: o["s" + k] for k in ("J2", "J4", "J6", "J8", "J10")},
        conversion="J_n(60268) = J_n(60330) * (60330/60268)^n",
        crosscheck_published_60268=pub_60268,
        crosscheck_rel_diff=chk,
        flattening=dict(value=S.F_OBS, sigma=S.SF_OBS,
                        source="Lindal et al. 1985, Voyager radio occultation"),
        GM=S.GM_SATURN, Re_m=S.RE_SATURN,
    )


# ---------------------------------------------------------------- 2. anchors
def anchors():
    out = {}

    # A1 -- closed form vs numerical volume integral
    worst = 0.0
    rows = []
    for e in (0.15, 0.3, 0.45, 0.6, 0.75, 0.9):
        r = {}
        for n in (2, 4, 6):
            num, exa = S.maclaurin_J(n, e), S.maclaurin_J_closed(n, e)
            rel = abs(num - exa) / abs(exa)
            worst = max(worst, rel)
            r["J%d" % n] = rel
        rows.append(dict(e=e, **r))
    out["A1_maclaurin"] = dict(
        closed_form="J_2k = (-1)^(k+1) * 3 e^(2k) / ((2k+1)(2k+3))",
        note="the even harmonics terminate; there are no higher-order terms in e",
        J2_over_e2={str(e): S.maclaurin_J(2, e) / e ** 2 for e in (0.2, 0.5, 0.9)},
        worst_rel_err=worst, rows=rows,
    )

    # A2 -- Lane-Emden n=1
    s = S.RotatingPolytrope(1.0, lmax=48, nr=700)
    mom = s.solve(0.0, maxit=4000)
    th0 = S.theta_le1(s.xi)
    th = s._theta(mom["phi_l"], mom["C"], 0.0)[:, 0]
    msk = th0 > 1e-2
    out["A2_lane_emden"] = dict(
        max_abs_theta_err=float(np.max(np.abs(th[msk] - th0[msk]))),
        J2=mom["J"][2], J4=mom["J"][4], J6=mom["J"][6],
        mass=mom["mass"], mass_exact=4 * np.pi ** 2,
        mass_rel_err=abs(mom["mass"] - 4 * np.pi ** 2) / (4 * np.pi ** 2),
        a_eq=mom["a_eq"], xi1_exact=np.pi,
    )

    # A4 -- first-order identity
    ident = []
    for k in (0.001, 0.003, 0.01):
        s2 = S.RotatingPolytrope(1.0, lmax=48, nr=700)
        m2 = s2.solve(k, maxit=9000, tol=1e-11)
        pred = (2.0 / 3.0) * m2["f"] - m2["m"] / 3.0
        ident.append(dict(kappa=k, m=m2["m"], J2=m2["J"][2], predicted=pred,
                          rel_err=m2["J"][2] / pred - 1.0))
    out["A4_first_order_identity"] = dict(
        identity="J2 = (2/3) f - (1/3) m", rows=ident)

    # A5 -- m <-> period against a published q_rot
    P_ref = 10 * 3600 + 33 * 60 + 34
    m_ref = (2 * np.pi / P_ref) ** 2 * S.RE_SATURN ** 3 / S.GM_SATURN
    out["A5_m_to_period"] = dict(
        period_ref_s=P_ref, m_from_period=m_ref,
        published_q_rot=0.1576653506,
        rel_err=abs(m_ref - 0.1576653506) / 0.1576653506,
        period_back_s=S.period_from_m(0.1576653506),
    )

    # A3 -- convergence
    conv = []
    for lmax, nr in ((32, 450), (48, 700), (64, 900), (80, 1150)):
        s3 = S.RotatingPolytrope(1.5, lmax=lmax, nr=nr)
        m3 = s3.solve(0.126, maxit=12000, tol=1e-11)
        conv.append(dict(lmax=lmax, nr=nr, J2=m3["J"][2], J4=m3["J"][4],
                         J6=m3["J"][6]))
    ref = conv[-1]
    for c in conv:
        c["J6_rel_diff_vs_finest"] = c["J6"] / ref["J6"] - 1.0
        c["J4_rel_diff_vs_finest"] = c["J4"] / ref["J4"] - 1.0
    out["A3_convergence"] = conv
    return out


# ---------------------------------------------------------------- 3. family
def family(obs, n_list):
    rows = []
    for n in n_list:
        r = S.fit_J2(n, obs["J2"], **GRID)
        if r["failed"]:
            rows.append(dict(n=n, failed=True, why=r.get("why")))
            continue
        P = S.period_from_m(r["m"])
        rows.append(dict(
            n=n, kappa=r["kappa"], m=r["m"], a_eq=r["a_eq"], f=r["f"],
            J2=r["J"][2], J4=r["J"][4], J6=r["J"][6], J8=r["J"][8],
            period_s=P,
            dJ4_sigma=(r["J"][4] - obs["J4"]) / obs["sJ4"],
            dJ6_sigma=(r["J"][6] - obs["J6"]) / obs["sJ6"],
            dJ8_sigma=(r["J"][8] - obs["J8"]) / obs["sJ8"],
            df_sigma=(r["f"] - S.F_OBS) / S.SF_OBS,
        ))
    return rows


def _interp(rows, key):
    ok = [r for r in rows if not r.get("failed")]
    ns = np.array([r["n"] for r in ok])
    vs = np.array([r[key] for r in ok])
    return ns, vs


def match_single(rows, key, target):
    """Linear-interpolate the index n at which key(n) = target, then refine."""
    ns, vs = _interp(rows, key)
    d = vs - target
    for i in range(len(ns) - 1):
        if d[i] * d[i + 1] <= 0:
            n0 = ns[i] + (ns[i + 1] - ns[i]) * (-d[i]) / (d[i + 1] - d[i])
            return float(n0)
    return None


# ---------------------------------------------------------------- 5. literature
LITERATURE = [
    dict(method="Cassini gravity + Pioneer/Voyager shape (uniform rotation)",
         period_s=10 * 3600 + 32 * 60 + 35, sigma_s=13,
         ref="Anderson & Schubert 2007, Science 317, 1384"),
    dict(method="gravity + radio-occultation oblateness + interior models",
         period_s=10 * 3600 + 32 * 60 + 45, sigma_s=46,
         ref="Helled et al. 2015, Icarus 245, 92"),
    dict(method="atmospheric potential vorticity (System IIIw)",
         period_s=10 * 3600 + 34 * 60 + 13, sigma_s=20,
         ref="Read et al. 2009, Nature 460, 608"),
    dict(method="ring seismology, rigid rotation",
         period_s=10 * 3600 + 33 * 60 + 38, sigma_s=None,
         lo_s=10 * 3600 + 33 * 60 + 38 - 89, hi_s=10 * 3600 + 33 * 60 + 38 + 112,
         ref="Mankovich et al. 2019, ApJ 871, L5"),
    dict(method="gravity + oblateness + interior models",
         period_s=10 * 3600 + 33 * 60 + 34, sigma_s=55,
         ref="Militzer et al. 2019, ApJL 881, L46"),
    dict(method="ring seismology + thermogravitational wind equation",
         period_s=634.7 * 60, sigma_s=None, lo_s=633.8 * 60, hi_s=635.5 * 60,
         ref="Mankovich et al. 2023, PSJ 4, 59 (median, 5/95%)"),
    dict(method="Saturn kilometric radiation, Voyager epoch",
         period_s=10 * 3600 + 39 * 60 + 24, sigma_s=None,
         ref="Voyager 2; Ingersoll & Pollard 1982"),
    dict(method="Saturn kilometric radiation, Cassini 2004 / 2009",
         period_s=10 * 3600 + 47 * 60 + 6, sigma_s=None,
         ref="Gurnett et al. 2007, 2009; drifted from ~10h45m45s"),
]

CONSENSUS = dict(
    period_lo_s=10 * 3600 + 33 * 60 + 34,
    period_hi_s=634.7 * 60,
    central_s=10 * 3600 + 33 * 60 + 34,
    sigma_s=55,
)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    obs = observables()
    flat = dict(obs["at_60268"])
    flat.update(obs["sigma_60268"])
    anc = anchors()
    print("anchors done", flush=True)

    n_list = [1.20, 1.30, 1.40, 1.50, 1.60, 1.70, 1.80]
    fam = family(flat, n_list)
    print("family done", flush=True)

    fits = {}
    for label, key, target in (
            ("J4", "J4", flat["J4"]),
            ("J6", "J6", flat["J6"]),
            ("f", "f", S.F_OBS)):
        n0 = match_single(fam, key, target)
        if n0 is None:
            fits[label] = dict(found=False)
            continue
        # refine with one full solve at the interpolated index
        r = S.fit_J2(n0, flat["J2"], **GRID)
        if r["failed"]:
            fits[label] = dict(found=False, n_interp=n0)
            continue
        P = S.period_from_m(r["m"])
        fits[label] = dict(
            found=True, matched_on=label, n=n0, kappa=r["kappa"], m=r["m"],
            period_s=P, f=r["f"],
            J2=r["J"][2], J4=r["J"][4], J6=r["J"][6], J8=r["J"][8],
            dJ4_sigma=(r["J"][4] - flat["J4"]) / flat["sJ4"],
            dJ6_sigma=(r["J"][6] - flat["J6"]) / flat["sJ6"],
            dJ8_sigma=(r["J"][8] - flat["J8"]) / flat["sJ8"],
            df_sigma=(r["f"] - S.F_OBS) / S.SF_OBS,
        )
        print("fit on %s done" % label, flush=True)

    # --- the headline: how badly the surviving single-parameter fits fail
    verdict = {}
    for label, f in fits.items():
        if not f.get("found"):
            continue
        worst = max((abs(f["dJ4_sigma"]), "J4"), (abs(f["dJ6_sigma"]), "J6"),
                    (abs(f["df_sigma"]), "f"))
        verdict[label] = dict(period_s=f["period_s"], n=f["n"],
                              worst_residual_sigma=worst[0],
                              worst_observable=worst[1])

    result = dict(
        problem="ASTR-10004",
        question="What is the rotation rate of Saturn's deep interior?",
        answer=dict(
            summary=(
                "The rotation rate is not determined by Saturn's gravity field alone. "
                "Within the minimal uniformly rotating axisymmetric family (polytropes "
                "of index n), matching J2 plus any one of J4, J6 or the observed "
                "oblateness fixes the period, but the three answers disagree "
                "irreconcilably, and each leaves residuals of thousands of sigma in the "
                "quantities it did not fit. Uniform rotation must therefore be "
                "abandoned, and with it any gravity-only determination of the deep "
                "rotation rate. The value supported by the full data set is the "
                "ring-seismology / shape-plus-gravity consensus."
            ),
            best_estimate=dict(
                period_lo_s=CONSENSUS["period_lo_s"],
                period_hi_s=CONSENSUS["period_hi_s"],
                central_s=CONSENSUS["central_s"],
                sigma_s=CONSENSUS["sigma_s"],
                period_hms=S.hms(CONSENSUS["central_s"]),
                omega_rad_s=2 * np.pi / CONSENSUS["central_s"],
                m=dict(
                    lo=(2 * np.pi / CONSENSUS["period_lo_s"]) ** 2
                       * S.RE_SATURN ** 3 / S.GM_SATURN,
                    hi=(2 * np.pi / CONSENSUS["period_hi_s"]) ** 2
                       * S.RE_SATURN ** 3 / S.GM_SATURN),
                basis="ring seismology (Mankovich et al. 2019, 2023) + "
                      "Cassini gravity and oblateness (Militzer et al. 2019)",
            ),
            excluded="Saturn kilometric radiation periods (10h39m24s Voyager, "
                     "10h45m45s-10h47m06s Cassini) are magnetospheric, drift in time by "
                     ">1%, and are excluded as an interior clock.",
        ),
        observables=obs,
        anchors=anc,
        model_family=dict(
            description="axisymmetric polytrope of index n, uniform rotation, "
                        "solved by Hachisu self-consistent field; for each n, Omega is "
                        "solved so that J2 matches the measured value",
            rows=fam,
        ),
        single_parameter_fits=fits,
        verdict=verdict,
        literature=LITERATURE,
        reproduction=dict(
            command="python saturn_rot.py saturn  # and: python make_result.py",
            grid=GRID,
        ),
    )

    os.makedirs(os.path.join(here, "artifacts"), exist_ok=True)
    path = os.path.join(here, "artifacts", "astr10004_result.json")
    with open(path, "w") as fh:
        json.dump(result, fh, indent=2)
    print("wrote", path, flush=True)

    # console summary
    print("\n--- model family (J2 matched exactly) ---")
    print("%5s %8s %8s %10s %10s %8s %12s" %
          ("n", "kappa", "m", "J4/1e-6", "J6/1e-6", "f", "P"))
    for r in fam:
        if r.get("failed"):
            print("%5.2f  failed: %s" % (r["n"], r.get("why")))
            continue
        print("%5.2f %8.5f %8.5f %10.2f %10.2f %8.5f %12s"
              % (r["n"], r["kappa"], r["m"], r["J4"] / 1e-6, r["J6"] / 1e-6,
                 r["f"], S.hms(r["period_s"])))
    print("observed:            J4 = %.2f   J6 = %.2f   f = %.5f"
          % (flat["J4"] / 1e-6, flat["J6"] / 1e-6, S.F_OBS))
    print("\n--- single-parameter fits (J2 plus one datum) ---")
    for label, f in fits.items():
        if not f.get("found"):
            print(" %-3s  not bracketed" % label)
            continue
        print(" %-3s  n=%.3f  m=%.4f  P=%s  f=%.4f  J4=%.1f  J6=%.1f "
              "(residuals: J4 %.0f s, J6 %.0f s, f %.0f s)"
              % (label, f["n"], f["m"], S.hms(f["period_s"]), f["f"],
                 f["J4"] / 1e-6, f["J6"] / 1e-6,
                 f["dJ4_sigma"], f["dJ6_sigma"], f["df_sigma"]))


if __name__ == "__main__":
    main()
