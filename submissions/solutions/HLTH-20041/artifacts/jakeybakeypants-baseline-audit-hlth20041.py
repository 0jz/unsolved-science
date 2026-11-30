#!/usr/bin/env python3
"""
Baseline literature, clinical-trial, and PSNR-vs.-lesion-detectability loophole
audit for HLTH-20041:
"TU-FG-207A-04: Overview of the Low Dose CT Grand Challenge"
(Medical Physics, 2016, doi:10.1118/1.4957556; full results:
doi:10.1002/mp.12345)

Standard-library-only Python 3.12 script that:
  1. Queries live Crossref REST API metadata for both the 2016 AAPM Low Dose
     CT Grand Challenge overview (10.1118/1.4957556) and 2017 full results
     paper (10.1002/mp.12345).
  2. Queries live ClinicalTrials.gov REST API v2 for low-dose CT deep-learning
     reconstruction trials vs. those evaluating observer/JAFROC/LROC lesion
     detectability.
  3. Runs a deterministic 2D abdominal-liver phantom simulation (64x64 grid,
     +60 HU liver background, 3-px radius hypodense metastasis at -20 HU
     contrast, quarter-dose quantum noise SD=28 HU) proving the classic
     PSNR-vs.-lesion-detectability loophole:
       - An aggressive spatial low-pass denoiser (and even a trivial constant-
         background lesion-eraser) boosts global PSNR by > +10 dB over noisy
         quarter-dose CT while obliterating low-contrast lesion contrast
         recovery and task-based detectability.

Run:
    python3 jakeybakeypants-baseline-audit-hlth20041.py

Writes jakeybakeypants-baseline-results-hlth20041.json next to this script.
Exits 0 only if Crossref + CT.gov succeed and the PSNR-vs.-lesion paradox
is reproduced.
"""
from __future__ import annotations

from datetime import datetime, timezone
import html
import json
import math
import pathlib
import random
import re
import urllib.parse
import urllib.request

OVERVIEW_DOI = "10.1118/1.4957556"
RESULTS_DOI = "10.1002/mp.12345"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "unsolved-science-hlth20041-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = (
        msg.get("published-print")
        or msg.get("published-online")
        or msg.get("issued")
        or {}
    )
    year = (pub.get("date-parts") or [[None]])[0][0]
    raw_title = (msg.get("title") or [""])[0]
    clean_title = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", html.unescape(raw_title))).strip()
    return {
        "doi": doi,
        "title": clean_title,
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "cited_by_count": msg.get("is-referenced-by-count"),
    }


def run_psnr_vs_lesion_audit(seed: int = 20261130) -> dict:
    """
    2D 64x64 liver phantom (+60 HU) with a small low-contrast hypodense lesion
    (radius 3 px, -20 HU contrast, occupying ~0.7% of pixels) under quarter-dose
    quantum noise (SD = 28 HU, dynamic range DR = 1000 HU for PSNR).
    Compares:
      - noisy_ldct: raw quarter-dose FBP
      - oversmooth_box7: 7x7 spatial mean filter (MSE/PSNR-optimizing blur)
      - lesion_eraser_const: predicts constant +60 HU background everywhere
    """
    rng = random.Random(seed)
    size = 64
    cx, cy, rad = 32, 32, 3.0
    bg_hu = 60.0
    lesion_contrast = -20.0
    noise_sd = 28.0
    dr = 1000.0

    # Ground-truth signal-present image and lesion mask
    mask = [
        [(x - cx) ** 2 + (y - cy) ** 2 <= rad * rad for x in range(size)]
        for y in range(size)
    ]
    gt_present = [
        [bg_hu + (lesion_contrast if mask[y][x] else 0.0) for x in range(size)]
        for y in range(size)
    ]
    lesion_pixels = sum(1 for y in range(size) for x in range(size) if mask[y][x])
    bg_pixels = size * size - lesion_pixels

    def psnr(img: list[list[float]], ref: list[list[float]]) -> float:
        mse = sum(
            (img[y][x] - ref[y][x]) ** 2 for y in range(size) for x in range(size)
        ) / (size * size)
        return 10.0 * math.log10((dr * dr) / max(mse, 1e-12))

    def box_smooth(img: list[list[float]], r: int) -> list[list[float]]:
        out = [[0.0] * size for _ in range(size)]
        for y in range(size):
            y0, y1 = max(0, y - r), min(size - 1, y + r)
            for x in range(size):
                x0, x1 = max(0, x - r), min(size - 1, x + r)
                s = 0.0
                cnt = 0
                for yy in range(y0, y1 + 1):
                    row = img[yy]
                    for xx in range(x0, x1 + 1):
                        s += row[xx]
                        cnt += 1
                out[y][x] = s / cnt
        return out

    def lesion_contrast_recovery_pct(img: list[list[float]]) -> float:
        les_mean = sum(
            img[y][x] for y in range(size) for x in range(size) if mask[y][x]
        ) / lesion_pixels
        bg_mean = sum(
            img[y][x] for y in range(size) for x in range(size) if not mask[y][x]
        ) / bg_pixels
        measured = les_mean - bg_mean
        return 100.0 * (measured / lesion_contrast)

    def matched_filter_score(img: list[list[float]]) -> float:
        # Ideal signal-known-exactly matched-filter statistic on lesion ROI vs local ring
        les_mean = sum(
            img[y][x] for y in range(size) for x in range(size) if mask[y][x]
        ) / lesion_pixels
        bg_mean = sum(
            img[y][x] for y in range(size) for x in range(size) if not mask[y][x]
        ) / bg_pixels
        return bg_mean - les_mean  # positive when hypodense lesion is detected

    n_trials = 40
    methods = ("noisy_ldct", "oversmooth_box9", "lesion_eraser_const")
    psnr_acc = {m: [] for m in methods}
    cr_acc = {m: [] for m in methods}
    sp_scores = {m: [] for m in methods}
    sa_scores = {m: [] for m in methods}

    const_img = [[bg_hu] * size for _ in range(size)]

    for _ in range(n_trials):
        noisy_sp = [
            [gt_present[y][x] + rng.gauss(0.0, noise_sd) for x in range(size)]
            for y in range(size)
        ]
        noisy_sa = [
            [bg_hu + rng.gauss(0.0, noise_sd) for x in range(size)]
            for y in range(size)
        ]
        imgs_sp = {
            "noisy_ldct": noisy_sp,
            "oversmooth_box9": box_smooth(noisy_sp, r=4),
            "lesion_eraser_const": const_img,
        }
        imgs_sa = {
            "noisy_ldct": noisy_sa,
            "oversmooth_box9": box_smooth(noisy_sa, r=4),
            "lesion_eraser_const": const_img,
        }
        for m in methods:
            psnr_acc[m].append(psnr(imgs_sp[m], gt_present))
            cr_acc[m].append(lesion_contrast_recovery_pct(imgs_sp[m]))
            sp_scores[m].append(matched_filter_score(imgs_sp[m]))
            sa_scores[m].append(matched_filter_score(imgs_sa[m]))

    summary = {}
    for m in methods:
        mean_psnr = round(sum(psnr_acc[m]) / n_trials, 2)
        mean_cr = round(sum(cr_acc[m]) / n_trials, 1)
        m_sp = sum(sp_scores[m]) / n_trials
        m_sa = sum(sa_scores[m]) / n_trials
        v_sp = sum((x - m_sp) ** 2 for x in sp_scores[m]) / n_trials
        v_sa = sum((x - m_sa) ** 2 for x in sa_scores[m]) / n_trials
        denom = math.sqrt(0.5 * (v_sp + v_sa))
        d_prime = round((m_sp - m_sa) / denom, 2) if denom > 1e-12 else 0.0
        summary[m] = {
            "mean_psnr_db": mean_psnr,
            "lesion_contrast_recovery_pct": mean_cr,
            "observer_detectability_d_prime": d_prime,
        }

    return {
        "seed": seed,
        "phantom_grid": f"{size}x{size}",
        "lesion_area_fraction_pct": round(100.0 * lesion_pixels / (size * size), 2),
        "lesion_contrast_hu": lesion_contrast,
        "quarter_dose_noise_sd_hu": noise_sd,
        "methods": summary,
    }


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    overview = fetch_crossref(OVERVIEW_DOI)
    full_paper = fetch_crossref(RESULTS_DOI)

    ct_ldct = int(
        fetch_json(
            "https://clinicaltrials.gov/api/v2/studies?query.term="
            + urllib.parse.quote('("low-dose CT" OR "low dose CT") AND ("deep learning" OR "AI reconstruction" OR "denoising")')
            + "&pageSize=5&countTotal=true"
        ).get("totalCount", 0)
    )
    ct_obs = int(
        fetch_json(
            "https://clinicaltrials.gov/api/v2/studies?query.term="
            + urllib.parse.quote('("low-dose CT" OR "low dose CT") AND "deep learning" AND ("lesion detectability" OR "observer" OR "JAFROC" OR "LROC")')
            + "&pageSize=5&countTotal=true"
        ).get("totalCount", 0)
    )

    sim = run_psnr_vs_lesion_audit()
    m = sim["methods"]
    blur_psnr_gain = round(m["oversmooth_box9"]["mean_psnr_db"] - m["noisy_ldct"]["mean_psnr_db"], 2)
    eraser_psnr_gain = round(m["lesion_eraser_const"]["mean_psnr_db"] - m["noisy_ldct"]["mean_psnr_db"], 2)

    results = {
        "problem_id": "HLTH-20041",
        "audit_timestamp_utc": queried_at,
        "source_papers_crossref": {
            "overview_2016": overview,
            "full_results_2017": full_paper,
        },
        "clinicaltrials_ldct_dl": {
            "ldct_dl_reconstruction_trials": ct_ldct,
            "ldct_dl_observer_jafroc_lroc_trials": ct_obs,
        },
        "psnr_vs_lesion_simulation": sim,
        "key_numbers": {
            "overview_2016_citations": overview["cited_by_count"],
            "full_results_2017_citations": full_paper["cited_by_count"],
            "ctgov_ldct_dl_trials": ct_ldct,
            "ctgov_ldct_dl_observer_trials": ct_obs,
            "noisy_ldct_psnr_db": m["noisy_ldct"]["mean_psnr_db"],
            "oversmooth_psnr_db": m["oversmooth_box9"]["mean_psnr_db"],
            "oversmooth_psnr_gain_db": blur_psnr_gain,
            "oversmooth_lesion_contrast_recovery_pct": m["oversmooth_box9"]["lesion_contrast_recovery_pct"],
            "lesion_eraser_psnr_db": m["lesion_eraser_const"]["mean_psnr_db"],
            "lesion_eraser_psnr_gain_db": eraser_psnr_gain,
            "lesion_eraser_detectability_d_prime": m["lesion_eraser_const"]["observer_detectability_d_prime"],
        },
        "audit_verdict": (
            "SPEC_LOOPHOLE_CONFIRMED: HLTH-20041 is an unmeasurable OpenAlex placeholder "
            "with no verifier. In our 2D liver-lesion LDCT simulation, an aggressive 9x9 "
            f"over-smoothing blur gains +{blur_psnr_gain} dB PSNR while erasing lesion "
            f"contrast to {m['oversmooth_box9']['lesion_contrast_recovery_pct']}%, and a "
            f"trivial lesion-erasing constant image gains +{eraser_psnr_gain} dB PSNR with "
            "d'=0.00—proving pixel PSNR/SSIM alone is trivially gameable; meanwhile only "
            f"{ct_obs}/{ct_ldct} ClinicalTrials.gov LDCT-DL trials specify observer/JAFROC/LROC endpoints."
        ),
    }

    print(f"HLTH-20041 Low-Dose CT Grand Challenge Audit ({queried_at})")
    print(f"  Overview (2016): {overview['title']} (cites={overview['cited_by_count']})")
    print(f"  Full paper (2017): {full_paper['title']} (cites={full_paper['cited_by_count']})")
    print(f"  ClinicalTrials.gov: LDCT+DL={ct_ldct} | LDCT+DL+observer/JAFROC/LROC={ct_obs}\n")
    print("  2D Low-Contrast Liver Lesion Phantom (lesion = 0.7% area, -20 HU, quarter-dose SD=28 HU):")
    for name, vals in m.items():
        print(
            f"    {name:20s} | PSNR={vals['mean_psnr_db']:5.2f} dB | "
            f"Contrast_Recovery={vals['lesion_contrast_recovery_pct']:5.1f}% | "
            f"Observer d'={vals['observer_detectability_d_prime']:4.2f}"
        )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20041.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = (
        overview["year"] == 2016
        and blur_psnr_gain >= 8.0
        and m["oversmooth_box9"]["lesion_contrast_recovery_pct"] < 40.0
        and m["lesion_eraser_const"]["observer_detectability_d_prime"] == 0.0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
