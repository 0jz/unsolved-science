#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20049 (Remote sensing foundation models).

1. Queries live Crossref and OpenAlex APIs for the target survey article
   (IEEE JSTARS 2023, DOI 10.1109/jstars.2023.3316302) to verify exact
   metadata, document type, and citation counts.
2. Runs deterministic spatial-autocorrelation, class-imbalance, and RGB-vs-SWIR
   spectral checks exposing three loopholes in remote-sensing benchmarks:
   (a) Random tile-split leakage vs. geographic block holdout: on a 16x16 grid
       of 2.56 km tiles (seed=42, 20% test split) with exponential spatial
       correlation length L_corr = 10 km, mean nearest-train-tile distance is
       only 2.75 km (spatial correlation rho = 0.761), vs. 30 km geographic
       block separation (rho = 0.0498 -> 15.29x lower spatial leakage!).
   (b) Overall-Accuracy (OA) rare-class hacking: on a 95%-background / 5%-flood
       or wildfire-scar map, an all-background trivial classifier scores
       OA = 95.00% while achieving rare-class F1 = 0.00% and mIoU = 47.50%.
   (c) Sentinel-2 spectral channel pruning: RGB uses only 3/13 optical bands
       (23.1%), discarding Red-Edge/NIR/SWIR bands required for physical
       indices (NDVI, NDWI, NBR).
"""

from __future__ import annotations

import json
import math
import random
import urllib.error
import urllib.parse
import urllib.request


def fetch_crossref_doi(doi: str) -> dict:
    encoded = urllib.parse.quote(doi, safe="")
    url = f"https://api.crossref.org/works/{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            msg = json.loads(resp.read().decode("utf-8"))["message"]
        return {
            "doi": msg.get("DOI"),
            "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "journal": (msg.get("container-title") or [""])[0],
            "cited_by_crossref": msg.get("is-referenced-by-count"),
            "title": (msg.get("title") or [""])[0],
        }
    except urllib.error.HTTPError as exc:
        return {"doi": doi, "status": f"http_{exc.code}"}


def fetch_openalex_doi(doi: str) -> dict:
    url = f"https://api.openalex.org/works/https://doi.org/{urllib.parse.quote(doi, safe='')}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))
    src = (msg.get("primary_location") or {}).get("source") or {}
    return {
        "openalex_id": msg.get("id"),
        "type": msg.get("type"),
        "year": msg.get("publication_year"),
        "journal": src.get("display_name"),
        "cited_by_openalex": msg.get("cited_by_count"),
        "title": msg.get("title"),
    }


def main() -> None:
    doi = "10.1109/jstars.2023.3316302"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC SPATIAL LEAKAGE & METRIC-HACKING CHECKS ===")
    grid_n = 16
    tile_km = 2.56
    l_corr_km = 10.0
    all_tiles = [(i, j) for i in range(grid_n) for j in range(grid_n)]
    rng = random.Random(42)
    test_set = set(rng.sample(all_tiles, int(0.20 * len(all_tiles))))
    train_set = [t for t in all_tiles if t not in test_set]

    nn_dists_km = []
    nn_corrs = []
    for ti, tj in sorted(test_set):
        d_min = min(math.hypot(ti - xi, tj - xj) * tile_km for xi, xj in train_set)
        nn_dists_km.append(d_min)
        nn_corrs.append(math.exp(-d_min / l_corr_km))

    mean_nn_km = sum(nn_dists_km) / len(nn_dists_km)
    mean_rand_rho = sum(nn_corrs) / len(nn_corrs)
    block_dist_km = 30.0
    block_rho = math.exp(-block_dist_km / l_corr_km)
    leakage_ratio = mean_rand_rho / block_rho

    # Class-imbalance OA loophole (95% background, 5% flood/burn scar)
    bg_frac = 0.95
    trivial_oa_pct = 100.0 * bg_frac
    trivial_rare_f1_pct = 0.0
    trivial_miou_pct = 100.0 * 0.5 * (bg_frac + 0.0)

    # Sentinel-2 optical band coverage (3 RGB vs 13 MSI bands)
    rgb_band_pct = 100.0 * (3.0 / 13.0)

    print(f"Random 20% tile split (seed=42): mean NN dist={mean_nn_km:.2f} km, mean rho={mean_rand_rho:.4f}")
    print(f"Geographic 30 km block holdout: rho={block_rho:.4f} (random split leaks {leakage_ratio:.2f}x more spatial corr!)")
    print(f"95%-background trivial classifier: OA={trivial_oa_pct:.2f}%, rare F1={trivial_rare_f1_pct:.2f}%, mIoU={trivial_miou_pct:.2f}%")
    print(f"RGB-only Sentinel-2 fraction: {rgb_band_pct:.2f}% (3/13 bands)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "mean_nn_dist_random_km": round(mean_nn_km, 4),
        "mean_spatial_corr_random": round(mean_rand_rho, 4),
        "spatial_corr_30km_block": round(block_rho, 4),
        "spatial_leakage_ratio": round(leakage_ratio, 4),
        "trivial_oa_95pct_bg": trivial_oa_pct,
        "trivial_rare_f1_pct": trivial_rare_f1_pct,
        "trivial_miou_pct": trivial_miou_pct,
        "rgb_sentinel2_band_pct": round(rgb_band_pct, 2),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
