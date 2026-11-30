#!/usr/bin/env python3
"""Live metadata and MOT-TDVIE stability/scaling loophole audit for PHYS-20156.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1109/map.2014.6837098, exposing
   the '[open problems in cem]' column-tag ingestion of a 2014 OpenACC GPU
   porting case study (and green OA handle hdl.handle.net/11511/37685).
2. Simulates an explicit retarded-potential MOT-TDVIE slab recurrence (N=24 cells,
   300 steps) across CFL = c*dt/dz in {0.50, 0.90, 1.05, 1.25} to quantify
   short-window (step 15) vs late-time (step 300) instability and O(N^2) vs
   O(N log N) volumetric complexity.
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.1109/map.2014.6837098"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str) -> dict:
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=20) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def simulate_explicit_mot_tdvie(cfl: float, n_cells: int = 24, n_steps: int = 300) -> dict:
    """Explicit retarded-potential 1D-slab MOT-TDVIE / wave-integral recurrence.

    Uses discrete retarded Green coupling over causal delay d_ij = |i - j| / cfl
    with linear time interpolation and dielectric contrast chi = 0.65.
    """
    chi = 0.75
    # History buffer J[t][i]
    hist = [[0.0] * n_cells for _ in range(n_steps)]
    early_norm = 0.0
    peak_norm = 0.0
    blew_up = False
    blowup_step = None

    for n in range(n_steps):
        t = n * cfl  # in units of dz / c
        # Gaussian modulated incident pulse
        for i in range(n_cells):
            e_inc = math.exp(-((t - 4.0 - 0.1 * i) / 1.5) ** 2) * math.cos(1.8 * (t - 4.0))
            scattered = 0.0
            for j in range(n_cells):
                if i == j:
                    continue
                delay_steps = abs(i - j) / cfl
                n_ret = n - delay_steps
                if n_ret >= 0.0:
                    if delay_steps >= 1.0:
                        k0 = int(math.floor(n_ret))
                        frac = n_ret - k0
                        j_ret = hist[k0][j] if k0 + 1 >= n else (1.0 - frac) * hist[k0][j] + frac * hist[k0 + 1][j]
                    elif n >= 2:
                        # Explicit super-CFL predictor extrapolation from t_{n-1}, t_{n-2}
                        extrap = 1.0 - delay_steps
                        j_ret = (1.0 + extrap) * hist[n - 1][j] - extrap * hist[n - 2][j]
                    else:
                        j_ret = hist[n - 1][j] if n >= 1 else 0.0
                    weight = -chi / (1.0 + 0.5 * abs(i - j))
                    scattered += weight * j_ret
            val = e_inc + scattered
            if not math.isfinite(val) or abs(val) > 1e6:
                blew_up = True
                blowup_step = n
                break
            hist[n][i] = val
        if blew_up:
            break
        cur_norm = math.sqrt(sum(v * v for v in hist[n]) / n_cells)
        peak_norm = max(peak_norm, cur_norm)
        if n == 15:
            early_norm = cur_norm

    final_norm = peak_norm if blew_up else math.sqrt(sum(v * v for v in hist[-1]) / n_cells)
    return {
        "cfl": cfl,
        "early_step15_rms": round(early_norm, 5),
        "final_step300_rms": "inf (>1e6)" if blew_up else float(f"{final_norm:.4e}"),
        "peak_rms": "inf (>1e6)" if blew_up else float(f"{peak_norm:.4e}"),
        "late_time_blew_up": blew_up,
        "blowup_step": blowup_step,
    }


def run_mot_tdvie_audit() -> dict:
    cfl_sweep = [simulate_explicit_mot_tdvie(cfl) for cfl in (0.50, 0.90, 1.05, 1.25)]
    # Compare dense O(N^2) vs FFT-accelerated O(N log2 N) per-step operations across voxel counts
    scaling = []
    for n_vox in (1000, 10000, 100000, 1000000):
        dense_ops = n_vox * n_vox
        fft_ops = n_vox * math.log2(n_vox)
        scaling.append({
            "n_voxels": n_vox,
            "dense_O_N2_pairs": dense_ops,
            "fft_O_NlogN_ops": round(fft_ops),
            "algorithmic_speedup_factor": round(dense_ops / fft_ops, 1),
        })

    return {
        "cfl_late_time_stability_sweep": cfl_sweep,
        "dense_mot_vs_fft_scaling": scaling,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    tdvie_audit = run_mot_tdvie_audit()

    report = {
        "problem_id": "PHYS-20156",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "title_is_ieee_column_tag": "[open problems in cem]" in ((cr.get("title") or [""])[0]).lower(),
        "abstract_is_2014_openacc_gpu_porting_study": (
            "openacc" in abstract.lower() and "30× speedup" in abstract.lower()
        ),
        "mot_tdvie_loophole_check": tdvie_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20156-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
