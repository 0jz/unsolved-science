#!/usr/bin/env python3
"""Zero-dependency spec-audit verification script for ARXC-30054.

Checks:
1. Local catalog metadata in web/data/shards/formal-sciences.json and missing verifier repo.
2. Live arXiv metadata and HTML section taxonomy for arXiv:2103.17128v1 (Hamdi et al., 2021).
3. Deterministic algorithmic loophole demonstrations grounded in Hamdi et al. Sec 3:
   - Non-IID Spatiotemporal Split Leakage (Sec 3.1.3): random K-fold CV vs. blocked
     spatiotemporal holdout on a deterministic AR(1)+spatial-neighbor field.
   - Modifiable Areal Unit Problem / Region Discretization (Sec 3.3): aggregation bias
     and Pearson correlation reversal across 8x8 -> 4x4 -> 2x2 grid granularities.
"""

from __future__ import annotations

import html
import json
import math
import os
import random
import re
import urllib.request
from pathlib import Path

ARXIV_ABS_URL = "https://arxiv.org/abs/2103.17128v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2103.17128v1"
USER_AGENT = "unsolved-science-spec-audit/1.0 (+https://github.com/Okidoki9903/unsolved-science)"


def fetch_text(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", errors="replace")


def parse_arxiv_metadata() -> dict:
    abs_html = fetch_text(ARXIV_ABS_URL)
    title_match = re.search(r'<meta name="citation_title" content="([^"]+)"', abs_html)
    authors = re.findall(r'<meta name="citation_author" content="([^"]+)"', abs_html)
    date_match = re.search(r'<meta name="citation_date" content="([^"]+)"', abs_html)
    subj_match = re.search(
        r'<td class="tablecell subjects">(.*?)</td>', abs_html, flags=re.S
    )
    abstract_match = re.search(
        r'<blockquote class="abstract mathjax">(.*?)</blockquote>', abs_html, flags=re.S
    )

    subjects_clean = (
        re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", subj_match.group(1))).strip()
        if subj_match
        else ""
    )
    abstract_clean = (
        re.sub(
            r"\s+",
            " ",
            re.sub(r"<[^>]+>", "", html.unescape(abstract_match.group(1))),
        )
        .replace("Abstract:", "", 1)
        .strip()
        if abstract_match
        else ""
    )

    html_body = fetch_text(ARXIV_HTML_URL)
    raw_headings = re.findall(r"<h([1-4])[^>]*>(.*?)</h\1>", html_body, flags=re.S)
    headings = [
        re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", html.unescape(text))).strip()
        for _, text in raw_headings
    ]
    headings = [h for h in headings if h]
    sec3_subs = [h for h in headings if re.match(r"^3\.\d+", h)]
    sec4_subs = [h for h in headings if re.match(r"^4\.\d+", h)]
    sec5_subs = [h for h in headings if re.match(r"^5\.\d+", h)]

    return {
        "arxiv_id": "2103.17128v1",
        "title": html.unescape(title_match.group(1)) if title_match else "",
        "author_count": len(authors),
        "authors": authors,
        "citation_date": date_match.group(1) if date_match else "",
        "subjects": subjects_clean,
        "abstract_chars": len(abstract_clean),
        "html_heading_count": len(headings),
        "sec3_subsections": len(sec3_subs),
        "sec4_subsections": len(sec4_subs),
        "sec5_subsections": len(sec5_subs),
    }


def inspect_catalog(repo_root: Path) -> dict:
    shard_path = repo_root / "web" / "data" / "shards" / "formal-sciences.json"
    with shard_path.open("r", encoding="utf-8") as f:
        data = json.load(f)
    items = data.get("problems", data) if isinstance(data, dict) else data
    entry = next(item for item in items if item.get("id") == "ARXC-30054")
    verifier_rel = entry["verification"]["verifier_repo"]
    return {
        "problem_id": entry["id"],
        "catalog_field": entry["field"],
        "catalog_subfield": entry["subfield"],
        "scinet_subfield_id": entry["scinet_subfield_id"],
        "statement_chars": len(entry["statement"]),
        "statement_truncated_ellipsis": entry["statement"].endswith("..."),
        "verification_tier": entry["verification"]["tier"],
        "verification_adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_repo_exists": (repo_root / verifier_rel).exists(),
    }


def simulate_non_iid_split_leakage() -> dict:
    """Deterministic AR(1)+spatial-diffusion field showing random-CV leakage vs blocked holdout."""
    rng = random.Random(30054)
    rows, cols, steps = 8, 8, 40
    phi_t = 0.85
    phi_s = 0.12

    field = [[[0.0 for _ in range(cols)] for _ in range(rows)] for _ in range(steps)]
    for t in range(steps):
        for r in range(rows):
            for c in range(cols):
                spatial_drift = 0.6 * math.sin(0.7 * r + 0.5 * c)
                noise = rng.gauss(0.0, 0.25)
                if t == 0:
                    field[t][r][c] = spatial_drift + noise
                else:
                    nbr_avg = 0.25 * (
                        field[t - 1][(r - 1) % rows][c]
                        + field[t - 1][(r + 1) % rows][c]
                        + field[t - 1][r][(c - 1) % cols]
                        + field[t - 1][r][(c + 1) % cols]
                    )
                    field[t][r][c] = (
                        (1.0 - phi_t - phi_s) * spatial_drift
                        + phi_t * field[t - 1][r][c]
                        + phi_s * nbr_avg
                        + noise
                    )

    # Evaluator A (Loophole): Random 5-fold split lets a predictor query adjacent t-1, t+1,
    # and immediate spatial neighbors at the SAME time step t from the training fold.
    # Evaluator B (Anti-loophole): Chronological + spatial block holdout (t >= 30, r >= 4, c >= 4)
    # permits only observed historical block mean from t < 30 outside the held-out quadrant.
    indices = [(t, r, c) for t in range(1, steps - 1) for r in range(rows) for c in range(cols)]
    shuffled = list(indices)
    rng.shuffle(shuffled)
    fold_size = len(shuffled) // 5
    test_random = set(shuffled[:fold_size])

    def rmse(errs: list[float]) -> float:
        return math.sqrt(sum(e * e for e in errs) / len(errs))

    leak_errs = []
    for t, r, c in test_random:
        # Temporal interpolation from unheld t-1 and t+1 neighbors if in train fold, else spatial nbrs
        candidates = []
        for dt, dr, dc in [(-1, 0, 0), (1, 0, 0), (0, -1, 0), (0, 1, 0), (0, 0, -1), (0, 0, 1)]:
            nt, nr, nc = t + dt, (r + dr) % rows, (c + dc) % cols
            if (nt, nr, nc) not in test_random:
                candidates.append(field[nt][nr][nc])
        pred = sum(candidates) / len(candidates)
        leak_errs.append(field[t][r][c] - pred)

    # Blocked holdout: predict held-out quadrant (r >= 4, c >= 4) for future steps t >= 30
    # using only observable pre-cutoff spatial-block baseline (without future or co-located test leakage)
    train_vals = [
        field[t][r][c]
        for t in range(30)
        for r in range(rows)
        for c in range(cols)
        if not (r >= 4 and c >= 4)
    ]
    global_train_mean = sum(train_vals) / len(train_vals)
    blocked_errs = [
        field[t][r][c] - global_train_mean
        for t in range(30, steps)
        for r in range(4, rows)
        for c in range(4, cols)
    ]

    leak_rmse = rmse(leak_errs)
    blocked_rmse = rmse(blocked_errs)
    return {
        "grid_shape": f"{steps}x{rows}x{cols}",
        "random_split_test_points": len(leak_errs),
        "random_split_leak_rmse": round(leak_rmse, 6),
        "blocked_holdout_test_points": len(blocked_errs),
        "blocked_holdout_rmse": round(blocked_rmse, 6),
        "error_inflation_ratio": round(blocked_rmse / leak_rmse, 6),
    }


def pearson_r(xs: list[float], ys: list[float]) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den_x = math.sqrt(sum((x - mx) ** 2 for x in xs))
    den_y = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (den_x * den_y)


def simulate_maup_discretization() -> dict:
    """Modifiable Areal Unit Problem (Hamdi et al. Sec 3.3): aggregation reverses correlation sign."""
    size = 8
    x_grid = [[0.0] * size for _ in range(size)]
    y_grid = [[0.0] * size for _ in range(size)]
    for r in range(size):
        for c in range(size):
            # Macro trend across 2x2 quadrants pushes X up and Y down,
            # while within every 2x2 block X and Y co-vary positively.
            block_r, block_c = r // 2, c // 2
            local_offset = ((r % 2) * 2 + (c % 2)) - 1.5
            macro_idx = block_r * 4 + block_c
            x_grid[r][c] = 10.0 + 0.15 * macro_idx + 2.5 * local_offset
            y_grid[r][c] = 20.0 - 0.15 * macro_idx + 2.5 * local_offset

    def aggregate(block: int) -> tuple[list[float], list[float]]:
        xs, ys = [], []
        for br in range(0, size, block):
            for bc in range(0, size, block):
                cells_x = [
                    x_grid[r][c] for r in range(br, br + block) for c in range(bc, bc + block)
                ]
                cells_y = [
                    y_grid[r][c] for r in range(br, br + block) for c in range(bc, bc + block)
                ]
                xs.append(sum(cells_x) / len(cells_x))
                ys.append(sum(cells_y) / len(cells_y))
        return xs, ys

    r_8x8 = pearson_r(*aggregate(1))
    r_4x4 = pearson_r(*aggregate(2))
    r_2x2 = pearson_r(*aggregate(4))
    return {
        "pearson_r_8x8_fine": round(r_8x8, 6),
        "pearson_r_4x4_medium": round(r_4x4, 6),
        "pearson_r_2x2_coarse": round(r_2x2, 6),
        "sign_reversal_spread": round(r_8x8 - r_2x2, 6),
    }


def main() -> None:
    repo_root = Path(__file__).resolve().parents[4]
    report = {
        "catalog_audit": inspect_catalog(repo_root),
        "arxiv_live_audit": parse_arxiv_metadata(),
        "loophole_non_iid_leakage": simulate_non_iid_split_leakage(),
        "loophole_maup_discretization": simulate_maup_discretization(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
