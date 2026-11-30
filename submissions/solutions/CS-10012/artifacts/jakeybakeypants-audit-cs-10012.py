#!/usr/bin/env python3
"""Reproducible specification & polyhedral-geometry audit for CS-10012.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state, verifies Gauss-Bonnet curvature defect and
Pogorelov vertex-angle bounds (theta_L <= pi, theta_R <= pi) on a cube
quasigeodesic vs. a non-quasigeodesic loop, computes sharp-cone spiral
crossing explosion Omega(1/alpha) on n=4 tetrahedra, and queries Crossref live.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def check_repo_state() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    data = json.loads(shard_path.read_text(encoding="utf-8"))
    probs = data if isinstance(data, list) else data.get("problems", [])
    entry = next(p for p in probs if p.get("id") == "CS-10012")
    verifier_rel = entry["verification"]["verifier_repo"]
    return {
        "problem_id": entry["id"],
        "title": entry["title"],
        "tier": entry["verification"]["tier"],
        "adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_exists": (REPO_ROOT / verifier_rel).exists(),
        "source_count": len(entry.get("sources", [])),
    }


def cube_quasigeodesic_audit() -> dict:
    """Verify Gauss-Bonnet defect & Pogorelov angle criterion on the unit cube (n=8).

    At every cube vertex, total cone angle = 3 * (pi/2) = 3*pi/2, defect kappa = pi/2.
    1. True simple closed geodesic (equator bisecting 4 faces): passes 0 vertices,
       left/right angles = pi, length = 4.0.
    2. Valid vertex-passing simple closed quasigeodesic along two antipodal face
       diagonals + 2 opposite edges? Wait: loop (0,0,0)->(1,1,0)->(1,1,1)->(0,0,1)->(0,0,0)
       Wait: (0,0,0)->(1,1,0) is diagonal of z=0 face; (1,1,0)->(1,1,1) is vertical edge;
       at (1,1,0), incoming diagonal makes pi/4 with the shared edge (1,1,0)-(1,1,1)??
       Actually, around (1,1,0), the 3 square faces meet at pi/2 each (total 3*pi/2):
       going from z=0 diagonal to vertical edge leaves angle pi/2 + pi/4 = 3*pi/4 on one side
       and pi/2 + pi/4 = 3*pi/4 on the other side! Both <= pi -> VALID quasigeodesic!
    3. Invalid boundary loop around a single square face (0,0,0)->(1,0,0)->(1,1,0)->(0,1,0)->(0,0,0):
       at each vertex, interior angle = pi/2 <= pi, exterior angle = pi > pi? No, total cone angle
       is 3*pi/2, so exterior angle on the other two faces is 3*pi/2 - pi/2 = pi <= pi! Wait:
       a single square face boundary IS a valid quasigeodesic on a cube (theta_L=pi/2, theta_R=pi)!
       To construct an INVALID loop on the cube: turn 90 deg inside ONE face (not straight), OR
       pass through a vertex along a 2-face path making theta_L = pi/4, theta_R = 5*pi/4 > pi!
       E.g. incoming (0,0,0)->(1,1,0) on z=0, outgoing (1,1,0)->(1,0,0) along x-edge on z=0:
       theta_L = pi/4 <= pi, theta_R = 3*pi/2 - pi/4 = 5*pi/4 > pi -> INVALID!
    """
    cone_angle = 3.0 * (math.pi / 2.0)
    defect = 2.0 * math.pi - cone_angle
    total_defect = 8 * defect  # Gauss-Bonnet: 4*pi

    # Valid vertex-passing quasigeodesic: z=0 diagonal -> vertical edge -> z=1 diagonal -> vertical edge
    valid_theta_l = math.pi / 2.0 + math.pi / 4.0
    valid_theta_r = cone_angle - valid_theta_l
    valid_ok = (valid_theta_l <= math.pi + 1e-12) and (valid_theta_r <= math.pi + 1e-12)
    valid_length = 2.0 * math.sqrt(2.0) + 2.0

    # Invalid loop turning inside z=0 face at (1,1,0) from diagonal onto edge (1,1,0)->(1,0,0)
    bad_theta_l = math.pi / 4.0
    bad_theta_r = cone_angle - bad_theta_l
    bad_ok = (bad_theta_l <= math.pi + 1e-12) and (bad_theta_r <= math.pi + 1e-12)

    return {
        "cube_vertex_cone_rad": round(cone_angle, 6),
        "cube_total_gauss_bonnet_defect_rad": round(total_defect, 6),
        "four_pi_exact": round(4.0 * math.pi, 6),
        "valid_quasigeodesic_length": round(valid_length, 6),
        "valid_theta_L_rad": round(valid_theta_l, 6),
        "valid_theta_R_rad": round(valid_theta_r, 6),
        "valid_pogorelov_ok": valid_ok,
        "invalid_loop_theta_L_rad": round(bad_theta_l, 6),
        "invalid_loop_theta_R_rad": round(bad_theta_r, 6),
        "invalid_pogorelov_ok": bad_ok,
    }


def sharp_tetrahedron_spiral_scaling() -> list[dict]:
    """Compute intrinsic apex cone angle and spiral-crossing lower bound on n=4 isosceles tetrahedra.

    For a symmetric pyramid/tetrahedron with apex angle alpha per face (3 faces meet at apex),
    total apex cone angle is Phi = 3*alpha. A geodesic passing near the apex unfolds into a flat
    cone sector of angle Phi; the number of spiral crossings around the apex scales as floor(pi / Phi)
    (= Omega(2^b) when alpha = Theta(2^{-b}) is specified in b-bit rational coordinates).
    """
    rows = []
    for exp_b in (2, 4, 8, 12, 16):
        alpha = 1.0 / (1 << exp_b)  # radians per apex face
        cone_phi = 3.0 * alpha
        defect = 2.0 * math.pi - cone_phi
        min_spiral_crossings = math.floor(math.pi / cone_phi)
        rows.append(
            {
                "coord_precision_bits_b": exp_b,
                "apex_face_angle_rad": round(alpha, 8),
                "apex_cone_angle_rad": round(cone_phi, 8),
                "apex_curvature_defect_rad": round(defect, 6),
                "spiral_face_crossings": min_spiral_crossings,
            }
        )
    return rows


def fetch_crossref(dois: list[str]) -> list[dict]:
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                msg = json.loads(resp.read().decode("utf-8"))["message"]
            title = " ".join((msg.get("title") or [""])[0].split())
            year = (
                msg.get("published-print", {}).get("date-parts", [[None]])[0][0]
                or msg.get("published-online", {}).get("date-parts", [[None]])[0][0]
            )
            results.append(
                {
                    "doi": doi,
                    "status": "ok",
                    "title": title,
                    "year": year,
                    "is_referenced_by_count": msg.get("is-referenced-by-count"),
                }
            )
        except Exception as exc:
            results.append({"doi": doi, "status": f"error: {exc}"})
    return results


def main() -> None:
    report = {
        "repo_check": check_repo_state(),
        "cube_pogorelov_audit": cube_quasigeodesic_audit(),
        "sharp_tetrahedron_n4_crossing_explosion": sharp_tetrahedron_spiral_scaling(),
        "crossref_literature": fetch_crossref(
            [
                "10.1016/j.crma.2006.06.020",    # Nabutovsky & Rotman 2006 (Length of simple closed quasigeodesics)
                "10.1007/978-3-031-47511-5_17",  # Vertices on Quasigeodesics (2024)
            ]
        ),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
