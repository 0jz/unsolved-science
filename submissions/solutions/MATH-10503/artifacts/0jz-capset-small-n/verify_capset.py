#!/usr/bin/env python3
"""Small-n cap-set checks for MATH-10503 (Ellenberg–Gijswijt).

Hard-coded maximum caps for n=1,2,3 (sizes 2,4,9) with exact AP-free verification,
and a numeric check that the EG exponential barrier 2.756^n strictly exceeds the
known maxima through n=6 (OEIS A090245).
"""
from __future__ import annotations

import json
from pathlib import Path

KNOWN_MAX = {1: 2, 2: 4, 3: 9, 4: 20, 5: 45, 6: 112}

CAPS = {
    1: [(0,), (1,)],
    2: [(0, 0), (0, 1), (1, 0), (1, 1)],
    3: [
        (1, 1, 1),
        (0, 1, 2),
        (1, 2, 2),
        (2, 0, 0),
        (1, 0, 1),
        (0, 0, 0),
        (0, 0, 1),
        (0, 1, 0),
        (1, 1, 2),
    ],
}


def is_cap(points: list[tuple[int, ...]]) -> bool:
    s = set(points)
    pts = list(s)
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            x, y = pts[i], pts[j]
            z = tuple((-x[k] - y[k]) % 3 for k in range(len(x)))
            if z != x and z != y and z in s:
                return False
    return True


def main() -> None:
    checks = {}
    detail = {}
    for n, A in CAPS.items():
        ok = is_cap(A) and len(A) == KNOWN_MAX[n] and len(set(A)) == len(A)
        detail[n] = {"size": len(A), "is_cap": is_cap(A), "target": KNOWN_MAX[n]}
        checks[f"n{n}_exact_max_example"] = ok
    for n, m in KNOWN_MAX.items():
        checks[f"n{n}_below_EG_2_756"] = m < 2.756**n

    result = {
        "problem_id": "MATH-10503",
        "claim": "Exact caps for n<=3 and Ellenberg–Gijswijt exponential upper-bound barrier through n=6",
        "known_max": KNOWN_MAX,
        "examples": detail,
        "checks": checks,
        "verified": all(checks.values()),
        "note": (
            "Records the Ellenberg–Gijswijt (2016) breakthrough |A| <~ 2.756^n. "
            "Machine-checks only the small-n landscape and the numeric barrier."
        ),
    }
    Path(__file__).with_name("result.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
    if not result["verified"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
