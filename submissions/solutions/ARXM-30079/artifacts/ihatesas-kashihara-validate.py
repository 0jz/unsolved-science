#!/usr/bin/env python3
"""Independent checks for the A001292 extension report.

1. regenerate the first 10000 terms and compare with the OEIS b-file,
2. self-test the perfect-power detector on known powers and non-powers,
3. re-check block m = 447 (terms a(99682)..a(100128)), the published endpoint,
4. census the mod-9 theorem: blocks m = 2,3,5,6 (mod 9) are eliminated.
"""
from __future__ import annotations

import json
import urllib.request

import extend as ex

BFILE = "https://oeis.org/A001292/b001292.txt"


def fetch_bfile(dest: str = "/tmp/b001292_validate.txt") -> str:
    req = urllib.request.Request(BFILE, headers={"User-Agent": "Mozilla/5.0 (research script)"})
    with urllib.request.urlopen(req) as resp, open(dest, "wb") as fh:
        fh.write(resp.read())
    return dest


def main() -> dict:
    try:
        path = fetch_bfile()
    except Exception as exc:  # offline runs use the cached copy
        print(f"# b-file fetch failed: {exc}; using /tmp/b001292.txt", flush=True)
        path = "/tmp/b001292.txt"
    val = ex.validate(path)

    # 2. detector self-test: build exact powers from a real term
    t = ex.block(448)[0]
    selftest = {
        "detects_square": ex.perfect_power(t * t),
        "detects_cube": ex.perfect_power(t**3),
        "detects_fifth_power": ex.perfect_power(t**5),
        "rejects_term": ex.perfect_power(t),
        "rejects_term_plus_one": ex.perfect_power(t + 1),
        "small": {"4": ex.perfect_power(4), "8": ex.perfect_power(8), "9": ex.perfect_power(9)},
    }

    # 3. published range recheck: block 445 (a(99235)..a(99681)) is inside the
    #    published bound and is not eliminated by the mod-9 theorem, so the
    #    perfect-power detector actually runs on 445 published terms.
    rep445 = ex.scan(445, 445, verbose=False)
    #    block 447 is the published endpoint a(99682)..a(100128); it is entirely
    #    eliminated by the theorem, which is worth recording rather than testing.
    rep447 = ex.scan(447, 447, verbose=False)

    # 4. mod-9 census over the published range
    census = {}
    for m in range(1, 448):
        census.setdefault(ex.mod9_class(m), []).append(m)
    eliminated = sum(len(v) for k, v in census.items() if k in (3, 6))
    total = sum(len(v) for v in census.values())
    out = {
        "bfile_match": val,
        "detector_selftest": selftest,
        "published_block_445": {k: rep445[k] for k in ("terms", "eliminated_by_mod9",
                                                      "tested", "perfect_powers", "seconds")},
        "published_endpoint_block_447": {k: rep447[k] for k in ("terms", "eliminated_by_mod9",
                                                               "tested", "perfect_powers")},
        "mod9_census_published_range": {
            "blocks": total,
            "eliminated_blocks": eliminated,
            "eliminated_fraction": round(eliminated / total, 4),
            "residue_classes_eliminated": sorted(k for k in census if k in (3, 6)),
            "note": "eliminated = digit sum divisible by 3 but not 9 (one lone factor 3)",
        },
    }
    print(json.dumps(out, indent=1))
    return out


if __name__ == "__main__":
    main()
