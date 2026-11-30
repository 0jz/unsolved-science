"""Audit of the ISMRM 2015 Tractography Challenge baseline (Tractometer 2023 rescoring, 96 submissions).

Standard library only. Downloads the published workbook, checks its SHA-256, and recomputes the statistics that
show why "beat the public baseline" is ambiguous on this benchmark.
  python3 -I chaloupemusic-tractometer-baseline-audit.py            # fetch the pinned workbook
  python3 -I chaloupemusic-tractometer-baseline-audit.py file.xlsx  # or read a saved copy
"""
import hashlib
import json
import re
import sys
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from io import BytesIO

URL = ("https://tractometer.org/results_ismrm/submissions_scoring/2022_version/"
       "version2022_LATEST_03_2023_WEB.xlsx")
SHA256 = "689184e1931b7114fcf613220d61e547f51df72666e816b36f5d343b05ead997"
NS = {"m": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}


def load():
    if len(sys.argv) > 1:
        with open(sys.argv[1], "rb") as fh:
            data = fh.read()
    else:
        req = urllib.request.Request(URL, headers={"User-Agent": "baseline-audit/1.0"})
        with urllib.request.urlopen(req, timeout=60) as r:
            data = r.read()
    digest = hashlib.sha256(data).hexdigest()
    assert digest == SHA256, f"workbook changed: sha256 {digest}"
    return zipfile.ZipFile(BytesIO(data))


def summary_rows(z):
    shared = [("".join(t.text or "" for t in si.iter(f"{{{NS['m']}}}t")))
              for si in ET.fromstring(z.read("xl/sharedStrings.xml")).findall("m:si", NS)]
    out = []
    for r in ET.fromstring(z.read("xl/worksheets/sheet1.xml")).iter(f"{{{NS['m']}}}row"):
        vals = {}
        for c in r.findall("m:c", NS):
            v = c.find("m:v", NS)
            if v is not None:
                vals[re.match(r"[A-Z]+", c.get("r")).group(0)] = shared[int(v.text)] if c.get("t") == "s" else v.text
        try:
            out.append({k: float(vals[c]) for k, c in (("order", "B"), ("team", "C"), ("sub", "D"), ("VB", "E"),
                                                        ("VS", "F"), ("n", "H"), ("OL", "I"), ("OR", "J"), ("F1", "K"))})
        except (KeyError, ValueError):
            continue
    return out


def main():
    subs = summary_rows(load())
    n = len(subs)

    def top(k):
        return [int(s["order"]) for s in sorted(subs, key=lambda s: -s[k])][:5]

    best_vs = max(subs, key=lambda s: s["VS"])
    best_f1 = max(subs, key=lambda s: s["F1"])
    res = {
        "submissions": n,
        "mean": {k: round(sum(s[k] for s in subs) / n, 4) for k in ("VB", "VS", "OL", "OR", "F1")},
        "submissions_with_all_21_bundles": sum(s["VB"] == 21 for s in subs),
        "best_VS": {k: best_vs[k] for k in ("team", "sub", "VS", "VB", "F1")},
        "best_F1": {k: best_f1[k] for k in ("team", "sub", "F1", "VS", "VB")},
        "streamline_count_range": [min(s["n"] for s in subs), max(s["n"] for s in subs)],
        "top5_order_by_VS": top("VS"), "top5_order_by_F1": top("F1"), "top5_order_by_OL": top("OL"),
        "top5_VS_and_F1_overlap": len(set(top("VS")) & set(top("F1"))),
    }
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
