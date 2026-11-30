"""Certify every piece of the square slicing in chain3.json and sum the certified upper bounds.

Needs python-flint (pip install python-flint==0.6.0). Run: python3 -I -B run_all.py chain3.json
Per-piece tolerance and depth are the ones used for the published total (piece 6 coarse, the rest tight).
The certified total must be below V(D) = (2/(3 sqrt(pi)))(1 + ln 4) = 0.8975482812...
"""
import contextlib
import io
import json
import os
import re
import sys
from decimal import Decimal
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cert import certify

PARAMS = {0: (300, 34), 1: (300, 34), 2: (300, 34), 3: (300, 34), 4: (300, 34), 5: (300, 34),
          6: (4, 20), 7: (300, 34), 8: (300, 34), 9: (30, 26), 10: (30, 26)}
V_DISC = Decimal("0.8975482812150603")

with open(sys.argv[1], encoding="utf-8") as fh:
    g = [tuple(Fraction(v) for v in k) for k in json.load(fh)]
total = Decimal(0)
for k, (tol, depth) in PARAMS.items():
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        certify(g, tol=Fraction(1, tol), dmax=depth, only=k)
    line = next(x for x in buf.getvalue().splitlines() if x.startswith("PIECE"))
    m = re.search(r"Jup \[?([0-9.e+-]+)(?: \+/- ([0-9.e+-]+)\])?", line)
    up = Decimal(m.group(1)) + (Decimal(m.group(2)) if m.group(2) else 0)
    total += up
    print(line)
print("CERTIFIED TOTAL (upper bound on J):", total)
print("V(D) for the unit-area disc:        ", V_DISC)
print("J < V(D):", total < V_DISC)
