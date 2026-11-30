#!/usr/bin/env python3
"""CS-10038 errata artifact: the parameter-pair count."""
print("valid base b >= 2, and 1 <= k <= b:")
print("  sum_{b=2}^{16} b =", sum(range(2, 17)))
print("the figure 136 in the original audit is sum_{b=1}^{16} b =", sum(range(1, 17)),
      "which includes the invalid base b = 1")
