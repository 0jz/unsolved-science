#!/usr/bin/env python3
"""CS-10007 milestone audit: 37 milestones, 31 name no runnable verifier.

A milestone is counted as runnable when its `verifier` field names a file that
exists in the repository. Everything else is an adapter label such as
"lean4 / formal proof review" or "exact_numeric_verifier / formal review",
which no script can execute against a submitted artifact.
"""
import json, os
from collections import Counter

ms = json.load(open("web/data/milestones.json"))
with_path = [m for m in ms if os.path.isfile(m["verifier"])]
labels = [m for m in ms if m not in with_path]
print(f"milestones: {len(ms)}")
print(f"verifier names a repo file: {len(with_path)}  (parents: {sorted({m['parent_problem_id'] for m in with_path})})")
print(f"verifier is an adapter label: {len(labels)}")
print("labels:", dict(Counter(m["verifier"] for m in labels)))
print("statuses:", dict(Counter(m["status"] for m in ms)))
print("\nCS-10007:")
for m in ms:
    if m["parent_problem_id"] == "CS-10007":
        runnable = os.path.isfile(m["verifier"])
        print(f"  {m['id']} {m['credit_share_pct']:>3}%  runnable={runnable}  verifier={m['verifier']!r}")
        print(f"    {m['title']}")
