#!/usr/bin/env python3
"""HLTH-0001: demonstrate the reward-hack loophole in the public verifier.

The verifier ships GROUND_TRUTH in the source file and accepts a payload of
quantiles only - there is no observed-with-delay input signal anywhere in the
interface. So:
  (a) there is no causal nowcast being tested, and
  (b) the published truth can be read straight out of the verifier and
      perturbed by a constant, which defeats the anti-overfit guards
      (exact medians 0 <= 3, mean WIS >= 1.0) while passing every other check.

This script builds such a payload from the public truth, runs the real
verifier on it, and prints its verdict. It is evidence for a spec audit, not
a solution claim.
"""
import importlib.util
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path("/Users/djh/Desktop/home/physics/unsolved-science")
VERIFIER = ROOT / "verifiers" / "hlth-0001-nowcasting" / "verify.py"

spec = importlib.util.spec_from_file_location("hlth", VERIFIER)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

truth = mod.GROUND_TRUTH
print("public ground truth (read from verifier source):")
for gt in truth:
    print(f"  {gt['week']}: {gt['cases']}")

# A 'model' that has never seen a case report: truth + a constant offset,
# with intervals wide enough to cover. No delay triangle, no input data.
payload = {"model_name": "audit-demo-constant-offset-from-public-truth", "predictions": []}
for gt in truth:
    y = gt["cases"]
    payload["predictions"].append({
        "week": gt["week"],
        "q05": y - 18, "q25": y - 8, "median": y + 3, "q75": y + 9, "q95": y + 21,
    })

out = pathlib.Path("/tmp/hlth0001_loophole_payload.json")
out.write_text(json.dumps(payload, indent=2), encoding="utf-8")
r = subprocess.run([sys.executable, str(VERIFIER), str(out)], capture_output=True, text=True)
report = json.loads(r.stdout)
print()
print("verifier verdict on the constant-offset payload:")
for k in ("mean_wis", "coverage_90pct", "split_wis", "split_ratio",
          "exact_median_weeks", "suspected_overfit", "verified"):
    print(f"  {k}: {report[k]}")
print()
print(f"return code: {r.returncode}  (0 = accepted)")
print()
print("A submission with no input data, no delay model and no causality passes")
print("every guard: WIS well under 25, coverage 6/6, split ratio ~1, no exact")
print("medians, WIS above the 1.0 overfit floor.")
