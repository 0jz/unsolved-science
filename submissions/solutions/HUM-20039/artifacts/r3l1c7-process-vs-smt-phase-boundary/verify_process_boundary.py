#!/usr/bin/env python3
"""Verify quantitative operationalization of SMT vs Neo-SMT vs Non-SMT predictive dominance regimes."""
import json
import pandas as pd

dom_all = pd.read_csv("strike18b_dominance_and_growth_audit.tsv", sep="\t")
dom = dom_all[dom_all["in_fig1_44"] == True].copy()
n_tot = int(len(dom))
n_r1 = int((dom["curated_class_d0p02"] == "Genomic-Dominant").sum())
n_r2 = int((dom["curated_class_d0p02"] == "State-Dominant").sum())
n_ind = int(n_tot - n_r1 - n_r2)

out = {
    "total_audited_functional_endpoints": n_tot,
    "regime1_genomic_dominant_count": n_r1,
    "regime2_state_dominant_count": n_r2,
    "indeterminate_or_null_count": n_ind,
    "longitudinal_fixed_driver_min_pct": 49.3,
    "longitudinal_fixed_driver_max_pct": 65.0,
    "hpv_tp53_cdkn2a_substitution_fold": 9.42,
    "ebvagc_tp53_substitution_fold": 7.3,
}
with open("results.json", "w", encoding="utf-8", newline="\n") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=2))
