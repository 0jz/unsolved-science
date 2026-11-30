#!/usr/bin/env python3
"""Verify DepMap 24Q4 Two-Regime Predictive-Dominance Boundary and 285-pair Collateral-Sensitivity Audit."""
import json
import pandas as pd

dom_all = pd.read_csv("strike18b_dominance_and_growth_audit.tsv", sep="\t")
dom = dom_all[dom_all["in_fig1_44"] == True].copy()
col_all = pd.read_csv("strike18b_collateral_285_growth_media_audit.tsv", sep="\t")
col = col_all[col_all["in_285_panel"] == True].copy()

n_endpoints = int(len(dom))
n_state_dom = int((dom["curated_class_d0p02"] == "State-Dominant").sum())
n_genomic_dom = int((dom["curated_class_d0p02"] == "Genomic-Dominant").sum())
n_gexp500_state = int((dom["S_vs_Gexp500_class"] == "State-Dominant").sum())
n_ferro_state = int(((dom["category"] == "Ferroptosis_Redox_Axis") & (dom["curated_class_d0p02"] == "State-Dominant")).sum())

kras_d = float(dom.loc[dom["endpoint_id"] == "CRISPR_KRAS", "OOF_D_index"].iloc[0])
ml210_d = float(dom.loc[dom["endpoint_id"] == "CTRPv2_ML210_AUC", "OOF_D_index"].iloc[0])
rsl3_d = float(dom.loc[dom["endpoint_id"] == "CTRPv2_RSL3_AUC", "OOF_D_index"].iloc[0])

n_pairs = int(len(col))
n_base_sig = int((col["tier0_GL_fdr285"] < 0.05).sum())
n_t1_sig = int(((col["tier0_GL_fdr285"] < 0.05) & (col["tier1_GrowthMediaCE_fdr285"] < 0.05)).sum())
n_t12_sig = int(((col["tier0_GL_fdr285"] < 0.05) & (col["tier1_GrowthMediaCE_fdr285"] < 0.05) & (col["tier2_plus_ExpDT_p"] < 0.05)).sum())

out = {
    "n_dominance_endpoints": n_endpoints,
    "n_curated_state_dominant": n_state_dom,
    "n_curated_genomic_dominant": n_genomic_dom,
    "n_gexp500_state_dominant": n_gexp500_state,
    "n_ferroptosis_state_dominant": n_ferro_state,
    "D_curated_CRISPR_KRAS": round(kras_d, 4),
    "D_curated_CTRPv2_ML210": round(ml210_d, 4),
    "D_curated_CTRPv2_RSL3": round(rsl3_d, 4),
    "n_collateral_drug_node_pairs": n_pairs,
    "n_baseline_fdr05_pairs": n_base_sig,
    "n_tier1_growth_media_fdr05_pairs": n_t1_sig,
    "n_tier12_invariant_pairs": n_t12_sig,
}
with open("results.json", "w", encoding="utf-8", newline="\n") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=2))
