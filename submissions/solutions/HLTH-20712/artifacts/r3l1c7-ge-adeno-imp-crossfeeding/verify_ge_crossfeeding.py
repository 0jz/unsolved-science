#!/usr/bin/env python3
"""Verify CPTAC-GC distributed HAL x UrdA -> ImP cross-feeding, guild nulls, and PDC000621 isomer cases."""
import json
import pandas as pd
from Bio import SeqIO
from rdkit import Chem

cf = pd.read_csv("crossfeeding_cptac_gc_summary.tsv", sep="\t")
dec = pd.read_csv("strike18a_five_outcome_decomposition.tsv", sep="\t")
nulls = pd.read_csv("strike18a_guild_nulls_B1000.tsv", sep="\t")
pdc = pd.read_csv("pdc000621_n13_imp_crossfeeding_cases.tsv", sep="\t")

b3 = cf[(cf["endpoint"] == "ImP_over_His") & (cf["interaction_pair"] == "HAL_all_x_UrdA_YM_all") & (cf["baseline"] == "B3")].iloc[0]
b3_h12 = cf[(cf["endpoint"] == "ImP_over_His") & (cf["interaction_pair"] == "HAL_all_x_UrdA_YM_all") & (cf["baseline"] == "B3_Host12")].iloc[0]
null_rank = nulls[(nulls["test_family"] == "Null3b_Rand47_x_Rand21_joint_cobloom") & (nulls["outcome"] == "ImP_over_His") & (nulls["metric"] == "beta_rank")].iloc[0]
null_param = nulls[(nulls["test_family"] == "Null2b_HAL_all_x_Rand21_vs_UrdA_all") & (nulls["outcome"] == "ImP_over_His") & (nulls["metric"] == "beta_std")].iloc[0]

n_fasta = len(list(SeqIO.parse("urda_hal_verified_panel.fasta", "fasta")))
n_mols = sum(1 for l in open("clinical_metabolite_isomer_panel.smi", encoding="utf-8") if l.strip() and not l.startswith("#"))

out = {
    "cptac_gc_n": int(b3["n"]),
    "B3_HAL_x_UrdA_beta_std": float(b3["beta_int"]),
    "B3_HAL_x_UrdA_p_hc3": float(b3["p_hc3"]),
    "B3_HAL_x_UrdA_p_rank_hc3": float(b3["p_rank_hc3"]),
    "B3_Host12_beta_std": float(b3_h12["beta_int"]),
    "B3_Host12_p_hc3": float(b3_h12["p_hc3"]),
    "guild_null_param_p_emp": float(null_param["p_emp_greater"]),
    "guild_null_joint_rank_p_emp": float(null_rank["p_emp_greater"]),
    "pdc000621_rt_resolved_cases": int(len(pdc)),
    "verified_fasta_records": int(n_fasta),
    "verified_smi_molecules": int(n_mols),
}
with open("results.json", "w", encoding="utf-8", newline="\n") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=2))
