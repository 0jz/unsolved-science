#!/usr/bin/env python3
"""Verify spectral USI catalog, MGF integrity, and RDKit isomer exact-mass collisions."""
import json
import pandas as pd
from rdkit import Chem
from rdkit.Chem import Descriptors, rdMolDescriptors

usi = pd.read_csv("spectral_usi_catalog.tsv", sep="\t")
with open("adjudicated_clinical_spectra.mgf", encoding="utf-8") as fh:
    mgf_text = fh.read()
n_mgf = mgf_text.count("BEGIN IONS")

mols = {}
with open("clinical_metabolite_isomer_panel.smi", encoding="utf-8") as fh:
    for line in fh:
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        smi, name = s.split(None, 1)
        m = Chem.MolFromSmiles(smi)
        mols[name] = {
            "formula": rdMolDescriptors.CalcMolFormula(m),
            "exact_mw": round(Descriptors.ExactMolWt(m), 6),
        }

imp_miaa_delta = abs(mols["Imidazole_propionate_ImP"]["exact_mw"] - mols["1-Methyl-4-imidazoleacetic_acid_1-MIAA"]["exact_mw"])
na_ina_delta = abs(mols["Nicotinic_acid_NA"]["exact_mw"] - mols["Isonicotinic_acid_INA_isomer"]["exact_mw"])
na_pa_delta = abs(mols["Nicotinic_acid_NA"]["exact_mw"] - mols["Picolinic_acid_PA_isomer"]["exact_mw"])

out = {
    "n_usi_catalog_rows": int(len(usi)),
    "n_mgf_spectra": int(n_mgf),
    "n_reference_molecules": int(len(mols)),
    "imp_vs_1miaa_exact_mass_diff_da": float(imp_miaa_delta),
    "na_vs_ina_exact_mass_diff_da": float(na_ina_delta),
    "na_vs_pa_exact_mass_diff_da": float(na_pa_delta),
    "imp_exact_mw_da": float(mols["Imidazole_propionate_ImP"]["exact_mw"]),
    "cefoxitin_exact_mw_da": float(mols["Cefoxitin_intraoperative_antibiotic"]["exact_mw"]),
}
with open("results.json", "w", encoding="utf-8", newline="\n") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=2))
