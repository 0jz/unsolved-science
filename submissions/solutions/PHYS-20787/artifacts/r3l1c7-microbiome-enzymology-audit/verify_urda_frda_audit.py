#!/usr/bin/env python3
"""Verify Fusobacterium genus UrdA vs His373 FrdA catalytic-motif misannotation audit."""
import json
import pandas as pd
from Bio import SeqIO

genus = pd.read_csv("fusobacterium_genus_urda_scan.tsv", sep="\t")
totals = genus[genus["category"] == "GENUS_CLASS_TOTAL"].set_index("species_or_class")["count"].to_dict()
total_entries = int(sum(totals.values()))
frda_like = int(totals.get("FUMARATE_REDUCTASE_His373", 0) + totals.get("His373_PARTIAL_CAT", 0))
authentic_y373 = int(totals.get("AUTHENTIC_UrdA_Tyr373", 0))

cat = pd.read_csv("urda_tyr373_hal_alignment_catalog.tsv", sep="\t")
cptac = cat[cat["scope"] == "CPTAC_GC"]
n_cptac_species = int(len(cptac))
n_tyr_met_urda = int(((cptac["has_Tyr373_UrdA"] == True) | (cptac["has_Met373_UrdA"] == True)).sum())

recs = list(SeqIO.parse("urda_hal_verified_panel.fasta", "fasta"))
his352_verified = 0
tyr373_verified = 0
for r in recs:
    s = str(r.seq)
    if "Q8RH60" in r.id or "F7L3F6" in r.id:
        if "EIQTHP" in s:
            his352_verified += 1
    if any(acc in r.id for acc in ("Q8CVD0", "C8WLE3", "A0A0B4S278", "A0ABN5JJN8", "H1PQY0", "A0A7G9GZ36", "A0ABN5JAE4")):
        if any(m in s for m in ("YPI", "YPT", "YPV")):
            tyr373_verified += 1

out = {
    "fusobacterium_total_audited_entries": total_entries,
    "fusobacterium_frda_like_misannotated_count": frda_like,
    "fusobacterium_frda_like_pct": round(100.0 * frda_like / total_entries, 2),
    "fusobacterium_authentic_tyr373_count": authentic_y373,
    "cptac_gc_species_audited": n_cptac_species,
    "cptac_gc_authentic_urda_species": n_tyr_met_urda,
    "fasta_records_verified": int(len(recs)),
    "fasta_fuso_his352_frda_confirmed": int(his352_verified),
    "fasta_authentic_tyr373_motif_confirmed": int(tyr373_verified),
}
with open("results.json", "w", encoding="utf-8", newline="\n") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=2))
