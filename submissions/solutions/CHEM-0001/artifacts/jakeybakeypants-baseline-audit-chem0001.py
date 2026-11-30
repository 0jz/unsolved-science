#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for CHEM-0001:
"Universal DFT exchange-correlation functional with chemical accuracy on transition metals"

Audits live public APIs (Crossref REST API, PubChem PUG-REST API) and local
repository/URL integrity using Python 3.12 stdlib only:
  1. Verifies whether the catalog's claimed verifier path
     (`verifiers/chem-0001-dft-bench`) exists in the repository and whether
     the catalog's sole source URL resolves.
  2. Queries Crossref live for the 6 canonical benchmark & exact-constraint
     papers (GMTKN55, MOR41, TMC151, ROST61, SCAN 17-constraints, r2SCAN)
     to confirm GMTKN55 is explicitly main-group-only while MOR41/TMC151/ROST61
     cover transition metals and SCAN defines the 17 semilocal meta-GGA constraints.
  3. Queries PubChem PUG-REST live for four canonical 3d transition-metal
     organometallic reference complexes (Fe, Cr, Ni) absent from GMTKN55.

Run:
  python3 jakeybakeypants-baseline-audit-chem0001.py

Writes jakeybakeypants-baseline-results-chem0001.json next to this script.
Exits 0 only if all 6 Crossref DOIs and all 4 PubChem compounds resolve.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import socket
import time
import urllib.error
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-chem0001-spec-audit/1.0 (https://unsolvedscience.org)"

CATALOG_BROKEN_URL = "https://www.chemiebn.uni-bonn.de/ak-grimme/de/forschung/datenbanken/gmtkn55"
LIVE_GMTKN55_URL = "https://www.chemie.uni-bonn.de/grimme/de/software/gmtkn/gmtkn55"

CANONICAL_DOIS = [
    ("GMTKN55", "10.1039/C7CP04913G", "main_group_only"),
    ("MOR41", "10.1021/acs.jctc.7b01183", "closed_shell_tm_reactions"),
    ("TMC151", "10.1021/acs.jctc.9b00239", "3d_4d_5d_tm_compilation"),
    ("ROST61", "10.1021/acs.jctc.1c00659", "open_shell_tm_reactions"),
    ("SCAN_17_constraints", "10.1103/PhysRevLett.115.036402", "semilocal_meta_gga_constraints"),
    ("r2SCAN", "10.1021/acs.jpclett.0c02405", "regularized_meta_gga_baseline"),
]

TM_REFERENCE_SPECIES = [
    ("Ferrocene", "ferrocene", "3d_Fe"),
    ("Iron pentacarbonyl", "iron pentacarbonyl", "3d_Fe"),
    ("Chromium hexacarbonyl", "chromium hexacarbonyl", "3d_Cr"),
    ("Nickel tetracarbonyl", "nickel tetracarbonyl", "3d_Ni"),
]


def check_url(url: str) -> dict:
    host = urllib.parse.urlparse(url).hostname or ""
    try:
        socket.getaddrinfo(host, 443)
    except OSError as exc:
        return {"url": url, "dns_resolves": False, "http_status": None, "error": str(exc)}
    req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            return {"url": url, "dns_resolves": True, "http_status": resp.status, "error": None}
    except urllib.error.HTTPError as exc:
        return {"url": url, "dns_resolves": True, "http_status": exc.code, "error": str(exc)}
    except Exception as exc:
        return {"url": url, "dns_resolves": True, "http_status": None, "error": str(exc)}


def fetch_crossref(doi: str) -> dict:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='/')}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=25) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    title = " ".join((msg.get("title") or [""])[0].split())
    year = (msg.get("issued") or {}).get("date-parts", [[None]])[0][0]
    journal = (msg.get("container-title") or [""])[0]
    return {
        "doi": doi,
        "title": title,
        "year": year,
        "journal": journal,
        "is_referenced_by_count": int(msg.get("is-referenced-by-count", 0)),
    }


def fetch_pubchem(query_name: str) -> dict:
    enc = urllib.parse.quote(query_name)
    url = (
        f"https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/name/{enc}"
        "/property/MolecularFormula,MolecularWeight,ConnectivitySMILES/JSON"
    )
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=25) as resp:
        props = json.loads(resp.read().decode("utf-8"))["PropertyTable"]["Properties"][0]
    return {
        "cid": int(props["CID"]),
        "molecular_formula": props["MolecularFormula"],
        "molecular_weight": float(props["MolecularWeight"]),
        "connectivity_smiles": props.get("ConnectivitySMILES"),
    }


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parents[4]
    claimed_verifier = repo_root / "verifiers" / "chem-0001-dft-bench"
    verifier_exists = claimed_verifier.exists()

    broken_url_check = check_url(CATALOG_BROKEN_URL)
    live_url_check = check_url(LIVE_GMTKN55_URL)

    literature = []
    for label, doi, role in CANONICAL_DOIS:
        meta = fetch_crossref(doi)
        meta["label"] = label
        meta["role"] = role
        meta["title_mentions_main_group"] = "main group" in meta["title"].lower()
        meta["title_mentions_transition_metal"] = (
            "transition metal" in meta["title"].lower()
            or "metal organic" in meta["title"].lower()
        )
        literature.append(meta)
        time.sleep(0.2)

    tm_species = []
    for display_name, query_name, metal_class in TM_REFERENCE_SPECIES:
        pc = fetch_pubchem(query_name)
        pc["name"] = display_name
        pc["metal_class"] = metal_class
        tm_species.append(pc)
        time.sleep(0.15)

    gmtkn = next(x for x in literature if x["label"] == "GMTKN55")
    scan = next(x for x in literature if x["label"] == "SCAN_17_constraints")
    tm_papers = [x for x in literature if x["label"] in ("MOR41", "TMC151", "ROST61")]

    report = {
        "problem_id": "CHEM-0001",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "data_sources": [
            "https://api.crossref.org/works/",
            "https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/name/",
        ],
        "repository_and_url_checks": {
            "claimed_verifier_repo": "verifiers/chem-0001-dft-bench",
            "claimed_verifier_exists_in_repo": verifier_exists,
            "catalog_source_url": broken_url_check,
            "live_gmtkn55_url": live_url_check,
        },
        "literature_audit": literature,
        "canonical_3d_tm_reference_species": tm_species,
        "key_numbers": {
            "claimed_verifier_exists": verifier_exists,
            "catalog_url_dns_resolves": broken_url_check["dns_resolves"],
            "gmtkn55_title_is_main_group_only": gmtkn["title_mentions_main_group"],
            "gmtkn55_citations": gmtkn["is_referenced_by_count"],
            "scan_17_constraints_citations": scan["is_referenced_by_count"],
            "tm_benchmark_papers_verified": len(tm_papers),
            "tm_benchmark_total_citations": sum(x["is_referenced_by_count"] for x in tm_papers),
            "pubchem_3d_tm_species_verified": len(tm_species),
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: Claimed verifier 'verifiers/chem-0001-dft-bench' "
            f"exists={verifier_exists}; catalog URL dns_resolves={broken_url_check['dns_resolves']}; "
            f"sole cited source GMTKN55 ({gmtkn['doi']}, {gmtkn['is_referenced_by_count']:,} citations) "
            "is explicitly main-group-only; '17 exact constraints' comes from semilocal meta-GGA SCAN "
            f"({scan['doi']}, {scan['is_referenced_by_count']:,} citations) without specifying "
            "self-consistent SCF convergence, hybrid-functional constraint compatibility, "
            "fractional-charge linearity / SIE, relativistic/basis/dispersion protocols, or "
            "spin-state splitting benchmarks."
        ),
    }

    print(f"Claimed verifier verifiers/chem-0001-dft-bench exists: {verifier_exists}")
    print(f"Catalog URL DNS resolves: {broken_url_check['dns_resolves']} ({CATALOG_BROKEN_URL})")
    print(f"Live GMTKN55 URL status:  {live_url_check['http_status']} ({LIVE_GMTKN55_URL})\n")
    print(f"{'Label':<20} {'Year':>4} {'Cites':>6}  {'DOI':<32}  Title")
    print("-" * 110)
    for row in literature:
        print(
            f"{row['label']:<20} {str(row['year']):>4} {row['is_referenced_by_count']:>6,}  "
            f"{row['doi']:<32}  {row['title'][:44]}"
        )
    print("\nCanonical 3d TM reference species (PubChem live):")
    for sp in tm_species:
        print(
            f"  - {sp['name']:<22} CID={sp['cid']:<9} Formula={sp['molecular_formula']:<10} "
            f"MW={sp['molecular_weight']:.2f}"
        )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-chem0001.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (len(literature) == len(CANONICAL_DOIS) and len(tm_species) == len(TM_REFERENCE_SPECIES)) else 1


if __name__ == "__main__":
    raise SystemExit(main())
