#!/usr/bin/env python3
"""Pass/fail in-silico checker for chemistry and biology artifacts (local use and
.github/workflows/chem-bio-verify.yml). Nothing a contributor submits is ever executed.

What it checks (Tier 1/2 computational filter, NOT a substitute for the lab):

  Chemistry (RDKit)   .smi .smiles .sdf .mol, and candidate tables .csv / .json with a SMILES column
    FAIL  unparsable SMILES / molblock, impossible valence, aromaticity or kekulization errors (RDKit sanitize)
    FAIL  empty molecule, unpaired electrons (radicals), several disconnected fragments (salts, mixtures,
          junk) unless --allow-salts (then the largest fragment is checked), more than 150 heavy atoms
          (outside small-molecule scope), PAINS pan-assay interference alert (RDKit FilterCatalog PAINS A/B/C),
          synthetic accessibility score > 8 (Ertl & Schuffenhauer SA score, 1 = easy ... 10 = very hard)
    WARN  Lipinski Rule-of-5 violations > 1, Brenk toxicophore / unwanted-group alerts, QED < 0.2,
          SA score > 6, macrocycles (ring > 12 atoms), 3/4-membered rings, net charge, duplicate structures
    REPORT MW, cLogP, HBD, HBA, TPSA, rotatable bonds, QED, SA score, Lipinski violations, InChIKey
           (use the InChIKey to look the structure up in PubChem / ChEMBL for novelty)

  Biology (BioPython)  .fasta .fa .faa .fna, and structures .pdb .ent .cif .mmcif
    FASTA FAIL  no records, text before the first '>', empty or duplicate record IDs, empty sequences,
                characters outside the IUPAC nucleotide / amino-acid alphabets (gaps '-' need --allow-gaps),
                T and U mixed in one nucleotide record, '*' (stop) anywhere but the last position
    FASTA WARN  very short sequences (< 10), > 50 % ambiguous residues (X / N)
    FASTA REPORT type, length, molecular weight, GC % (nucleotides), pI and aromaticity (proteins)
    STRUCT FAIL parse error, no model / chain / residue / atom, NaN or infinite coordinates,
                overlapping atoms (< 0.5 A), C-alpha pairs closer than 2.0 A, polymer heavy atoms of
                non-adjacent residues closer than 1.5 A (severe steric clash)
    STRUCT WARN heavy-atom contacts < 2.2 A between non-adjacent residues (except disulfide S-S),
                mean pLDDT/B-factor < 50 when the file looks like a predicted model
    STRUCT REPORT chains, residues, atoms, B-factor (or pLDDT) min / mean / max

  Reproducibility      repro.json / *.repro.json (schemas/repro-manifest.schema.json)
    FAIL  schema errors, a listed file missing / outside the manifest folder / SHA-256 mismatch,
          entrypoint script or requirements file not listed, unpinned requirements (every line must be
          `name==version`), VCS / URL / editable installs, non-https dataset URLs
    The manifest is validated statically; the script is NOT run in CI. A reviewer re-runs it in a sandbox.

Usage
  python tools/sci_check.py candidates.smi                      one or more files (type from the extension)
  python tools/sci_check.py --json design.pdb                   machine-readable report
  python tools/sci_check.py --changed origin/main               every chem/bio artifact added/changed vs a git ref
  python tools/sci_check.py --all                               every chem/bio artifact under submissions/
  python tools/sci_check.py --expect-fail verifiers/chem-bio/selftest/should_fail/*
                                                                self-test: each file MUST be rejected
Exit code 0 = every file passed (or, with --expect-fail, every file was rejected); 2 = dependencies missing.
Install: pip install -r tools/requirements-chembio.txt   (rdkit, biopython, numpy; pinned)
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import math
import os
import pathlib
import re
import subprocess
import sys
from dataclasses import asdict, dataclass, field
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCAN_ROOTS = ("submissions",)
SELFTEST_DIR = "verifiers/chem-bio/selftest"
MAX_BYTES = 5 * 1024 * 1024
MAX_RECORDS = 10_000
MAX_ATOMS = 250_000

CHEM_EXT = {".smi", ".smiles", ".sdf", ".mol"}
TABLE_EXT = {".csv", ".json"}  # chemistry only when they carry a SMILES column (see kind_of)
FASTA_EXT = {".fasta", ".fa", ".faa", ".fna"}
STRUCT_EXT = {".pdb", ".ent", ".cif", ".mmcif"}
ARTIFACT_EXT = CHEM_EXT | FASTA_EXT | STRUCT_EXT

# Thresholds (documented above; mirrored in web/data/insilico-verification.json)
MAX_HEAVY_ATOMS = 150
SA_FAIL, SA_WARN = 8.0, 6.0
QED_WARN = 0.2
OVERLAP_A, CA_CA_MIN_A, CLASH_A, CONTACT_WARN_A = 0.5, 2.0, 1.5, 2.2

NUC = set("ACGTURYSWKMBDHVN")
NUC_CORE = set("ACGTUN")
PROT = set("ACDEFGHIKLMNPQRSTVWYBXZJUO")


@dataclass
class SciResult:
    path: str
    kind: str = "unknown"
    ok: bool = True
    errors: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)
    summary: dict[str, Any] = field(default_factory=dict)
    records: list[dict[str, Any]] = field(default_factory=list)

    def fail(self, msg: str) -> None:
        self.ok = False
        self.errors.append(msg)


class MissingDependency(RuntimeError):
    pass


def rel(p: pathlib.Path) -> str:
    try:
        return p.resolve().relative_to(ROOT).as_posix()
    except ValueError:
        return str(p)


def deps_status() -> dict[str, str | None]:
    out: dict[str, str | None] = {}
    try:
        import rdkit  # noqa: F401
        out["rdkit"] = rdkit.__version__
    except ImportError:
        out["rdkit"] = None
    try:
        import Bio  # noqa: F401
        out["biopython"] = Bio.__version__
    except ImportError:
        out["biopython"] = None
    return out


def is_repro(path: pathlib.Path) -> bool:
    return path.name == "repro.json" or path.name.endswith(".repro.json")


def kind_of(path: pathlib.Path) -> str | None:
    """chem | fasta | structure | repro | None (not a chem/bio artifact)."""
    suf = path.suffix.lower()
    if is_repro(path):
        return "repro"
    if suf in CHEM_EXT:
        return "chem"
    if suf in FASTA_EXT:
        return "fasta"
    if suf in STRUCT_EXT:
        return "structure"
    if suf in TABLE_EXT and path.is_file() and path.stat().st_size <= MAX_BYTES:
        head = path.read_text(encoding="utf-8", errors="replace")[:4096].lower()
        if suf == ".csv":
            first = head.splitlines()[0] if head else ""
            if "smiles" in [c.strip().strip('"') for c in first.split(",")]:
                return "chem"
        elif re.search(r'"(smiles|canonical_smiles|candidates|molecules)"\s*:', head):
            return "chem"
    return None


# --------------------------------------------------------------------------- chemistry
_CHEM_CACHE: dict[str, Any] = {}


def _chem() -> dict[str, Any]:
    if _CHEM_CACHE:
        return _CHEM_CACHE
    import warnings as _w
    _w.filterwarnings("ignore", message=".*already registered.*", category=RuntimeWarning)
    try:
        from rdkit import Chem, RDLogger
        from rdkit.Chem import Crippen, Descriptors, Lipinski, QED, rdMolDescriptors
        from rdkit.Chem.FilterCatalog import FilterCatalog, FilterCatalogParams
        from rdkit.Contrib.SA_Score import sascorer  # shipped in the rdkit wheel
    except ImportError as exc:
        raise MissingDependency(f"RDKit is required for chemistry checks ({exc}); "
                                "pip install -r tools/requirements-chembio.txt") from exc
    from rdkit import rdBase
    RDLogger.DisableLog("rdApp.warning")
    RDLogger.DisableLog("rdApp.info")
    RDLogger.EnableLog("rdApp.error")
    rdBase.LogToPythonStderr()  # so _rdkit_error can capture the exact parse/sanitize diagnostic
    cats = {}
    for name, flag in (("PAINS", FilterCatalogParams.FilterCatalogs.PAINS), ("Brenk", FilterCatalogParams.FilterCatalogs.BRENK)):
        p = FilterCatalogParams()
        p.AddCatalog(flag)
        cats[name] = FilterCatalog(p)
    _CHEM_CACHE.update(Chem=Chem, Crippen=Crippen, Descriptors=Descriptors, Lipinski=Lipinski, QED=QED,
                       rdMD=rdMolDescriptors, sascorer=sascorer, cats=cats)
    return _CHEM_CACHE


def _rdkit_error(fn) -> tuple[Any, str]:
    """Run an RDKit parse call and capture its error log (RDKit logs instead of raising)."""
    buf = io.StringIO()
    old = sys.stderr
    sys.stderr = buf
    try:
        mol = fn()
    except Exception as exc:  # noqa: BLE001 - RDKit raises assorted C++ exceptions
        mol = None
        buf.write(str(exc))
    finally:
        sys.stderr = old
    msg = " ".join(l.split("] ", 1)[-1].strip() for l in buf.getvalue().splitlines() if l.strip())
    return mol, msg[:300]


def _read_chem_inputs(path: pathlib.Path, res: SciResult) -> list[tuple[str, str, Any, str]]:
    """Return [(name, smiles_or_label, mol_or_None, parse_error)]."""
    C = _chem()["Chem"]
    suf = path.suffix.lower()
    text = path.read_text(encoding="utf-8", errors="replace")
    items: list[tuple[str, str, Any, str]] = []
    if suf in (".smi", ".smiles"):
        for ln, line in enumerate(text.splitlines(), 1):
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split(None, 1)
            if parts[0].lower() in ("smiles", "canonical_smiles") and ln == 1:
                continue  # header line
            name = parts[1].strip() if len(parts) > 1 else f"line{ln}"
            mol, err = _rdkit_error(lambda: C.MolFromSmiles(parts[0]))
            items.append((name, parts[0], mol, err))
    elif suf in (".sdf", ".mol"):
        blocks = [text] if suf == ".mol" else [b for b in re.split(r"(?m)^\$\$\$\$[ \t]*(?:\r?\n|$)", text) if b.strip()]
        for i, block in enumerate(blocks, 1):
            mol, err = _rdkit_error(lambda: C.MolFromMolBlock(block, sanitize=True, removeHs=True))
            first = block.lstrip("\n").splitlines()[0].strip() if block.strip() else ""
            name = first or f"record{i}"
            smi = C.MolToSmiles(mol) if mol is not None else "(molblock)"
            items.append((name, smi, mol, err))
    elif suf == ".csv":
        reader = csv.DictReader(io.StringIO(text))
        cols = {c.strip().lower(): c for c in (reader.fieldnames or [])}
        col = cols.get("smiles") or cols.get("canonical_smiles")
        if not col:
            res.fail("CSV needs a 'smiles' column")
            return []
        namecol = cols.get("name") or cols.get("id")
        for i, row in enumerate(reader, 1):
            s = (row.get(col) or "").strip()
            name = (row.get(namecol) or "").strip() if namecol else ""
            mol, err = _rdkit_error(lambda: C.MolFromSmiles(s)) if s else (None, "empty SMILES cell")
            items.append((name or f"row{i}", s, mol, err))
    elif suf == ".json":
        try:
            data = json.loads(text)
        except json.JSONDecodeError as exc:
            res.fail(f"invalid JSON: {exc}")
            return []
        rows = data.get("candidates", data.get("molecules")) if isinstance(data, dict) else data
        if not isinstance(rows, list):
            res.fail("JSON candidates must be a list, or an object with a 'candidates' list")
            return []
        for i, row in enumerate(rows, 1):
            if isinstance(row, str):
                s, name = row, f"item{i}"
            elif isinstance(row, dict):
                s = str(row.get("smiles") or row.get("canonical_smiles") or "")
                name = str(row.get("name") or row.get("id") or f"item{i}")
            else:
                s, name = "", f"item{i}"
            s = s.strip()
            mol, err = _rdkit_error(lambda: C.MolFromSmiles(s)) if s else (None, "missing 'smiles'")
            items.append((name, s, mol, err))
    return items


def _ring_sizes(mol: Any) -> list[int]:
    return [len(r) for r in mol.GetRingInfo().AtomRings()]


def check_molecule(mol: Any, allow_salts: bool = False) -> tuple[list[str], list[str], dict[str, Any]]:
    """Hard errors, warnings and metrics for one sanitized RDKit molecule."""
    K = _chem()
    C, rdMD = K["Chem"], K["rdMD"]
    errors: list[str] = []
    warns: list[str] = []
    if mol.GetNumAtoms() == 0:
        return ["empty molecule (no atoms)"], warns, {}
    frags = C.GetMolFrags(mol, asMols=True)
    if len(frags) > 1:
        if not allow_salts:
            errors.append(f"{len(frags)} disconnected fragments (salt / mixture / junk); submit the parent "
                          "compound or pass --allow-salts to check the largest fragment")
        else:
            warns.append(f"{len(frags)} fragments: checked the largest one only")
        mol = max(frags, key=lambda m: m.GetNumHeavyAtoms())
    rad = sum(a.GetNumRadicalElectrons() for a in mol.GetAtoms())
    if rad:
        errors.append(f"{rad} unpaired electron(s) (radical): not a stable closed-shell compound")
    heavy = mol.GetNumHeavyAtoms()
    if heavy > MAX_HEAVY_ATOMS:
        errors.append(f"{heavy} heavy atoms > {MAX_HEAVY_ATOMS}: outside small-molecule scope (use a biologics/sequence format)")
    m: dict[str, Any] = {
        "canonical_smiles": C.MolToSmiles(mol),
        "inchikey": C.MolToInchiKey(mol) or None,
        "heavy_atoms": heavy,
        "mw": round(K["Descriptors"].MolWt(mol), 2),
        "logp": round(K["Crippen"].MolLogP(mol), 2),
        "hbd": rdMD.CalcNumLipinskiHBD(mol),
        "hba": rdMD.CalcNumLipinskiHBA(mol),
        "tpsa": round(rdMD.CalcTPSA(mol), 2),
        "rotatable_bonds": rdMD.CalcNumRotatableBonds(mol),
        "rings": rdMD.CalcNumRings(mol),
        "formal_charge": C.GetFormalCharge(mol),
    }
    try:
        m["qed"] = round(K["QED"].qed(mol), 3)
    except Exception:  # noqa: BLE001
        m["qed"] = None
    try:
        m["sa_score"] = round(K["sascorer"].calculateScore(mol), 2)
    except Exception:  # noqa: BLE001
        m["sa_score"] = None
    m["lipinski_violations"] = sum([m["mw"] > 500, m["logp"] > 5, m["hbd"] > 5, m["hba"] > 10])
    pains = [e.GetDescription() for e in K["cats"]["PAINS"].GetMatches(mol)]
    brenk = [e.GetDescription() for e in K["cats"]["Brenk"].GetMatches(mol)]
    m["pains_alerts"], m["brenk_alerts"] = pains, brenk
    if pains:
        errors.append("PAINS pan-assay interference alert: " + ", ".join(sorted(set(pains))) +
                      " (frequent false positive in assays; redesign the scaffold)")
    if m["sa_score"] is not None and m["sa_score"] > SA_FAIL:
        errors.append(f"synthetic accessibility score {m['sa_score']} > {SA_FAIL} (practically unsynthesizable)")
    elif m["sa_score"] is not None and m["sa_score"] > SA_WARN:
        warns.append(f"synthetic accessibility score {m['sa_score']} > {SA_WARN} (hard to make)")
    if m["lipinski_violations"] > 1:
        warns.append(f"{m['lipinski_violations']} Lipinski Rule-of-5 violations (oral bioavailability unlikely)")
    if brenk:
        warns.append("Brenk toxicophore / unwanted group: " + ", ".join(sorted(set(brenk))))
    if m["qed"] is not None and m["qed"] < QED_WARN:
        warns.append(f"QED {m['qed']} < {QED_WARN} (low drug-likeness)")
    sizes = _ring_sizes(mol)
    if any(s > 12 for s in sizes):
        warns.append(f"macrocycle (ring of {max(sizes)} atoms)")
    if any(s in (3, 4) for s in sizes):
        warns.append("strained 3/4-membered ring")
    if m["formal_charge"]:
        warns.append(f"net formal charge {m['formal_charge']:+d}")
    return errors, warns, m


def check_chem(path: pathlib.Path, res: SciResult, allow_salts: bool = False) -> None:
    res.kind = "chemistry"
    items = _read_chem_inputs(path, res)
    if not res.ok:
        return
    if not items:
        res.fail("no molecules found")
        return
    if len(items) > MAX_RECORDS:
        res.fail(f"{len(items)} molecules > {MAX_RECORDS} per file")
        return
    seen: dict[str, str] = {}
    n_ok = 0
    for name, smi, mol, err in items:
        rec: dict[str, Any] = {"name": name, "input": smi[:200]}
        if mol is None:
            rec["errors"] = [f"RDKit could not parse/sanitize: {err or 'invalid structure'}"]
            rec["warnings"] = []
        else:
            errs, warns, metrics = check_molecule(mol, allow_salts)
            rec.update(metrics)
            key = metrics.get("inchikey") or metrics.get("canonical_smiles")
            if key and key in seen:
                warns.append(f"duplicate of {seen[key]}")
            elif key:
                seen[key] = name
            rec["errors"], rec["warnings"] = errs, warns
        rec["pass"] = not rec["errors"]
        n_ok += rec["pass"]
        res.records.append(rec)
        for e in rec["errors"]:
            res.fail(f"{name}: {e}")
        for w in rec["warnings"]:
            res.warnings.append(f"{name}: {w}")
    res.summary = {"molecules": len(items), "passed": n_ok, "failed": len(items) - n_ok}


# --------------------------------------------------------------------------- biology: FASTA
def check_fasta(path: pathlib.Path, res: SciResult, allow_gaps: bool = False) -> None:
    res.kind = "fasta"
    try:
        from Bio import SeqIO
        from Bio.SeqUtils import gc_fraction, molecular_weight
        from Bio.SeqUtils.ProtParam import ProteinAnalysis
    except ImportError as exc:
        raise MissingDependency(f"BioPython is required ({exc}); pip install -r tools/requirements-chembio.txt") from exc
    text = path.read_text(encoding="utf-8", errors="replace")
    stripped = [l for l in text.splitlines() if l.strip() and not l.startswith(";")]
    if not stripped:
        res.fail("empty FASTA file")
        return
    if not stripped[0].startswith(">"):
        res.fail(f"text before the first '>' header: {stripped[0][:60]!r}")
        return
    records = list(SeqIO.parse(io.StringIO(text), "fasta"))
    if not records:
        res.fail("no FASTA records")
        return
    if len(records) > MAX_RECORDS:
        res.fail(f"{len(records)} records > {MAX_RECORDS} per file")
        return
    ids: set[str] = set()
    counts = {"protein": 0, "dna": 0, "rna": 0}
    for i, r in enumerate(records, 1):
        rid = r.id.strip()
        rec: dict[str, Any] = {"id": rid or f"record{i}", "errors": [], "warnings": []}
        res.records.append(rec)
        if not rid:
            rec["errors"].append("empty record ID")
        elif rid in ids:
            rec["errors"].append("duplicate record ID")
        ids.add(rid)
        seq = re.sub(r"\s+", "", str(r.seq)).upper()
        rec["length"] = len(seq)
        if not seq:
            rec["errors"].append("empty sequence")
        else:
            body = seq[:-1] if seq.endswith("*") else seq
            if "*" in body:
                rec["errors"].append("'*' (stop) inside the sequence; only a terminal stop is allowed")
            if "-" in body and not allow_gaps:
                rec["errors"].append("gap characters '-' (aligned sequence); submit ungapped sequences or pass --allow-gaps")
            core = body.replace("-", "").replace("*", "")
            chars = set(core)
            if chars and chars <= NUC and sum(c in NUC_CORE for c in core) / len(core) >= 0.9:
                if "T" in chars and "U" in chars:
                    rec["errors"].append("nucleotide sequence mixes T and U")
                stype = "rna" if "U" in chars else "dna"
            elif chars <= PROT:
                stype = "protein"
            else:
                bad = "".join(sorted(chars - PROT - NUC))
                rec["errors"].append(f"characters outside the IUPAC alphabets: {bad!r}")
                stype = "invalid"
            rec["type"] = stype
            if stype in counts:
                counts[stype] += 1
            if len(core) < 10:
                rec["warnings"].append(f"very short sequence ({len(core)})")
            amb = sum(c in "XN" for c in core) / max(len(core), 1)
            if amb > 0.5:
                rec["warnings"].append(f"{amb:.0%} ambiguous residues (X/N)")
            if not rec["errors"] and core:
                try:
                    if stype == "protein":
                        clean = "".join(c for c in core if c in "ACDEFGHIKLMNPQRSTVWY")
                        if clean:
                            pa = ProteinAnalysis(clean)
                            rec["mw_da"] = round(pa.molecular_weight(), 1)
                            rec["pI"] = round(pa.isoelectric_point(), 2)
                            rec["aromaticity"] = round(pa.aromaticity(), 3)
                    else:
                        rec["gc_percent"] = round(100 * gc_fraction(core, ambiguous="ignore"), 2)
                        clean = "".join(c for c in core if c in "ACGTU")
                        if clean and len(clean) == len(core):
                            rec["mw_da"] = round(molecular_weight(clean, seq_type="RNA" if stype == "rna" else "DNA"), 1)
                except (ValueError, KeyError) as exc:
                    rec["warnings"].append(f"metrics unavailable: {exc}")
        rec["pass"] = not rec["errors"]
        for e in rec["errors"]:
            res.fail(f"{rec['id']}: {e}")
        for w in rec["warnings"]:
            res.warnings.append(f"{rec['id']}: {w}")
    res.summary = {"records": len(records), "passed": sum(r["pass"] for r in res.records), **counts,
                   "total_length": sum(r["length"] for r in res.records)}


# --------------------------------------------------------------------------- biology: structures
_PREDICTED_HEAD = re.compile(r"(?<![A-Z0-9])(ALPHAFOLD|PLDDT|ESMFOLD|COLABFOLD|ROSETTAFOLD|OPENFOLD|BOLTZ-?[12]|CHAI-1)(?![A-Z0-9])")
_PREDICTED_NAME = re.compile(r"(?i)(^AF-[A-Z0-9]+-F\d|alphafold|esmfold|colabfold|boltz|chai-?1|(?<![a-z0-9])af[23](?![a-z0-9]))")


def check_structure(path: pathlib.Path, res: SciResult) -> None:
    res.kind = "structure"
    try:
        import numpy as np
        from Bio.PDB import MMCIFParser, NeighborSearch, PDBParser
    except ImportError as exc:
        raise MissingDependency(f"BioPython + numpy are required ({exc}); pip install -r tools/requirements-chembio.txt") from exc
    import warnings as _w
    parser = MMCIFParser(QUIET=True) if path.suffix.lower() in (".cif", ".mmcif") else PDBParser(QUIET=True, PERMISSIVE=True)
    try:
        with _w.catch_warnings():
            _w.simplefilter("ignore")
            structure = parser.get_structure(path.stem[:20] or "s", str(path))
    except Exception as exc:  # noqa: BLE001 - Bio.PDB raises assorted errors on malformed input
        res.fail(f"could not parse structure: {str(exc)[:200]}")
        return
    models = list(structure)
    if not models:
        res.fail("no models / atoms in the file")
        return
    model = models[0]
    chains = [c for c in model if len(c)]
    residues = [r for c in chains for r in c]
    atoms = [a for r in residues for a in r]
    if not chains or not residues or not atoms:
        res.fail("no chains / residues / atoms")
        return
    if len(atoms) > MAX_ATOMS:
        res.fail(f"{len(atoms)} atoms > {MAX_ATOMS}")
        return
    coords = np.array([a.get_coord() for a in atoms], dtype=float)
    finite = np.isfinite(coords).all(axis=1)
    if not finite.all():
        bad = [f"{a.get_parent().get_parent().id}/{a.get_parent().get_resname()}{a.get_parent().id[1]}/{a.get_id()}"
               for a, ok in zip(atoms, finite) if not ok]
        res.fail(f"{len(bad)} atom(s) with NaN/Inf coordinates, e.g. {', '.join(bad[:3])}")
        return
    # residue index within its chain -> adjacency (bonded neighbours are excluded from clash tests)
    index: dict[int, tuple[str, int, bool]] = {}
    for c in chains:
        for i, r in enumerate(c):
            index[id(r)] = (c.id, i, r.id[0] == " ")
    def label(a: Any) -> str:
        r = a.get_parent()
        return f"{r.get_parent().id}/{r.get_resname()}{r.id[1]}{r.id[2].strip()}:{a.get_id()}"
    def adjacent(a: Any, b: Any) -> bool:
        ca, ia, _ = index[id(a.get_parent())]
        cb, ib, _ = index[id(b.get_parent())]
        return ca == cb and abs(ia - ib) <= 1
    ns = NeighborSearch(atoms)
    overlaps, ca_close, clashes, contacts = [], [], [], 0
    for a, b in ns.search_all(CONTACT_WARN_A, level="A"):
        d = float(np.linalg.norm(a.get_coord() - b.get_coord()))
        ra, rb = a.get_parent(), b.get_parent()
        if d < OVERLAP_A:
            overlaps.append(f"{label(a)}-{label(b)} {d:.2f} A")
            continue
        if ra is rb:
            continue
        if a.get_id() == "CA" and b.get_id() == "CA" and d < CA_CA_MIN_A:
            ca_close.append(f"{label(a)}-{label(b)} {d:.2f} A")
            continue
        if a.element == "H" or b.element == "H" or ra.id[0] == "W" or rb.id[0] == "W" or adjacent(a, b):
            continue
        poly = index[id(ra)][2] and index[id(rb)][2]
        if poly and d < CLASH_A:
            clashes.append(f"{label(a)}-{label(b)} {d:.2f} A")
        elif not (a.get_id() == "SG" and b.get_id() == "SG"):
            contacts += 1
    if overlaps:
        res.fail(f"{len(overlaps)} overlapping atom pair(s) (< {OVERLAP_A} A), e.g. {'; '.join(overlaps[:3])}")
    if ca_close:
        res.fail(f"{len(ca_close)} C-alpha pair(s) closer than {CA_CA_MIN_A} A, e.g. {'; '.join(ca_close[:3])}")
    if clashes:
        res.fail(f"{len(clashes)} severe steric clash(es) (< {CLASH_A} A, non-adjacent residues), e.g. {'; '.join(clashes[:3])}")
    if contacts:
        res.warnings.append(f"{contacts} close heavy-atom contact(s) < {CONTACT_WARN_A} A between non-adjacent residues "
                            "(possible clashes, metal sites or covalent links; reviewer should inspect)")
    bf = np.array([a.get_bfactor() for a in atoms], dtype=float)
    head = path.read_text(encoding="utf-8", errors="replace")[:4000].upper()
    predicted = bool(_PREDICTED_HEAD.search(head) or _PREDICTED_NAME.search(path.name))
    res.summary = {
        "models": len(models), "chains": len(chains), "residues": len(residues), "atoms": len(atoms),
        "polymer_residues": sum(1 for r in residues if r.id[0] == " "),
        "b_factor" if not predicted else "plddt": {"min": round(float(bf.min()), 2), "mean": round(float(bf.mean()), 2),
                                                   "max": round(float(bf.max()), 2)},
        "predicted_model": predicted,
    }
    if predicted and float(bf.mean()) < 50:
        res.warnings.append(f"mean pLDDT {bf.mean():.1f} < 50 (low-confidence predicted model)")
    if len(models) > 1:
        res.warnings.append(f"{len(models)} models: only the first was checked")


# --------------------------------------------------------------------------- reproducibility
_PIN = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*(\[[A-Za-z0-9,._-]+\])?==[A-Za-z0-9.!+_-]+(\s*;\s*[^#]+)?(\s+--hash=sha256:[a-f0-9]{64})*$")


def _sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def _inside(base: pathlib.Path, relpath: str) -> pathlib.Path | None:
    if relpath.startswith(("/", "\\")) or re.match(r"^[A-Za-z]:", relpath):
        return None
    target = (base / relpath).resolve()
    return target if target.is_relative_to(base.resolve()) else None


def check_repro(path: pathlib.Path, res: SciResult) -> None:
    res.kind = "reproducibility"
    sys.path.insert(0, str(ROOT / "tools"))
    import submission_lib as sl
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        res.fail(f"invalid JSON: {exc}")
        return
    for e in sl.validate_schema(data, sl.load_schema("repro-manifest.schema.json")):
        res.fail(f"schema: {e}")
    if not res.ok:
        return
    base = path.parent
    if data["problem_id"] not in sl.catalog():
        res.fail(f"problem_id {data['problem_id']} is not in the catalog")
    listed: dict[str, str] = {}
    for f in data["files"]:
        target = _inside(base, f["path"])
        if target is None:
            res.fail(f"{f['path']}: must be a relative path inside the manifest folder")
            continue
        norm = target.relative_to(base.resolve()).as_posix()
        listed[norm] = f["sha256"]
        if not target.is_file():
            res.fail(f"{f['path']}: listed file not found")
        elif target.stat().st_size > MAX_BYTES:
            res.fail(f"{f['path']}: larger than 5 MB (reference large data as a dataset with a URL + checksum)")
        elif _sha256_file(target) != f["sha256"]:
            res.fail(f"{f['path']}: SHA-256 mismatch (file changed after the manifest was written)")
    for key, what in ((data["entrypoint"]["script"], "entrypoint script"), (data["environment"]["requirements"], "requirements file")):
        t = _inside(base, key)
        if t is None or t.relative_to(base.resolve()).as_posix() not in listed:
            res.fail(f"{what} '{key}' must be listed in files[] with its SHA-256")
    req = _inside(base, data["environment"]["requirements"])
    if req is not None and req.is_file():
        n = 0
        for ln, line in enumerate(req.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            s = line.split(" #", 1)[0].strip()
            if not s or s.startswith("#"):
                continue
            n += 1
            if s.startswith(("-e", "--editable", "git+", "http:", "https:", "-r", "--requirement", "--index-url", "--extra-index-url", "-i ")) or "@" in s.split(";")[0]:
                res.fail(f"requirements line {ln}: '{s[:60]}' (VCS / URL / editable / nested installs are not reproducible)")
            elif not _PIN.match(s):
                res.fail(f"requirements line {ln}: '{s[:60]}' is not pinned (use name==version)")
        if n == 0:
            res.fail("requirements file is empty (pin every dependency, e.g. numpy==2.1.3)")
    for r in data["claimed_results"]:
        if not math.isfinite(r["value"]):
            res.fail(f"claimed result {r['metric']}: value must be finite")
        if r.get("output_file"):
            t = _inside(base, r["output_file"])
            if t is None or t.relative_to(base.resolve()).as_posix() not in listed:
                res.fail(f"claimed result {r['metric']}: output_file must be listed in files[]")
    res.summary = {"problem_id": data["problem_id"], "files": len(data["files"]), "datasets": len(data["datasets"]),
                   "claimed_results": len(data["claimed_results"]), "random_seed": data["random_seed"],
                   "executed": False}
    res.warnings.append("manifest validated statically; the code was NOT executed (a reviewer re-runs it in a sandbox)")


# --------------------------------------------------------------------------- driver
def check_file(path: pathlib.Path, allow_salts: bool = False, allow_gaps: bool = False) -> SciResult:
    path = pathlib.Path(path)
    res = SciResult(path=rel(path))
    if not path.is_file():
        res.fail("file not found")
        return res
    if path.stat().st_size == 0:
        res.kind = kind_of(path) or "unknown"
        res.fail("empty file")
        return res
    if path.stat().st_size > MAX_BYTES:
        res.fail("file larger than 5 MB")
        return res
    kind = kind_of(path)
    if kind == "chem":
        check_chem(path, res, allow_salts)
    elif kind == "fasta":
        check_fasta(path, res, allow_gaps)
    elif kind == "structure":
        check_structure(path, res)
    elif kind == "repro":
        check_repro(path, res)
    else:
        res.fail("unsupported file type (chemistry: .smi .sdf .mol, or .csv/.json with a smiles column; "
                 "biology: .fasta .fa .faa .fna .pdb .cif; reproducibility: repro.json)")
    return res


def is_artifact(p: str) -> bool:
    pp = pathlib.PurePosixPath(p)
    return pp.suffix.lower() in ARTIFACT_EXT or pp.name == "repro.json" or pp.name.endswith(".repro.json")


def changed_files(base: str) -> list[pathlib.Path]:
    def run(*a: str) -> str:
        return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    try:
        out = run("diff", "--name-only", "--diff-filter=AMR", f"{base}...HEAD")
    except subprocess.CalledProcessError:
        out = run("diff", "--name-only", "--diff-filter=AMR", base, "HEAD")
    paths = []
    for p in out.splitlines():
        if not p or p.startswith(SELFTEST_DIR + "/"):
            continue
        full = ROOT / p
        if is_artifact(p) or (p.startswith("submissions/") and full.suffix.lower() in TABLE_EXT and full.is_file()
                              and kind_of(full) == "chem"):
            paths.append(full)
    return paths


def all_files() -> list[pathlib.Path]:
    out: list[pathlib.Path] = []
    for r in SCAN_ROOTS:
        for p in (ROOT / r).rglob("*"):
            if not p.is_file():
                continue
            if is_artifact(p.name) or (p.suffix.lower() in TABLE_EXT and "artifacts" in p.parts and kind_of(p) == "chem"):
                out.append(p)
    return sorted(out)


def print_result(r: SciResult, expect_fail: bool = False, max_lines: int = 12) -> None:
    tag = ("REJECTED (expected)" if not r.ok else "PASSED (should have failed)") if expect_fail else ("PASS" if r.ok else "FAIL")
    print(f"[{tag}] {r.path}  ({r.kind})")
    if r.summary:
        print("   summary: " + json.dumps(r.summary, ensure_ascii=False))
    for e in r.errors[:max_lines]:
        print(f"   x {e}")
    if len(r.errors) > max_lines:
        print(f"   x ... {len(r.errors) - max_lines} more error(s) (use --json for all)")
    for w in r.warnings[:max_lines]:
        print(f"   ! {w}")
    if len(r.warnings) > max_lines:
        print(f"   ! ... {len(r.warnings) - max_lines} more warning(s)")
    if r.kind == "chemistry" and not expect_fail:
        for rec in r.records[:max_lines]:
            if "mw" in rec:
                print(f"   - {rec['name'][:28]:<28} MW {rec['mw']:>7} logP {rec['logp']:>5} HBD {rec['hbd']} HBA {rec['hba']} "
                      f"TPSA {rec['tpsa']:>6} QED {rec['qed']} SA {rec['sa_score']} Ro5 viol {rec['lipinski_violations']} "
                      f"{'PASS' if rec['pass'] else 'FAIL'}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--changed", metavar="REF", help="check chem/bio artifacts added/changed vs REF")
    ap.add_argument("--all", action="store_true", help="check every chem/bio artifact under submissions/")
    ap.add_argument("--expect-fail", action="store_true", help="self-test: every file must be rejected")
    ap.add_argument("--allow-salts", action="store_true", help="multi-fragment molecules: check the largest fragment")
    ap.add_argument("--allow-gaps", action="store_true", help="accept '-' gap characters in FASTA (alignments)")
    ap.add_argument("--json", action="store_true", help="print the full JSON report")
    ap.add_argument("--versions", action="store_true", help="print RDKit / BioPython versions and exit")
    a = ap.parse_args(argv)
    if a.versions:
        print(json.dumps(deps_status()))
        return 0 if all(deps_status().values()) else 2
    paths = []
    for f in a.files:
        fp = pathlib.Path(f).resolve()
        if fp.is_dir():  # a folder (e.g. a repro bundle): every chem/bio artifact inside it
            paths += [p for p in fp.rglob("*") if p.is_file() and (is_artifact(p.name) or kind_of(p) == "chem")]
        else:
            paths.append(fp)
    if a.changed:
        paths += changed_files(a.changed)
    if a.all:
        paths += all_files()
    paths = sorted(set(paths))
    if not paths:
        print("No chemistry / biology artifacts to check.")
        return 0
    try:
        results = [check_file(p, a.allow_salts, a.allow_gaps) for p in paths]
    except MissingDependency as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    if a.json:
        print(json.dumps([asdict(r) for r in results], indent=2, ensure_ascii=False))
    else:
        for r in results:
            print_result(r, a.expect_fail)
    if a.expect_fail:
        ok = all(not r.ok for r in results)
        print(f"\nSelf-test: {sum(not r.ok for r in results)}/{len(results)} bad files rejected.")
        return 0 if ok else 1
    n_ok = sum(r.ok for r in results)
    if not a.json:
        print(f"\n{n_ok}/{len(results)} chemistry/biology artifact(s) passed the in-silico checks.")
    return 0 if n_ok == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
