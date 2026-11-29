#!/usr/bin/env python3
"""Regenerates the structure / molblock / repro fixtures in this folder (needs rdkit + biopython).

  python verifiers/chem-bio/selftest/make_fixtures.py

The ideal poly-alanine helix is built with standard internal coordinates (NeRF), so the passing
PDB has textbook geometry; the failing PDBs are the same helix with one controlled defect each.
"""
from __future__ import annotations

import hashlib
import json
import math
import pathlib

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
PASS, FAIL = HERE / "should_pass", HERE / "should_fail"


def place(a, b, c, bond, angle, torsion):
    """Position of atom d given a, b, c and the c-d bond, b-c-d angle, a-b-c-d torsion (degrees)."""
    angle, torsion = math.radians(angle), math.radians(torsion)
    bc = (c - b) / np.linalg.norm(c - b)
    n = np.cross(b - a, bc)
    n /= np.linalg.norm(n)
    m = np.column_stack([bc, np.cross(n, bc), n])
    d2 = np.array([-bond * math.cos(angle), bond * math.sin(angle) * math.cos(torsion), bond * math.sin(angle) * math.sin(torsion)])
    return c + m @ d2


def helix(n_res: int = 12, phi: float = -57.0, psi: float = -47.0, omega: float = 180.0):
    N = np.array([0.0, 0.0, 0.0])
    CA = np.array([1.458, 0.0, 0.0])
    C = CA + 1.525 * np.array([-math.cos(math.radians(111.2)), math.sin(math.radians(111.2)), 0.0])
    res = []
    for i in range(n_res):
        if i:
            N = place(prevN, prevCA, prevC, 1.329, 116.2, psi)
            CA = place(prevCA, prevC, N, 1.458, 121.7, omega)
            C = place(prevC, N, CA, 1.525, 111.2, phi)
        O = place(N, CA, C, 1.231, 120.5, psi + 180.0)
        CB = place(C, N, CA, 1.530, 110.5, -122.6)
        res.append({"N": N, "CA": CA, "C": C, "O": O, "CB": CB})
        prevN, prevCA, prevC = N, CA, C
    return res


def pdb_text(res, header: str, chain: str = "A", tweak=None) -> str:
    lines = [f"HEADER    {header:<40}", "REMARK   1 UNSOLVED SCIENCE CHEM-BIO SELFTEST FIXTURE"]
    serial = 1
    for i, atoms in enumerate(res, 1):
        for name in ("N", "CA", "C", "O", "CB"):
            x, y, z = atoms[name]
            sx, sy, sz = (f"{v:8.3f}" for v in (x, y, z))
            if tweak:
                sx, sy, sz = tweak(i, name, sx, sy, sz)
            el = name[0]
            lines.append(f"ATOM  {serial:5d}  {name:<3} ALA {chain}{i:4d}    {sx}{sy}{sz}  1.00 20.00          {el:>2}")
            serial += 1
    lines += [f"TER   {serial:5d}      ALA {chain}{len(res):4d}", "END"]
    return "\n".join(lines) + "\n"


def sha(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> None:
    PASS.mkdir(exist_ok=True)
    FAIL.mkdir(exist_ok=True)
    h = helix()
    (PASS / "ideal_helix.pdb").write_text(pdb_text(h, "DE NOVO DESIGN (IDEAL HELIX)"), encoding="utf-8")

    from Bio.PDB import MMCIFIO, PDBParser
    s = PDBParser(QUIET=True).get_structure("helix", str(PASS / "ideal_helix.pdb"))
    io = MMCIFIO()
    io.set_structure(s)
    io.save(str(PASS / "ideal_helix.cif"))

    (FAIL / "nan_coordinates.pdb").write_text(pdb_text(h, "NAN COORDINATES", tweak=lambda i, n, x, y, z: (
        ("     nan", y, z) if (i, n) == (5, "CA") else (x, y, z))), encoding="utf-8")
    # residue 9 shifted onto residue 3: severe clash, CA-CA << 2 A, but each residue internally intact
    shifted = [dict(a) for a in h]
    delta = h[2]["CA"] - h[8]["CA"] + np.array([0.6, 0.3, 0.2])
    shifted[8] = {k: v + delta for k, v in h[8].items()}
    (FAIL / "steric_clash.pdb").write_text(pdb_text(shifted, "STERIC CLASH"), encoding="utf-8")
    dup = [dict(a) for a in h]
    dup[6] = dict(h[6], CB=h[2]["CB"] + np.array([0.1, 0.1, 0.0]))
    (FAIL / "overlapping_atoms.pdb").write_text(pdb_text(dup, "OVERLAPPING ATOMS"), encoding="utf-8")
    (FAIL / "no_atoms.pdb").write_text("HEADER    EMPTY MODEL\nREMARK   1 NO COORDINATES\nEND\n", encoding="utf-8")

    from rdkit import Chem
    from rdkit.Chem import AllChem
    m = Chem.AddHs(Chem.MolFromSmiles("CC(=O)Oc1ccccc1C(=O)O"))
    AllChem.EmbedMolecule(m, randomSeed=7)
    m = Chem.RemoveHs(m)
    m.SetProp("_Name", "aspirin")
    (PASS / "aspirin.mol").write_text(Chem.MolToMolBlock(m), encoding="utf-8")
    w = Chem.SDWriter(str(PASS / "candidates.sdf"))
    for name, smi in (("ibuprofen", "CC(C)Cc1ccc(cc1)C(C)C(=O)O"), ("caffeine", "Cn1cnc2c1c(=O)n(C)c(=O)n2C")):
        mm = Chem.MolFromSmiles(smi)
        mm.SetProp("_Name", name)
        w.write(mm)
    w.close()
    # pentavalent carbon written straight into a molblock (RDKit refuses to sanitize it)
    bad = Chem.MolToMolBlock(Chem.MolFromSmiles("C(C)(C)(C)C", sanitize=False)).replace("  0  0  0  0  0  0  0  0  0  0  0  0", "  0  0  0  0  0  0  0  0  0  0  0  0", 1)
    lines = bad.splitlines()
    counts = lines[3]
    n_atoms, n_bonds = int(counts[:3]), int(counts[3:6])
    lines.insert(4 + n_atoms, "    0.0000    0.0000    0.0000 C   0  0  0  0  0  0  0  0  0  0  0  0")
    lines.insert(4 + n_atoms + 1 + n_bonds, f"  1{n_atoms + 1:3d}  1  0")
    lines[3] = f"{n_atoms + 1:3d}{n_bonds + 1:3d}" + counts[6:]
    (FAIL / "pentavalent_carbon.mol").write_text("\n".join(lines) + "\n", encoding="utf-8")

    # reproducibility manifests
    ok = PASS / "repro_bio0001"
    ok.mkdir(exist_ok=True)
    (ok / "analysis.py").write_text(
        '"""Count residues with high B-factor in ubiquitin (1UBQ). Deterministic (seed fixed)."""\n'
        "import random\nimport sys\n\nrandom.seed(42)\n\n\ndef main(path):\n"
        "    b = [float(l[60:66]) for l in open(path) if l.startswith('ATOM') and l[12:16].strip() == 'CA']\n"
        "    print({'ca_atoms': len(b), 'mean_b': round(sum(b) / len(b), 2)})\n\n\n"
        "if __name__ == '__main__':\n    main(sys.argv[1])\n", encoding="utf-8")
    (ok / "requirements.txt").write_text("numpy==2.1.3\nbiopython==1.85\n", encoding="utf-8")
    (ok / "results.json").write_text(json.dumps({"ca_atoms": 76, "mean_b": 10.58}) + "\n", encoding="utf-8")
    manifest = {
        "schema_version": "1.0", "problem_id": "BIO-0001", "title": "Selftest: C-alpha B-factor summary of ubiquitin",
        "entrypoint": {"script": "analysis.py", "command": "python analysis.py 1UBQ.pdb", "expected_runtime_minutes": 1},
        "environment": {"python": "3.12", "requirements": "requirements.txt"},
        "random_seed": 42,
        "datasets": [{"name": "PDB 1UBQ (ubiquitin, 1.8 A)", "url": "https://files.rcsb.org/download/1UBQ.pdb",
                      "sha256": "d4a6812d8951cf6594e6a0763f089e35f5a80b62acb3c117b2c5565228a7b161", "version": "RCSB download", "license": "CC0-1.0"}],
        "files": [{"path": f, "sha256": sha(ok / f)} for f in ("analysis.py", "requirements.txt", "results.json")],
        "claimed_results": [{"metric": "ca_atoms", "value": 76, "tolerance": 0, "output_file": "results.json"}],
    }
    (ok / "repro.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    def bad_repro(name: str, mutate) -> None:
        d = FAIL / name
        d.mkdir(exist_ok=True)
        for f in ("analysis.py", "requirements.txt", "results.json"):
            (d / f).write_bytes((ok / f).read_bytes())
        mf = json.loads(json.dumps(manifest))
        mutate(d, mf)
        (d / "repro.json").write_text(json.dumps(mf, indent=2) + "\n", encoding="utf-8")

    def checksum(d, mf):
        (d / "results.json").write_text(json.dumps({"ca_atoms": 99, "mean_b": 1.0}) + "\n", encoding="utf-8")

    def unpinned(d, mf):
        (d / "requirements.txt").write_text("numpy>=1.20\ngit+https://github.com/example/pkg\n", encoding="utf-8")
        for f in mf["files"]:
            if f["path"] == "requirements.txt":
                f["sha256"] = sha(d / "requirements.txt")

    def traversal(d, mf):
        mf["files"].append({"path": "../../../../etc/passwd", "sha256": "0" * 64})

    def schema(d, mf):
        del mf["random_seed"]
        mf["datasets"][0]["url"] = "http://insecure.example.com/data.csv"

    bad_repro("repro_checksum_mismatch", checksum)
    bad_repro("repro_unpinned_requirements", unpinned)
    bad_repro("repro_path_traversal", traversal)
    bad_repro("repro_schema_errors", schema)
    print("fixtures written")


if __name__ == "__main__":
    main()
