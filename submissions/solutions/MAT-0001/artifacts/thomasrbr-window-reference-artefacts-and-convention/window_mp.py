"""Electrochemical stability window vs Na+/Na from Materials Project DFT formation energies (public OPTIMADE, no key).

CPU only. Independent cross-check of the MLIP-based windows in ../results/hull_orb.json:
the hull and the Na grand-potential profile are built from MP corrected formation energies (GGA/GGA+U scheme).

Usage:
    python window_mp.py Na-Al-Cl:NaAlCl4 Na-P-S:Na3PS4 "Al-F-Na-O-P:Na3Al2P2O8F3,NaAlPO4F"

Writes mp_cache/<elements>.json (one file per exact element set, reused) and windows_mp.json.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys
import time
import urllib.parse
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
CACHE = HERE / "mp_cache"
BASE = "https://optimade.materialsproject.org/v1/structures"
FIELDS = "chemical_formula_reduced,_mp_stability,nsites,species_at_sites"


def _get(url: str, tries: int = 5) -> dict:
    for i in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "optimade-client"})
            with urllib.request.urlopen(req, timeout=120) as r:
                return json.load(r)
        except Exception as exc:
            if i == tries - 1:
                raise
            time.sleep(2 ** i)
            print(f"  retry {i + 1}: {exc}", flush=True)
    raise RuntimeError("unreachable")


def fetch_exact(els: list[str]) -> list[dict]:
    """All MP entries containing exactly these elements: [{id, formula, natoms, counts, e_form}] (cached)."""
    CACHE.mkdir(exist_ok=True)
    path = CACHE / ("-".join(els) + ".json")
    if path.exists():
        return json.loads(path.read_text())
    quoted = ",".join(f'"{e}"' for e in els)
    flt = f"elements HAS ALL {quoted} AND nelements={len(els)}"
    url = f"{BASE}?filter={urllib.parse.quote(flt)}&response_fields={FIELDS}&page_limit=100"
    out = []
    while url:
        doc = _get(url)
        for e in doc["data"]:
            a = e["attributes"]
            g = ((a.get("_mp_stability") or {}).get("gga_gga+u") or {})
            ef = g.get("formation_energy_per_atom")
            if ef is None:
                continue
            counts: dict[str, int] = {}
            for s in a["species_at_sites"]:
                counts[s] = counts.get(s, 0) + 1
            out.append({"id": e["id"], "formula": a["chemical_formula_reduced"], "counts": counts, "e_form": ef,
                        "e_hull_mp": g.get("energy_above_hull")})
        url = (doc.get("links") or {}).get("next")
        if isinstance(url, dict):
            url = url.get("href")
    path.write_text(json.dumps(out))
    print(f"  fetched {'-'.join(els)}: {len(out)}", flush=True)
    return out


def _is_chlorine_oxo(counts: dict) -> bool:
    """Cl-O bonded species (ClO2, Cl2O7, chlorites, chlorates, perchlorates). MP's corrected energies overbind them by
    about 2 eV per formula unit (NaClO4: -6.05 eV in MP against -3.97 eV measured), which fakes low anodic limits."""
    if "Cl" not in counts or "O" not in counts:
        return False
    others = sum(v for k, v in counts.items() if k not in ("Cl", "O"))
    ratio = counts["O"] / counts["Cl"]
    return others == 0 or (ratio in (2.0, 3.0, 4.0) and others <= counts["Cl"])


def build_pd(els: list[str], excl: set[str] = frozenset()):
    from pymatgen.analysis.phase_diagram import PDEntry, PhaseDiagram
    from pymatgen.core import Composition

    entries = [PDEntry(Composition(e), 0.0, name=f"{e}-ref") for e in els]
    for n in range(2, len(els) + 1):
        for sub in itertools.combinations(els, n):
            for r in fetch_exact(list(sub)):
                if r["formula"] in excl or r["id"] in excl:
                    continue
                if "no-clo" in excl and _is_chlorine_oxo(r["counts"]):
                    continue
                comp = Composition(r["counts"])
                entries.append(PDEntry(comp, r["e_form"] * comp.num_atoms, name=r["id"]))
    return PhaseDiagram(entries), entries


def window(pd, entries, formula: str, ion: str = "Na") -> dict:
    from pymatgen.core import Composition, Element

    target = Composition(formula).reduced_composition
    cands = [e for e in entries if e.composition.reduced_composition == target]
    if not cands:
        return {"formula": formula, "error": "no MP entry with this composition"}
    best = min(cands, key=lambda e: e.energy_per_atom)
    ehull = pd.get_e_above_hull(best)
    prof = pd.get_element_profile(Element(ion), best.composition)
    steps = []
    for i, st in enumerate(prof):
        v_lo = -st["chempot"]
        v_hi = -prof[i + 1]["chempot"] if i + 1 < len(prof) else float("inf")
        steps.append({"V_from": round(v_lo, 3), "V_to": None if v_hi == float("inf") else round(v_hi, 3),
                      "dNa": round(st["evolution"], 4),
                      "phases": sorted(e.composition.reduced_formula for e in st["entries"])})
    stable = [s for s in steps if abs(s["dNa"]) < 1e-6]
    res = {"formula": target.reduced_formula, "mp_id": best.name, "e_hull_meV": round(1000 * ehull, 1),
           "window_V": [stable[0]["V_from"], stable[0]["V_to"]] if stable else None, "steps": steps}
    return res


def main() -> None:
    out_path = HERE / "windows_mp.json"
    out = json.loads(out_path.read_text()) if out_path.exists() else {}
    excl = {a.split("=", 1)[1] for a in sys.argv[1:] if a.startswith("--exclude=")}
    tag = ("__no_" + "_".join(sorted(excl))) if excl else ""
    for arg in [a for a in sys.argv[1:] if not a.startswith("--")]:
        system, formulas = arg.split(":")
        els = sorted(system.split("-"))
        print(f"== {'-'.join(els)}", flush=True)
        try:
            pd, entries = build_pd(els, excl)
        except Exception as exc:
            print(f"  FAILED: {exc}", flush=True)
            continue
        for f in formulas.split(","):
            if "@" in f:  # hypothetical phase: FORMULA@E_HULL_MEV, placed that far above the MP hull at its composition
                from pymatgen.analysis.phase_diagram import PDEntry, PhaseDiagram
                from pymatgen.core import Composition

                f, eh = f.split("@")
                comp = Composition(f)
                e_hull_ref = pd.get_hull_energy_per_atom(comp)
                new = PDEntry(comp, (e_hull_ref + float(eh) / 1000.0) * comp.num_atoms, name=f"hyp+{eh}meV")
                entries_f = entries + [new]
                # the hypothetical phase is forced onto the hull so that its own stability window is defined:
                # the window is then the one it would have IF it were synthesised (metastable-phase convention).
                pd_f = PhaseDiagram(entries + [PDEntry(comp, (e_hull_ref - 1e-4) * comp.num_atoms, name=new.name)])
                r = window(pd_f, [e for e in pd_f.all_entries], f)
                r["e_hull_meV"] = float(eh)
                r["note"] = "hypothetical; window computed with the phase placed on the hull (upper bound on its width)"
            else:
                r = window(pd, entries, f)
            out[r.get("formula", f) + tag] = r
            w = r.get("window_V")
            if w:
                ox = next((s for s in r["steps"] if s["V_from"] == w[1]), None)
                red = [s for s in r["steps"] if s["V_to"] == w[0]]
                print(f"  {r['formula']:18s} {r['mp_id']:12s} E_hull={r['e_hull_meV']:5.1f} meV  window {w[0]} - {w[1]} V"
                      f"  | ox -> {ox['phases'] if ox else '?'} | red -> {red[-1]['phases'] if red else '?'}", flush=True)
            else:
                print(f"  {f}: {r.get('error', 'no stable step')}", flush=True)
        out_path.write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
