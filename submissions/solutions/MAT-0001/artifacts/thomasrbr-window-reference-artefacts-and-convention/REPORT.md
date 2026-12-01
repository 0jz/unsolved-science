# MAT-0001 spec audit — the 4 V window clause flips with reference-set artefacts and with the thermodynamic convention

Sodium reading of the problem (the statement never names the mobile ion). All windows are versus Na+/Na.
Everything here is reproducible from public data with the attached script; nothing was fitted.

## 1. What was done

`window_mp.py` (attached) downloads the Materials Project corrected formation energies through the public OPTIMADE
endpoint (no key), builds the convex hull of the full chemical system and all subsystems, and reports the sodium
grand-potential stability interval of a compound together with the phases that bound it. A hypothetical phase can be
placed at a chosen energy above the hull (`FORMULA@meV`). Entries can be excluded by reduced formula (`--exclude=`), and
`--exclude=no-clo` removes every entry that contains both chlorine and oxygen with chlorine in a positive oxidation state.

The same compounds were run three times on 2026-12-01: with the unfiltered set, with the two sodium polychlorides
removed, and with the full exclusion list.

## 2. Result: the verdict depends on entries that are not ambient phases

| Compound | Unfiltered set | Polychlorides removed | Full exclusion list | Phase that sets the unfiltered limit |
|---|---|---|---|---|
| NaCl (mp-22862) | 0.000 – **3.746** V | — | 0.000 – **4.219** V | NaCl3 |
| NaAlCl4 (mp-23363) | 1.490 – **4.233** V | — | 1.490 – **4.544** V | NaCl3 |
| Na3SO4Cl (hypothetical, placed at +22 meV/atom) | 0.857 – **3.747** V | 0.857 – **3.915** V | 0.857 – **4.144** V | NaCl3, then NaClO4 |
| NaAl2OCl5 (hypothetical, placed at +17 meV/atom) | not run | 1.825 – **3.930** V | 1.825 – **4.545** V | Al11O18 |
| NaAl11O17 (mp-3405) | 0.305 – **2.245** V | — | 0.305 – **3.241** V | Al11O18 |
| Na2SO4 (mp-4770) | 0.858 – 4.143 V | — | 0.858 – 4.143 V | (unchanged) |
| Na3AlF6 (mp-3416) | 0.438 – 6.122 V | — | 0.438 – 6.122 V | (unchanged) |
| NaF (mp-682) | 0.000 – 5.877 V | — | 0.000 – 5.877 V | (unchanged) |
| Na3PS4 (mp-28782) | 1.232 – 2.114 V | — | 1.232 – 2.114 V | (unchanged) |

Raw outputs: `run_raw_no_exclusion.txt`, `run_raw_polychlorides_only.txt`, `run_raw_with_exclusion.txt`,
`run_raw_all_exclusions_oxychlorides.txt`, and the matching `windows_*.json` (every voltage step and its phases).

The entries responsible (Materials Project ids and their published energy above hull, as downloaded):

| Entry | E_hull in MP | Why it should not bound an ambient-pressure window |
|---|---|---|
| NaCl3, mp-1189265 | 0 | Sodium polychloride. NaCl3 and NaCl7 were predicted and made under high pressure (Zhang et al., Science 342, 1502, 2013); they are not ambient phases. |
| NaCl7, mp-1080771 | 0 | Same. |
| Al11O18, mp-1229215 | 0 | Oxygen-rich aluminium oxide with no ambient counterpart; it undercuts Al2O3 + O2. |
| ClO2 (mp-23207), ClO3 (mp-22869), Cl2O7 (mp-31050) | 0 | Formation energy is negative in the set (ClO2: −0.354 eV/atom, about −102 kJ/mol), whereas the measured value for ClO2 gas is +104.60 kJ/mol (NIST WebBook): the sign is wrong, by about 2 eV per formula unit. |
| NaClO4, mp-22968 | 0 | Formation energy −1.008 eV/atom, i.e. −6.05 eV per formula unit. It becomes an oxidation product of every Na–Cl–O compound. |
| NaF3, mp-976404 | 0.7 meV/atom | Sodium polyfluoride, same family as the polychlorides; harmless here only because F2 still wins. |

Consequence: with the unfiltered set, **no sodium chloride can pass a 4.0 V oxidation limit** (NaCl itself stops at
3.746 V), and with the two polychlorides removed **every one of them passes** (NaCl at 4.219 V). The clause is decided by
a data-curation choice that the statement does not make.

## 3. Result: the verdict also depends on enthalpy versus Gibbs energy

Experimental thermochemistry, NIST Chemistry WebBook (values read on 2026-12-01):

| Quantity | Value |
|---|---|
| ΔfH°(NaCl, solid) | −411.12 kJ/mol |
| S°(NaCl, solid) | 72.11 J/(mol K) |
| S°(Na, solid) | 51.30 J/(mol K) |
| ΔfH°(LiCl, solid) | −408.27 kJ/mol |
| S°(LiCl, solid) | 59.31 J/(mol K) |
| S°(Li, solid) | 29.12 J/(mol K) |
| S°(Cl2, gas, 1 bar) | 223.081 J/(mol K) |
| S°(O2, gas, 1 bar) | 205.152 J/(mol K) |

Oxidation limit of the binary chloride against its own metal, MCl → M + ½ Cl2:

| Salt | From ΔfH° (what a 0 K DFT hull approximates) | From ΔfG° at 298.15 K |
|---|---|---|
| NaCl | **4.261 V** | **3.981 V** |
| LiCl | **4.231 V** | **3.980 V** |

The Materials Project value for NaCl once the artefacts are removed (4.219 V) agrees with the enthalpy number, as expected
for corrected 0 K energies. The 4.00 V threshold sits between the two conventions: the gas entropy term is 0.345 V per
electron for chlorine evolution. For a limit set by oxygen evolution with two electrons per ½ O2 (the case of sulfates,
for example 2 Na3SO4Cl → 2 Na + Na2S2O7 + 2 NaCl + ½ O2) the term is 0.158 V, which moves 4.14 V to about 3.98 V.

So a contributor using DFT energies and a contributor using room-temperature free energies reach opposite verdicts for
chlorides and for sulfates, for lithium as well as for sodium, with no error on either side.

## 4. Result: a 0.1 V margin does not survive a change of energy source

For one and the same structure, NASICON-type Na2Mg2(SO4)3 (mp-2714819), the oxidation limit is 4.125 V with Materials
Project energies and 3.957 V when the hull is rebuilt with a machine-learned potential (MACE-OMat-0 + D3, same
competing phases): 0.17 V apart, on opposite sides of 4 V. Any window within about 0.2 V of the threshold is not decided
by the calculation.

A related trap when hulls are rebuilt with a machine-learned potential: the molecular F2 reference (mp-21848) collapsed
to −440 eV/atom under MACE-OMat-0, which gave a "hull distance" of 297 300 meV/atom for a fluoride until that entry was
removed. Reference energies need a sanity check before any hull is trusted.

## 5. Relation to existing audits

- `MAT-0001/rynkatze-spec-audit-criteria` notes that the window is never checked and asks for a grand-potential
  calculation against a pinned Materials Project hull.
- `MAT-0001/ihatesas-m1-aimd-protocol` covers the conductivity number.
- Open pull request #3274 separates three readings of "4 V window" and asks for frozen entries.

This audit adds what none of them states: **pinning the reference set is not enough, because the pinned set contains
entries that decide the verdict and are not ambient phases, and because the temperature convention alone moves the limit
by 0.16 to 0.35 V across the threshold.**

## 6. Proposed fix (summary; full text in the submission file)

1. Publish, with the pinned reference set, an explicit exclusion list (at least: polyhalides known only under pressure,
   halogen oxides, hypothetical entries at E_hull = 0 with no ambient counterpart), and require every submission to
   report the phases that bound its window.
2. State the convention: either 0 K DFT energies, or Gibbs energies at 298.15 K with tabulated gas entropies at 1 bar.
   Give the threshold for that convention.
3. Treat a limit within 0.2 V of the threshold as inconclusive unless a second energy source agrees.
4. Name the mobile ion and the reference electrode.
5. When a hull is rebuilt with a machine-learned potential, require a sanity check of elemental and molecular
   references.

## 7. How to reproduce

```
pip install pymatgen
python window_mp.py Cl-Na:NaCl Al-Cl-Na:NaAlCl4 Na-O-S:Na2SO4 "Cl-Na-O-S:Na3SO4Cl@22" Al-Na-O:NaAl11O17
python window_mp.py --exclude=Cl3Na --exclude=Cl7Na --exclude=Cl4Fe --exclude=Al11O18 --exclude=F3Na --exclude=no-clo \
       Cl-Na:NaCl Al-Cl-Na:NaAlCl4 Na-O-S:Na2SO4 "Cl-Na-O-S:Na3SO4Cl@22" Al-Na-O:NaAl11O17
```

`mp_cache/` is the snapshot of the Materials Project data used (downloaded 2026-12-01 through OPTIMADE; Materials Project
data are CC BY 4.0). Delete it to download again.

## 8. Limits

- Only sodium systems were computed. The lithium statement in section 3 uses experimental data only.
- The exclusion list is a judgement, documented entry by entry above; a maintainer may prefer a different list. The point
  is that some list must be fixed.
- The energies of Na3SO4Cl and NaAl2OCl5 above the hull (22 and 17 meV/atom) come from our own DFT calculations, reported
  in separate dead-end submissions; the window limits barely depend on them.
