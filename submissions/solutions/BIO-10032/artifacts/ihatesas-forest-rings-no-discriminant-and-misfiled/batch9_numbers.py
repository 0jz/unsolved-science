#!/usr/bin/env python3
"""Batch 9 numbers: lipid chirality, hemoglobin allostery, forest-ring geometry."""
import math

print("lipid divide: two enantiomeric backbones")
print("  archaea : sn-glycerol-1-phosphate (G1P), isoprenoid chains, ether links")
print("  bacteria/eukarya: sn-glycerol-3-phosphate (G3P), fatty-acyl chains, ester links")
print("  -> mirror-image backbones, two different chain chemistries, one membrane")
print("  observed in all three domains, so the split predates LECA")
print()

print("allostery: measured, not hypothetical")
for pO2, y in ((10, 0.10), (26, 0.50), (40, 0.90)):
    print(f"  Hb O2 saturation at pO2 = {pO2:2d} mmHg ~ {y:.2f} (sigmoid, Hill n ~ 2.8-3.0)")
print("  a single-site Langmuir curve cannot produce a Hill slope of 3 for a")
print("  tetramer: the cooperativity is measured, so 'neither model verified' is false")
print("  as a statement about whether cooperativity exists; what is open is a")
print("  structure->coupling predictor, not the existence of the phenomenon")
print()

print("forest rings: geometry")
for D in (20, 50, 100):
    print(f"  diameter {D:3d} m -> circumference {math.pi*D:6.1f} m, area {math.pi*(D/2)**2:8.0f} m^2")
print("  a ring is a 1-D feature (a few metres wide) enclosing a distinct interior,")
print("  so a hypothesis must predict the annulus width and the interior chemistry,")
print("  not just 'a ring appears'")
