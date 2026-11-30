#!/usr/bin/env python3
"""CHEM-10039: why 'predict the structure from the sequence' and 'design a
sequence for a structure' are no longer the same question, in numbers."""
import math

print("sequence space vs structure space")
for L in (50, 100, 200, 300):
    print(f"  L = {L:3d} residues: 20^{L} = 10^{L*math.log10(20):.1f} sequences")
print()
print("The number of distinct folds is ~10^3-10^4 (SCOP/CATH superfamilies),")
print("so the map sequence -> structure is astronomically many-to-one: finding")
print("a structure is a search over a tiny target set, while designing a")
print("sequence for a target means hitting a specific preimage, a different")
print("and much less constrained problem.")
print()
# design acceptance rate illustration: how many sequences share a fold?
for L in (100,):
    n_seq = 20 ** L
    print(f"  L=100: {n_seq:.2e} sequences for ~1e4 folds "
          f"-> ~{n_seq/1e4:.2e} sequences per fold")
print()
print("So 'is folding predictable' (structure prediction) and 'can a sequence")
print("be designed for a fold' (inverse folding) have different difficulty")
print("and different benchmarks; the entry asks both in one sentence.")
