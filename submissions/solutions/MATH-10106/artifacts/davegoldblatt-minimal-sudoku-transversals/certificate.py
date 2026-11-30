"""Classify the largest inclusion-minimal unique clue sets in four-by-four Sudoku

Fix a filled grid G, and make one difference mask for each other completed grid H, containing precisely the cells where G and H disagree. A clue set uniquely specifies G exactly if it meets every such mask. It is inclusion-minimal exactly if, for every retained clue, deleting that clue fails to meet at least one difference mask. This gives witnesses to the necessity of individual clues. The associated hitting-set method is established in Sudoku research. The program exhausts the 4×4 analogue with 2×2 boxes. Permuting symbols fixes the first row of the target and reduces the 288 targets to 12. Competing completions still range over all 288 grids. The resulting maximum is for this order only; it does not determine the 9×9 maximum.

Run with Python 3.10 or later.
"""

from itertools import permutations,product
from collections import Counter
rows=list(permutations(range(4)))
grids=[]
for rs in product(rows,repeat=4):
    if any(len(set(c))!=4 for c in zip(*rs)):continue
    if any(len({rs[i][j] for i in range(a,a+2) for j in range(b,b+2)})!=4 for a in (0,2) for b in (0,2)):continue
    grids.append(sum(rs,()))
assert len(grids)==288
hist=Counter()
for g in grids:
    if g[:4]!=(0,1,2,3):continue
    ambiguous=bytearray(1<<16)
    for h in grids:
        if h!=g:ambiguous[sum((x==y)<<i for i,(x,y) in enumerate(zip(g,h)))]=1
    for i in range(16):
        bit=1<<i
        for base in range(0,1<<16,2*bit):
            for s in range(base,base+bit):ambiguous[s]|=ambiguous[s|bit]
    for s,amb in enumerate(ambiguous):
        if not amb and all(ambiguous[s^(1<<i)] for i in range(16) if s>>i&1):
            hist[s.bit_count()]+=24
print("All labelled minimal unique four-by-four puzzles by clue count:",sorted(hist.items()))
assert hist and max(hist)<16
