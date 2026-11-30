# Does solvent permittivity order the observed polymer solubilities?

The review recalls a prediction that larger solvent permittivity gives a larger charge fraction and infers that high permittivity should favour dissolution, then presents a binary solubility table for ten poly(ionic liquid)s in four solvents of stated permittivity, with all ten insoluble in water. The benchmark asks whether that table follows the stated ordering. The transcription can be checked against the review's own examples: acetone dissolves the butyl but not the ethyl tetrafluoroborate polymer, and methanol dissolves the ethyl triflate but not the ethyl tetrafluoroborate polymer.

The defensible inference is narrow. The table shows no increase of solubility with permittivity, and nine of the ten polymers dissolve in at least one organic solvent while being insoluble in water, the highest-permittivity medium. Four or five solvents cannot establish a decreasing trend, and the result is weak once the water row is set aside. Solubility is binary at unstated concentration and temperature, the ionic-liquid column has no permittivity and is excluded, and the anion differences are counts only, consistent with the source's statement that ion-specific effects are present.

## Reproduce

Run with Python 3.

```python
from itertools import permutations, combinations

eps = [32, 22, 8, 6]  # methanol, acetone, tetrahydrofuran, ethyl acetate (review Table 1)
anions = ['BF4', 'PF6', 'TfO', 'TFSI', 'PFSI']
tab = {'PC2': ['----', '-+--', '++--', '-++-', '++++'],
       'PC4': ['-+--', '-+++', '++++', '-+++', '--++']}
# glyph recovery checked against the two examples in the review's prose
assert tab['PC2'][0][1] == '-' and tab['PC4'][0][1] == '+'  # acetone: PC2-BF4 no, PC4-BF4 yes
assert tab['PC2'][2][0] == '+' and tab['PC2'][0][0] == '-'  # methanol: PC2-TfO yes, PC2-BF4 no
rows = [r for c in tab for r in tab[c]]
counts = [sum(r[j] == '+' for r in rows) for j in range(4)]
print('soluble of 10 (methanol, acetone, THF, ethyl acetate):', counts)

def rho(x, y):
    rk = lambda v: [sorted(v).index(a) + 1 for a in v]
    n = len(x)
    d2 = sum((a - b) ** 2 for a, b in zip(rk(x), rk(y)))
    return 1 - 6 * d2 / (n * (n * n - 1))

def tail(x, y):
    o = rho(x, y)
    P = list(permutations(y))
    return sum(rho(x, p) <= o + 1e-12 for p in P), len(P)

for label, e, c in (('with caption water row (eps 80, 0 soluble)', [80] + eps, [0] + counts),
                    ('four tabulated solvents only', eps, counts)):
    k, n = tail(e, c)
    print('%s: spearman_rho = %.2f ; permutations with rho <= observed = %d of %d' % (label, rho(e, c), k, n))

inv = con = 0
for r in rows:
    for i, j in combinations(range(4), 2):  # solvent i has the higher eps_r
        inv += r[i] == '-' and r[j] == '+'
        con += r[i] == '+' and r[j] == '-'
print('within-PIL solvent pairs: soluble only at lower eps_r = %d ; only at higher eps_r = %d' % (inv, con))
print('including water (all insoluble): only at lower eps_r = %d ; only at higher eps_r = %d' % (inv + sum(counts), con))
for i, a in enumerate(anions):
    print('anion %s: soluble in %d of 8 cation-solvent cells' % (a, sum(tab[c][i].count('+') for c in tab)))
```

Output:

```text
soluble of 10 (methanol, acetone, THF, ethyl acetate): [3, 8, 6, 5]
with caption water row (eps 80, 0 soluble): spearman_rho = -0.60 ; permutations with rho <= observed = 21 of 120
four tabulated solvents only: spearman_rho = -0.20 ; permutations with rho <= observed = 11 of 24
within-PIL solvent pairs: soluble only at lower eps_r = 14 ; only at higher eps_r = 10
including water (all insoluble): only at lower eps_r = 36 ; only at higher eps_r = 10
anion BF4: soluble in 1 of 8 cation-solvent cells
anion PF6: soluble in 4 of 8 cation-solvent cells
anion TfO: soluble in 6 of 8 cation-solvent cells
anion TFSI: soluble in 5 of 8 cation-solvent cells
anion PFSI: soluble in 6 of 8 cation-solvent cells
```

[Dilute polyelectrolyte solutions: recent progress and open questions](https://doi.org/10.1039/d3sm00468f) · [Accessible full text](https://oist.repo.nii.ac.jp/record/2000512/files/G%20Lopez-2024-Dilute%20polyelectrolyte%20solutions_.pdf)
