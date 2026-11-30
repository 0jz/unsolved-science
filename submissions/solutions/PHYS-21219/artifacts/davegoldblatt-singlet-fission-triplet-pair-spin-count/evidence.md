# Counting spin states and excitation yields in singlet fission

Johnson’s discussion distinguishes a correlated triplet pair from the free triplets that ultimately contribute to the measured yield. Coupling two spin-one objects permits total spin 0, 1 and 2. Their multiplicities 2S+1 sum to 1+3+5=9, which agrees with the nine uncoupled basis states. A prepared singlet pair and a nine-state statistical mixture have the same available Hilbert space and very different singlet populations.

If an absorbed photon initiates at most one successful fission event and each such event yields two counted triplets, a triplet quantum yield of 200% corresponds to fission probability one. Losses or incomplete pair separation break that inference. Neither a count of accessible spin sublevels nor a percentage without its numerator resolves the yield.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction
multiplicities = [2*s+1 for s in (0,1,2)]
print("spin sublevels:",multiplicities,"total:",sum(multiplicities))
print("singlet weight for equal sublevel populations:",Fraction(1,sum(multiplicities)))
print("ideal event fraction for triplet yield 2:",Fraction(2,2))
```

Output:

```text
spin sublevels: [1, 3, 5] total: 9
singlet weight for equal sublevel populations: 1/9
ideal event fraction for triplet yield 2: 1
```

[Open questions on the photophysics of ultrafast singlet fission](https://doi.org/10.1038/s42004-021-00527-w) · [Full paper](https://www.nature.com/articles/s42004-021-00527-w.pdf)
