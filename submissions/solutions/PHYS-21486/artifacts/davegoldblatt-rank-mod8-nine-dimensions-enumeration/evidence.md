# Enumerating rank restrictions in seven, eight and nine dimensions

Montero and Vafa state the rank ceiling r≤26−d and derive r≡1 mod 8 for d=9, r≡2 mod 8 for d=8, and odd r for d=7. Direct enumeration from zero reproduces the three-element sets in the first two dimensions. The paper reports that these match the observed compactification ranks there. The arithmetic alone leaves ten candidate ranks in seven dimensions.

This cross-check uses the written conditions and does not depend on extracting shaded cells from Tables 1 and 3. It counts rank values; it cannot distinguish gauge algebras sharing a rank, their global forms or the number of constructions.

## Reproduce

Run with Python 3.

```python
for dimension, modulus, residue in [(9,8,1),(8,8,2),(7,2,1)]:
    ranks=[r for r in range(27-dimension) if r%modulus==residue]
    print(dimension, len(ranks), ranks)
```

Output:

```text
9 3 [1, 9, 17]
8 3 [2, 10, 18]
7 10 [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]
```

[Cobordism conjecture, anomalies, and the String Lamppost Principle](https://doi.org/10.1007/jhep01(2021)063) · [Full paper](https://arxiv.org/pdf/2008.11729)
