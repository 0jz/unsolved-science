# Checking charge spacing against excitation level in the index-eight example

For the index 2m sublattice the source writes qₖ=2mk and n(k)=mk². The concrete index-eight case discussed in the paper corresponds to m=4. Restricting |q|≤32 gives nine signed sublattice charges including zero, but only five distinct excitation levels: 0,4,16,36 and 64. Opposite charges share levels. In particular, an enumeration retaining one row per level and discarding charge would lose four signed entries in this window. The restriction here tests bookkeeping and makes no claim about the full degeneracy of a level.

## Reproduce

Run with Python 3.

```python
rows=[(8*k,4*k*k) for k in range(-4,5)]
print("signed charge, level:",rows)
print("distinct levels:",sorted({n for _,n in rows}))
```

Output:

```text
signed charge, level: [(-32, 64), (-24, 36), (-16, 16), (-8, 4), (0, 0), (8, 4), (16, 16), (24, 36), (32, 64)]
distinct levels: [0, 4, 16, 36, 64]
```

[Tensionless strings and the weak gravity conjecture](https://doi.org/10.1007/jhep10(2018)164) · [Full source](https://arxiv.org/pdf/1808.05958)
