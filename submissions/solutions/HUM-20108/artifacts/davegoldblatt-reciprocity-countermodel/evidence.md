# Which reciprocity condition does the analysis of love require?

On p. 194 Peng introduces love as a two-place relation between distinct people and explains the chosen directionality by saying that one person’s loving another does not imply its converse. Let A love B, B love A, and A love C, with C not loving A. The pair involving C witnesses the failure of symmetry. The A–B pair witnesses the failure of strict asymmetry. The same finite relation satisfies both conditions at once.

This example isolates the author’s explanation before later claims about actions, feelings and definitions enter the argument. It gives a concrete test for translations into formal logic and leaves Peng’s substantive theory of love open.

## Reproduce

Run with Python 3.

```python
love={("A","B"),("B","A"),("A","C")}
print("symmetric:",all((b,a) in love for a,b in love))
print("strictly asymmetric:",all((b,a) not in love for a,b in love))
print("one-way pairs:",sorted((a,b) for a,b in love if (b,a) not in love))
```

Output:

```text
symmetric: False
strictly asymmetric: False
one-way pairs: [('A', 'C')]
```

[An Analysis of “Love”—Based on Moore’s Open Question Argument](https://doi.org/10.12677/ap.2024.141027) · [Peng, original Chinese text, section 2, p. 194](https://pdf.hanspub.org/AP20240100000_99347309.pdf)
