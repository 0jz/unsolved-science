# A three-colour test distinguishes two embeddings of the same cycle

The molecular-topology article uses a plain macrocycle as the unknot and the trefoil as the simplest nontrivial prime knot. For Fox three-colouring, assign each diagram arc a value in {0,1,2}. At a crossing the under-arc colours sum to twice the over-arc colour modulo three. An unknot with no crossings has one arc and three choices. In the usual three-crossing trefoil diagram each arc appears once as the over-arc. The three equations reduce to x+y+z=0 modulo three, giving nine solutions. Six use three distinct colours. Both structures can carry a single cycle of identically connected vertices after subdivision. The test concerns topology of the strand, independently of chemistry or tightness.

## Reproduce

Run with Python 3.

```python
from itertools import product
sol=[(x,y,z) for x,y,z in product(range(3),repeat=3) if (y+z-2*x)%3==(x+z-2*y)%3==(x+y-2*z)%3==0]
print("unknot:",3,"trefoil:",len(sol),"nonconstant trefoil:",sum(len(set(a))>1 for a in sol))
```

Output:

```text
unknot: 3 trefoil: 9 nonconstant trefoil: 6
```

[Open questions in functional molecular topology](https://doi.org/10.1038/s42004-020-00433-7) · [Full source](https://www.nature.com/articles/s42004-020-00433-7.pdf)
