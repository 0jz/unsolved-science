# Two nondegenerate charge-space directions can occupy three coordinate axes

The paper describes BPS charge-to-mass loci with two nondegenerate directions even when the compactification has more gauge fields. A three-coordinate model ellipse can be parameterized by u cos θ + v sin θ with u=(1,1,0) and v=(1,−1,2). Both independent semiaxes are perpendicular to w=(1,−1,−1). The projection onto each coordinate varies with θ, yet w is exactly null throughout. These synthetic axes illustrate a basis issue in the theorem. They are not the principal radii of any particular compactification.

## Reproduce

Run with Python 3.

```python
u=(1,1,0); v=(1,-1,2); w=(1,-1,-1)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
print("axis inner product:",dot(u,v),"null tests:",dot(u,w),dot(v,w))
print("squared coordinate amplitudes:",[x*x+y*y for x,y in zip(u,v)])
```

Output:

```text
axis inner product: 0 null tests: 0 0
squared coordinate amplitudes: [2, 2, 4]
```

[Merging the weak gravity and distance conjectures using BPS extremal black holes](https://doi.org/10.1007/jhep01(2021)176) · [Full source](https://arxiv.org/pdf/2004.10768)
