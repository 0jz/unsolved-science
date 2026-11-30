# Net mass balance can hide an exchange across virtual boundaries

The authors describe mesoscopic domains that are disconnected despite a connected macroscopic domain. Take two disjoint orientation intervals I₁ and I₂ at a fixed spatial point. Integrating ∂ₜf+∂θj=0 on [a,b] gives dM/dt=j(a)−j(b). In a constructed test let the rightward flux leaving I₁ and entering I₂ equal one, with zero flux elsewhere. The component rates are −1 and +1 and the total rate is zero. Sealing both components instead gives rates zero and zero with the same total. The chosen transfer is legitimate only if a model explicitly connects the endpoints. Normalization of f alone cannot identify that physical choice.

## Reproduce

Run with Python 3.

```python
for name,fluxes in [("sealed",[(0,0),(0,0)]),("linked",[(0,1),(1,0)])]:
    rates=[left-right for left,right in fluxes]
    print(name,"component mass rates:",rates,"total:",sum(rates))
```

Output:

```text
sealed component mass rates: [0, 0] total: 0
linked component mass rates: [-1, 1] total: 0
```

[Comments on mesoscopic continuum physics: evolution equation for the distribution function and open questions; pp. 71–74](https://doi.org/10.3176/proc.2012.1.10) · [Full source](https://kirj.ee/public/proceedings_pdf/2012/issue_1/Proc-2012-1-71-74.pdf)
