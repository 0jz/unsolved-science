# The groundwater share of a GRACE total-storage loss

The GRACE study estimates total water storage from the gravity observations and uses other information to isolate groundwater. Subtracting the reported volume changes leaves 10.6 km³ on the central estimates. Treating the entire 30.9 km³ as groundwater would exceed the paper’s groundwater estimate by about 52.2% relative to that estimate. The fraction refers specifically to the study’s 78-month, basin-wide water balance and Central Valley attribution. It is not a constant conversion factor for another aquifer or time period. Correlations among the storage components would be needed to quantify uncertainty in the quotient.

## Reproduce

Run with Python 3.

```python
total=30.9;ground=20.3
print("groundwater fraction:",round(ground/total,4),"residual km3:",round(total-ground,1),"relative overstatement:",round(total/ground-1,4))
```

Output:

```text
groundwater fraction: 0.657 residual km3: 10.6 relative overstatement: 0.5222
```

[Quantitative and qualitative assessment of groundwater resources: standard methods, new developments and open problems - IX Forum Italiano di Scienze della Terra, Pisa 16-18 Settembre 2013](https://openalex.org/W2555588065) · [Famiglietti et al., GRACE and Central Valley water balance](https://doi.org/10.1029/2010GL046442)
