# How different neighbourhood radii change a wind-acceptance comparison

Ruddat’s review contrasts studies asking about a project within 10 km with studies sampling communities near particular developments, including Sheffield cases within 1.5 km. A geometric control takes concentric circular regions around one site. The larger contains (10/1.5)²≈44.4 times the area of the smaller. This is not a 44-fold estimate of population or exposure: settlement, topography and project visibility vary. It quantifies how much opportunity for different respondent composition the two distance conventions create before any change in attitude is inferred.

## Reproduce

Run with Python 3.

```python
print("ratio of circular areas:",round((10/1.5)**2,3))
```

Output:

```text
ratio of circular areas: 44.444
```

[Public acceptance of wind energy – concepts, empirical drivers and some open questions](https://doi.org/10.5194/wes-7-1679-2022) · [Full source](https://wes.copernicus.org/articles/7/1679/2022/wes-7-1679-2022.pdf)
