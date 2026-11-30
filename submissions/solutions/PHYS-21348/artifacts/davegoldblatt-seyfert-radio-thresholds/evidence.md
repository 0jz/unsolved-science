# Keeping radio-loud and very radio-loud Seyfert fractions on the same denominator

D’Ammando and colleagues describe the optical NLSy1 selection, radio-quiet objects with R<10 and the rarer R>100 tail. Their review gives approximate overall fractions below 7% for radio-loud objects and 2.5% for the high-R tail. With common complete optical selection and treating 2.5% as its central value, P(R>100 | radio loud) is about 0.025/P(radio loud), so a denominator of 0.07 yields roughly 0.357. The use of an approximate numerator prevents interpreting that as a precision lower confidence bound. The five reported gamma-ray sources are a discovery count.

## Reproduce

Run with Python 3.

```python
print("conditional fraction at illustrative upper parent rate:",round(0.025/0.07,4))
```

Output:

```text
conditional fraction at illustrative upper parent rate: 0.3571
```

[Gamma-ray emitting narrow-line Seyfert 1 galaxies. New discoveries and open questions](https://doi.org/10.1017/s1743921314003561) · [Full source](https://arxiv.org/pdf/1312.5049)
