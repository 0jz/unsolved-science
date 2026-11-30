# Comparing neutral and ionic PAH linewidths at a fixed wavelength

Salama and colleagues summarize vibronic widths measured for cold, free molecules and ions and compare them with astronomical diffuse interstellar bands. To translate the quoted ranges, take an illustrative centre at 600 nm and place half of each wavenumber width on each side of its centre. Inverting the two wavenumbers to wavelengths gives the span. At this wavelength the broadest neutral example remains about 2.5 times narrower than the narrowest ionic example from the stated intervals. The intervals are typical laboratory ranges and supply no universal cut between charged and neutral species.

## Reproduce

Run with Python 3.

```python
centre=1e7/600
for width in (2,10,25,145):
    lo=1e7/(centre+width/2)
    hi=1e7/(centre-width/2)
    print(width,"inverse cm:",round(hi-lo,4),"nm")
```

Output:

```text
2 inverse cm: 0.072 nm
10 inverse cm: 0.36 nm
25 inverse cm: 0.9 nm
145 inverse cm: 5.2201 nm
```

[A Critical Review of PAHs as DIB Carriers - Progress and Open Questions](https://doi.org/10.1017/s174392131301613x) · [Full source](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6792E72873B8B3BAAD305FBC27D14F66/S174392131301613Xa.pdf/div-class-title-a-critical-review-of-pahs-as-dib-carriers-progress-and-open-questions-div.pdf)
