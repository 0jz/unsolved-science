# Recovering Roman’s active sky area from the WFI detector layout

NASA lists 18 4096×4096 detectors, 0.11″ sampling and 0.281 square degrees excluding gaps. The Roman user documentation specifies a four-pixel reference border on all four edges, leaving 4088×4088 light-sensitive pixels per detector. Multiplying 18 by that active area and the square of the nominal angular scale reproduces the stated field to rounding. The 0.4°×0.8° dimensions describe its approximate envelope. This check concerns the documented Roman instrument and does not assume that each parameter is identical to every WFIRST design under discussion in the original interim study.

## Reproduce

Run with Python 3.

```python
side=4096-2*4
area=18*(side*0.11/3600)**2
print("active square degrees:",round(area,6),"envelope relative excess:",round(0.32/area-1,4))
```

Output:

```text
active square degrees: 0.28085 envelope relative excess: 0.1394
```

[The WFIRST Interim Design Reference Mission: Capabilities, Constraints, and Open Questions](https://openalex.org/W771090188) · [NASA, WFI instrument specifications](https://roman.gsfc.nasa.gov/science/WFI_technical.html) · [STScI Roman user documentation, active region](https://roman-docs.stsci.edu/roman-instruments/the-wide-field-instrument/description-of-the-wfi)
