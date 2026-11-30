# Recomputing the SDG10 model significance in the digital-technology study

Table 8 prints F=2.0298 and 0.8139 for SDG9 and SDG10 respectively but reports 0.2113 for both significance values. Its three predictors and ten observations imply F degrees of freedom 3 and 6.

Recompute every Table 8 tail probability using the beta representation. For F(3,6), substitute u=√[3F/(3F+6)] into the incomplete beta integral. Check the seven printed probabilities at their precision and independently recover each F from the respective multiple R. This isolates the discrepancy to SDG10 among the significance cells.

The corrected probability stays above 0.05. This check does not recover or substitute the original regression coefficients.

Run `python3 verify.py` in this directory. The reproducible output is

```text
SDG9, SDG10 reconstructed p: 0.21129 0.53125 printed: [0.2113, 0.2113]
```

[Source 1](https://iris.unito.it/bitstream/2318/1875040/1/TiS%20Popkova%202022%20A%20theory%20of%20digital%20technology%20advancement%20to%20address%20the%20grand%20challenges%20of%20sustainable%20development.pdf) · [Source 2](https://doi.org/10.1016/j.techsoc.2021.101831)
