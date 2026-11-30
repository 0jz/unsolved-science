# Abruzzo’s water-loss increase after standardizing the denominator

Table 8 of the regeneration study reports municipal water dispersion as a percentage in 2015 and 2018 for Abruzzo, Mezzogiorno, central Italy, northern Italy and Italy. Abruzzo and Mezzogiorno begin at the same printed value.

Compare (a) change in percentage points, (b) relative change in the loss rate and (c) the input volume needed to deliver a fixed volume of water. If share lost is p, input required to deliver one unit is 1/(1−p). Calculate the additional input relative to the 2015 requirement and the contrast with Mezzogiorno.

The fixed-delivery comparison is an engineering normalization. It is independent of actual changes in supply volume and does not identify an effect of urban regeneration.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Abruzzo loss pp; relative loss %; extra input % at fixed delivery: 7.7 16.08 17.34
Mezzogiorno loss pp; relative loss %; extra input % at fixed delivery: 0.0 0.0 0.0
Center loss pp; relative loss %; extra input % at fixed delivery: 0.5 1.04 0.97
North loss pp; relative loss %; extra input % at fixed delivery: 1.1 3.31 1.67
Italy loss pp; relative loss %; extra input % at fixed delivery: 0.6 1.45 1.03
```

[Source 1](https://eujournal.org/index.php/esj/article/download/15346/15304) · [Source 2](https://doi.org/10.19044/esj.2022.v18n12p15)
