# A flux-rope test of southward-field timing and axial polarity in CME forecasts

Set B0 = 20 nT and alpha R = 2.40482556. Sample 191 positions from −0.95R to +0.95R at impact parameter z = +0.30R, with +z northward and x increasing in time. Case A has positive handedness and axis +y. Case B has negative handedness and axis −y. A and B agree in Bx and Bz at all 191 positions and have opposite By. Case C has negative handedness and axis +y. A and C have opposite Bz signs at all 190 off-center positions. A reaches −10.77 nT at +0.76R, and C reaches −10.77 nT at −0.76R. Their minima occur 1.52R apart along the track. A central crossing gives a peak southward magnitude of 11.64 nT at x ≈ 0.766R in case A.

## Acceptance rule

Evaluate southward-field onset, duration, and minimum Bz against the same observed events, in a declared geocentric frame and over a common event window. Declare the southward threshold and timing tolerance before scoring. When an explanation attributes the field to flux-rope geometry and helicity, report the predicted directed axis and handedness with their uncertainties and evaluate them against a full-vector reconstruction. For the stated ±y geometry and a crossing through both halves of the rope, the interior By sign gives the axial polarity and the Bz sign order gives the product of axial polarity and handedness. Evaluate a hemispheric handedness prior across events with independently identified source hemispheres.

Run `python3 check.py` to reproduce the numerical example.

[Magnetic Helicity in Sigmoids, Coronal Mass Ejections and Magnetic Clouds](https://doi.org/10.1017/s1539299600015203)
