# A dimensionless check of the moving-server waiting-time gain

The paper’s example following Table 2 gives the critical point by c³+3cb²−b³=0, then prints a relative-gain expression and constant 0.35, while the next paragraph describes a gain around 3.5%.

For x=c/b the positive critical point satisfies x³+3x=1. The printed gain reduces to (x²−2x³)/(1+x²)=x³: multiply through and use x²(1−3x−x³)=0. Since the cubic is strictly increasing for x≥0, bisection gives a rigorous tight interval for the implied percentage.

This evaluates the displayed equations. It does not replace the paper’s simulation or establish the expression for other inter-service distributions.

Run `python3 verify.py` in this directory. The reproducible output is

```text
c/b bracket: 0.3221853546260851 0.322185354626086
Relative gain percent: 3.3443936 to 3.3443936
```

[Source 1](http://dx.doi.org/10.56831/psen-05-161) · [Source 2](https://doi.org/10.56831/psen-05-161)
