# Fewer crossings with certified halving counts

For a general-position set \(P\) of even size \(n\), \(c(P)\) counts proper crossings between pairs of edges of the straight-line complete graph, and \(h(P)\) counts lines through two points that leave \((n-2)/2\) of the other points on each side.

| Points | Crossings \(c(P)\) | Halving lines \(h(P)\) | Previous checked public crossing count | Halving lines of that comparator |
| ---: | ---: | ---: | ---: | ---: |
| 72 | 380,901 | 223 | 380,902 | 219 |
| 84 | 717,249 | 273 | 717,253 | 269 |
| 96 | 1,238,528 | 323 | 1,238,544 | 316 |

The 84-point witness improves both counts of the earlier contribution's crossing witness, which had 717,251 crossings and 271 halving lines. The new 96-point witness attains the earlier halving count of 323 with 3,950 fewer crossings. Two 72-point witnesses now attain 223 halving lines and 380,901 crossings simultaneously. They preserve the earlier crossing count while adding three halving lines, and preserve the earlier halving count while removing 431 crossing pairs. [Earlier contribution](https://github.com/aghilliotti/unsolved-science/blob/561f080071e54de470b4581302ad8d375c6f0a35/submissions/solutions/MATH-10169/aghilliotti-halving-line-thresholds.json)

The audited public comparisons use the 72- and 84-point crossing constructions in `rcn-records` at commit `c711665081d6cb320af57da2b2bb9d769f5c05e3` and Özdemir's 96-point construction. Özdemir's version 2 archive also has a 72-point construction with 220 halving lines and 380,907 crossings. The new 72-, 84- and 96-point witnesses improve the October 2026 paper's planar halving lower bounds of 216, 266 and 315, respectively. [Pinned crossing data](https://github.com/rhyschappell/rcn-records/tree/c711665081d6cb320af57da2b2bb9d769f5c05e3/records) · [Özdemir v3](https://doi.org/10.5281/zenodo.23677013) · [Özdemir v2](https://doi.org/10.5281/zenodo.23673452) · [October 2026 planar halving paper](https://doi.org/10.3390/axioms15100771)

## Consequence for the finite thresholds

All three finite joint-feasibility tests now have exact witnesses.

| Points | Crossing upper threshold | Halving lower threshold | Joint witness crossings | Joint witness halving lines |
| ---: | ---: | ---: | ---: | ---: |
| 72 | 380,901 | 223 | 380,901 | 223 |
| 84 | 717,251 | 272 | 717,249 | 273 |
| 96 | 1,238,544 | 323 | 1,238,528 | 323 |

The earlier evidence posed crossing and halving thresholds whose joint infeasibility would suffice to refute the conjecture. The integer point sets show that the three stated pairs are feasible. The global conjecture asks whether every crossing-minimizing configuration maximizes halving lines. The witnesses leave that question open. [Initial threshold evidence](https://github.com/aghilliotti/unsolved-science/blob/561f080071e54de470b4581302ad8d375c6f0a35/submissions/solutions/MATH-10169/aghilliotti-halving-line-thresholds.json) · [Previously posed 72-point test](https://github.com/aghilliotti/unsolved-science/blob/0cbbf4e457aa87d2333a1e20c382208157c0abe9/submissions/solutions/MATH-10169/aghilliotti-crossing-halving-witnesses.json)

## Verification

Run `python3 verify.py` in this directory with Python 3.10 or later. The determinant algorithm checks general position, counts both sides of every pair, and obtains the crossing count from the half-plane counts. A separate rational sweep of dual lines verifies the halving count. A direct exact segment-intersection test on all four-point subsets verifies the crossing count independently. Witness digests are in `witness-sha256.txt`.

The C++17 search samples lines through a moving point and considers open intervals between intersections with lines through two fixed points. The ranking is crossing count plus a penalty for any deficit below the halving threshold. Floating-point arithmetic proposes interval midpoints. The proposal is rounded to an integer grid and the point move is evaluated with integer determinants. The incumbent always meets the specified halving threshold. Simulated annealing accepts some worse intermediate scores.

Compile `search.cpp` with `g++ -std=c++17 -O3 -Wall -Wextra search.cpp -o search`. Download the pinned 72-point `rcn-records` and 96-point Özdemir v3 coordinate files and remove the first line containing the size. The 84-point seed is the previous contribution's original 717,251-crossing witness. Özdemir's v3 coordinate data are licensed CC BY 4.0 and the included 96-point witness is a modified descendant of that 96-point configuration. Its input file `pointsets/n096.asc` has SHA-256 `45d43e0c71682b9d112ecde189bc175f2f2dd02f651d91ae7d9190b9f68560e3`. [84-point seed](https://github.com/aghilliotti/unsolved-science/blob/561f080071e54de470b4581302ad8d375c6f0a35/submissions/solutions/MATH-10169/artifacts/aghilliotti-halving-line-thresholds/n84_H271_C717251.txt) · [Özdemir v3 data and license](https://doi.org/10.5281/zenodo.23677013)

```text
./search SEED72 earlier72.txt 722 260000 219 10 4.0 exact
./search SEED84 first84.txt 841 100000 271 12 1.0 rounded
./search first84.txt out84.txt 845 430000 271 6 5.0 exact
./search SEED96 first96.txt 961 50000 316 12 1.5 rounded
./search first96.txt out96.txt 962 200000 318 15 3.2 exact
```

The `exact` scaling mode expands the seed by positive integer factors along the two axes. The `rounded` mode maps the input to a fixed integer grid and can alter its order type. The 96-point seed in that mode starts at a different verified order type from the published input. The included witnesses are verified directly at their final integer coordinates. Compiler and standard-library choices can affect the search trajectory.


To reproduce the two stronger 72-point witnesses, use the pinned earlier 72-point configuration with 223 halving lines and 381,332 crossings as `start72.txt`. The patch variant can move two to five nearby points together and scores the resulting order type exactly. [Pinned 72-point seed](https://github.com/aghilliotti/unsolved-science/blob/561f080071e54de470b4581302ad8d375c6f0a35/submissions/solutions/MATH-10169/artifacts/aghilliotti-halving-line-thresholds/n72_H223.txt)

```bash
g++ -std=c++17 -O3 -Wall -Wextra patch_search.cpp -o patch_search
./search start72.txt 925.txt 7203 177914 223 16 4.0 exact
./search 925.txt 915.txt 7205 663317 223 14 16.0 exact
./patch_search 915.txt 904.txt 7211 64036 223 16 15.0 exact
./patch_search 904.txt patch72.txt 7213 1855 223 11 9.0 exact
./search 904.txt sweep72.txt 7209 26927 223 10 4.0 exact
```
