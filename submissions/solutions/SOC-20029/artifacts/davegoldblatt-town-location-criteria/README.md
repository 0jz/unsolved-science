# Separating two conjectures in the four-town amusement-park exercise

The source deliberately leaves location criteria open. Table 2 records both perpendicular-bisector constructions and a proposed minimum-total-distance criterion. They coincide for a rectangle, a prominent case in the classroom solutions.

Use the convex town locations (0,0),(4,0),(3,2),(0,2). The perpendicular bisectors for the first, second and fourth towns meet at (2,1), which fails the distance test for the third. The two diagonals intersect at (12/7,8/7). The triangle inequality on each opposite-town pair proves that their intersection minimizes total distance. A second fixture shows a nonrectangular set can nevertheless have an equidistant location.

Both are mathematical test cases for interpreting the classroom conjectures. They supply no estimate of the frequency of any student misconception.

Run `python3 verify.py` in this directory. The reproducible output is

```text
First fixture squared distances at bisector candidate: [5, 5, 2, 5]
Distance minimizer: 12/7 8/7 ; second fixture common radius: 5
```

[Source 1](https://tidsskrift.dk/NOMAD/article/download/148503/191445) · [Source 2](https://doi.org/10.7146/nomad.v18i2.148503)
