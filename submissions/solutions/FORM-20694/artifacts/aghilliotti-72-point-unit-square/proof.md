# A 72-point proof that two colors force a unit square in four dimensions

Open Problem 6.15 asks for an easier proof of Cantwell’s dimension-four bound, with a graph-theoretic proof as one suggested direction. The proof below restricts the coloring to 72 explicitly specified points and uses a finite hypergraph calculation. This replaces the original proof’s geometric lemmas about translated triangles, dense sets of distances, and the final lattice count with one coordinate calculation and one check of two-colorability. The separate dimension-three Darling Problem 6.16 remains open. [Gasarch, Gezalyan and Parker, Open Problem 6.15](https://www.cs.umd.edu/~gasarch/open/MONOUNIT/monounit.pdf) · [Cantwell, Theorem 2.11](https://doi.org/10.1016/S0097-3165(96)80006-9)

## Exact points and squares

Let \(\varphi=(1+\sqrt5)/2\). Start with the doubled coordinate vectors
\[
(2,0,0,0),\qquad (1,1,1,1),\qquad (0,1,\varphi,\varphi-1).
\]
Take arbitrary coordinate sign choices independently. Take all coordinate permutations of the first two vectors and the even permutations of the third. Remove duplicates, retain vectors with rational first coordinate, and divide all coordinates by two. This gives 72 points on the unit sphere. The full list before the first-coordinate restriction is the standard 600-cell coordinate set. The formula alone defines the witness. Cantwell’s later result on Ramsey regular polytopes uses the 600-cell as a quaternion group in a proof that allows the ambient dimension to grow with the number of colors. [Cantwell, 2007, §§1–2](https://doi.org/10.1016/j.jcta.2006.08.001)

The verifier represents \(a+b\varphi\) by \((a,b)\). The identity \(\varphi^2=\varphi+1\) makes each squared coordinate difference an integer pair. Four distinct doubled points form a square of actual side length one whenever their diagonal pairs have the same midpoint and squared length eight and all four sides have squared length four. Every square of the required size has these properties. The same midpoint gives a parallelogram and equal diagonals give right angles. Grouping the length-eight diagonal candidates by their endpoint sums and testing the four sides produces exactly 480 square hyperedges.

## The finite coloring argument

For each square use two clauses requiring it to contain a point of each color. A clause under a partial coloring is already satisfied if one of its vertices has its required color. Otherwise, vertices assigned the other color are removed from the clause. An empty clause rules out the partial coloring and a clause with one remaining vertex forces that vertex’s color.

The two colors can be exchanged, so the first vertex can be assigned the first color at the root. At each subsequent node, apply all forced assignments. If an empty clause is found, the branch fails. If clauses remain and none force a color, choose an unassigned vertex and explore both colors. This covers every coloring consistent with the root assignment by induction on the number of unassigned vertices. Scores based on the unfilled clauses determine the branching order and have no effect on completeness. Every branch terminates because a new vertex is assigned before each recursive call.

The exhaustive search visits 12,211 nodes including the root. Every branch ends in a contradiction. Hence every two-coloring of the 72 points has a monochromatic square of side one. Restricting an arbitrary coloring of \(\mathbb R^4\) to these points proves \(d(2)\le4\).

## Reproduction

Run `python3 verify.py` in this directory. The verifier uses integer operations and the Python standard library. It generates the points and searches the colorings directly, without a SAT solver or a stored proof trace. The expected output is

```
72 vertices, 480 unit squares
No nonmonochromatic 2-coloring (12211 branches including the root).
```
