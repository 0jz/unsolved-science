# Lean certificate for the finite integer-coefficient counterexample

The two coefficient vectors are \((9,20)\) and \((16,15)\). The formal model keeps every value integral by multiplying both standardized predictors and both responses by five. Its marginal predictor lists represent \(5R\) and \(3S+4T\) for independent uniform signs \(R,S,T\). The predictor pairs form the Cartesian product of the two marginal lists, with a common denominator of eight.

The Lean certificate establishes the following facts.

- The marginal sums are zero and each mean square is \(25\) before standardization. The two marginals have two and four distinct values. The joint point counts factor as the product of the marginal counts.
- Each response list is a permutation of the eight distinct integers \(-185,-95,-65,-25,25,65,95,185\). The two lists have the same multiplicity at every integer.
- An injective image of this response support cannot lie in a list of fewer than eight values. This rules out a constant or any function of either single predictor. In particular it covers arbitrary real scalar coefficients once the response values are embedded by \(k\mapsto k/5\).
- Neither coordinate order can match the two integer coefficient vectors under sign changes.

The formal scope is this finite example, including the generic support-cardinality argument. The accompanying mathematical proof develops the full real-law interpretation, the coefficient fibers and the continuous family. Lean uses only Std and the pinned 4.36.0 compiler. The adjacent check log records the repository checker’s compiler and axiom-audit result.
