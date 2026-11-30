# An 8×8×8 residual tensor for repairing 4×4 rank 48 over the integers

The canonical rational rank-48 scheme for 4×4 matrix multiplication already has 32 summands with integer factors. Retaining those terms reduces the remaining search to finding 16 integral rank-one summands for an explicit ternary tensor with 56 nonzero entries in an 8×8×8 array. The reduction uses integer embeddings and retractions. [Canonical rank-48 source, §2.2](https://arxiv.org/html/2609.12027v2#S2.SS2)

## Exact reduction

Let $T$ be the 4×4 matrix multiplication tensor in the Unsolved output convention, and let $S$ be the sum of the 32 canonical summands with integer factors. The data specify a ternary tensor $F$ of format 8×8×8 and three integer maps $E_i$ of size 16×8, each with a left inverse $P_i$ of size 8×16. The checker verifies

$$
T - S=(E_1\otimes E_2\otimes E_3)F,\qquad P_i E_i=I_8.
$$

Thus $F=(P_1\otimes P_2\otimes P_3)(T-S)$. Both maps carry a rank-one tensor to a rank-one tensor or zero, so $F$ and $T-S$ have the same tensor rank over any commutative ring. In particular, a decomposition of $F$ into at most 16 integral terms gives a 4×4 algorithm with at most 48 multiplications, retaining the 32 specified summands. This describes a particular fixed partial decomposition.

The embeddings were obtained by selecting eight linearly independent coordinate slices for each factor and expressing the other slices in that basis. Integral elementary row operations reduced the resulting dense core to the supplied ternary one. The certificate verifies the final maps and equality, so reproducing the basis search is unnecessary. All indices are zero-based.

## Reproduction

Run `python verify_reduction.py /path/to/canonical-source`, where the directory contains the three `4x4x4_48_canonical_{L,R,P}.sms` files at the pinned PLinOpt revision. It checks source digests, all 4,096 coefficients and the three left-inverse identities using only the Python standard library. [Pinned canonical data](https://github.com/jgdumas/plinopt/tree/a539243938203fd1d2104a820930e8902df4aad7/data)

The included 17-term integer certificate was found by flips modulo two followed by Hensel lifting. It yields an exact 49-term product with the 32 canonical terms unchanged. Its term 33 has a left factor of matrix rank three (the leading 3×3 minor is 6 and the first and fourth rows agree). Strassen squared has only ranks 1, 2 and 4 among its factor matrices, so the two schemes lie in different de Groote orbits. The 49-term construction matches the integral record on multiplication count. The 16-term integral residual target remains open in this work.

Given a JSON list of at most 17 summands, each a triple of integer vectors of length 8, use the following to verify it and export a candidate for the official verifier.

~~~sh
python verify_reduction.py /path/to/canonical-source \
  --candidate integer17.json --payload matmul4x4.json
~~~
