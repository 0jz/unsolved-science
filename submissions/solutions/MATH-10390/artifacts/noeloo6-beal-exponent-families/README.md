# Two infinite families of Beal exponents

For any nonzero integers $A,B,C$, the equation $A^x+B^y=C^z$ is impossible throughout either of the following families of exponents.

| Exponents | Classical obstruction |
| --- | --- |
| $3\mid x$, $3\mid y$, $3\mid z$ | A sum of two nonzero cubes cannot be a nonzero cube. |
| $4\mid x$, $4\mid y$, $2\mid z$ | A sum of two nonzero fourth powers cannot be a square. |

The exponents can vary independently within each row. Restricting to $x,y,z>2$ gives two infinite families for Unsolved Science milestone MATH-10390.M2. For example, $(4,8,6)$ is in the second family even though the exponents have greatest common divisor 2. [Milestone list](https://github.com/Okidoki9903/unsolved-science/blob/main/web/data/milestones.json) · [Beal conjecture](https://www.ams.org/profession/prizes-awards/ams-supported/beal-prize)

## Proof

Write $(x,y,z)=(3i,3j,3k)$ in the first case. A solution would express $(A^i)^3+(B^j)^3=(C^k)^3$, contradicting Fermat's theorem for exponent three. In the second case put $(x,y,z)=(4i,4j,2k)$. Then $(A^i)^4+(B^j)^4=(C^k)^2$, contradicting Fermat's fourth-power descent theorem. Taking powers preserves nonzero integer bases in both arguments. No coprimality hypothesis is necessary.

The union occupies 116 of the $12^3$ residue triples modulo 12. Each coordinate has four choices modulo 12 in the first row. The second row has $3\cdot3\cdot6$ triples. The overlap has $1\cdot1\cdot2$. Thus the asymptotic fraction of ordered exponent triples covered in equal growing boxes is $29/432$. Exponent triples outside that union remain outside this result.

## Verification and attribution

The Lean declaration `BealFamilies.no_solution` proves the quantified statement above. It instantiates Mathlib's existing `fermatLastTheoremThree` and `not_fermat_42`. The classical theorems and their Mathlib proofs are prior work. This contribution packages their mixed-exponent consequence as a machine-checked milestone. [Lean proof](BealFamilies.lean) · [Mathlib cubic theorem](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/FLT/Three.lean) · [Mathlib fourth-power descent](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/FLT/Four.lean)
