# Robust coexistence of attracting fixed points for strictly non-Volterra operators

Problem 11 of [Ganikhodzhaev and Rozikov](https://arxiv.org/abs/0902.4207) asks whether their three-type theorem extends to higher dimensions. [Submission #660 by unbowedgod](https://github.com/Okidoki9903/unsolved-science/pull/660) already disproved uniqueness with six types and an entire fixed segment, including interior points. [Jamilov, Ladra and Mukhitdinov](https://doi.org/10.1007/s12346-016-0209-9) studied an equiprobable family. Here a nine-type tensor has **two isolated, locally attracting interior equilibria simultaneously**, with positive probability for every admissible child. Both attractors persist under arbitrary sufficiently small admissible coefficient perturbations. This strengthens the dynamical conclusion and does not improve the six-type dimension.

### Construction and complete fixed-point count

Use three blocks A, B, C of three types each. The preferred child block for AA, BB, AB, AC and BC is respectively A, B, C, A and B. For CC split equally between A and B. With probability e replace this choice with a uniformly selected block. Within the chosen block distribute probability uniformly among types different from both parents. For 0<e≤1 this defines a symmetric stochastic tensor with precisely the mandatory zero entries. Write a,b,c for the block masses, d=a−b and h=1−e. Summing the quadratic update over blocks gives

    c' = h[(1−c)²−d²]/2 + e/3,     d' = h(1+c)d.

Indeed the unmixed A and B masses are a²+2ac+c²/2 and b²+2bc+c²/2. Blockwise uniform distributions stay blockwise uniform by permutation symmetry.

At a fixed point equality holds within each block. For two types i,j in one block with x_i>x_j, pair each parent configuration with the configuration obtained by exchanging i and j. Pairs containing neither or both give equal child probabilities for i and j. A pair containing i only forbids child i, and its exchanged pair forbids child j. The former parent mass is at least the latter, including for repeated parents. The two conditional probabilities for the allowed counterpart agree by symmetry. Thus the updated coordinate i is at most coordinate j, excluding a fixed point with unequal coordinates.

For d=0 the equation for c has a unique zero in (0,1), since c'−c decreases strictly and changes sign. For d≠0 one needs c=e/h and

    h²d² = P(e) = 1−16e/3+10e²/3.

The zero of P in [0,1] is E=(8−√34)/10. For 0<e<E one has c<1 and 0<d²<(1−c)² since c>e/3. Both signs therefore give interior states. For E≤e<1 there is no nonzero branch. At e=1 the macro update is constant. The exact number is three below E and one at and above E.

### Stability and perturbations

At a nonsymmetric equilibrium the derivative in coordinates (c,d) has rows (−h(1−c),−hd) and (hd,1). Its trace is 2e and determinant is −10e(1−e)/3. Its two roots are real and of opposite sign. The characteristic polynomial at 1 is P(e)>0 and at −1 is 1−4e/3+10e²/3>0. Both roots therefore lie strictly inside the unit disk for 0<e<E.

For completeness the remaining six directions are within-block contrasts. For a block r let q_rv be the probability of selecting r given parents in blocks r,v, and let s_v denote the mass of v. A contrast between two types in r induces zero change in every other block by exchange symmetry. Its eigenvalue is −Σ_v s_v q_rv. To see the coefficient, pair i with j as in the fixed-point argument. For both parents in r the difference is minus q_rr times (x_i−x_j) times [(x_i+x_j)/2+2(s_r−x_i−x_j)], which at uniformity gives s_r in brackets. For the other parent in v≠r the two orders contribute −q_rv s_v(x_i−x_j). Each q_rv is below one because e>0. These six contrasts and the two block directions span the simplex tangent space. Both nonsymmetric equilibria are consequently hyperbolic sinks. At the symmetric equilibrium for e<E the scalar map c'−c at c=e/h,d=0 equals h times the nonsymmetric d² divided by two, hence is positive. Its root is larger, giving imbalance multiplier h(1+c)>1.

The fixed point equation on the simplex tangent coordinates at either sink has invertible derivative I−DV. The implicit function theorem continues both solutions in disjoint interior neighborhoods under small tensor perturbations. Continuity preserves admissible positivity and the strict spectral-radius bound, including for perturbations breaking all block symmetry.

At e=2/17 the two attracting block mass triples are (4/5,1/15,2/15) and its A/B reflection. Divide each mass by three to obtain all nine coordinates. Run `python check.py` for exact checks of every tensor entry, both fixed equations and the full tangent derivatives. `Bifurcation.lean` formalizes the block identities, necessary nonsymmetric amplitude equation and rational example. The structural and perturbation proofs are given above.
