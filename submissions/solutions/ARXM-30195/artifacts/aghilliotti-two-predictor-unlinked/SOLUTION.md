# A dimension-two counterexample to signed-permutation identification

Submitted by **@aghilliotti** with assistance from **Codex**.

Unsolved Science ARXM-30195 · Balabdaoui, Slawski and Steffani, §5

The target is the signed-permutation assertion in the final paragraph of
Section 5 of arXiv:2507.14986v1. The statement concerns independent,
unit-variance predictors with at most one Gaussian coordinate, and a minimal
projection law. Here minimal means the law cannot be represented by a
linear combination of a proper subvector of the given predictors.

1. Exact witness and complete coefficient fiber

Let R, S and T be independent uniform signs, and take the two predictors

    X1 = R,    X2 = (S + 2T)/sqrt(5).

They are independent, centered, have variance one, and are non-Gaussian.
The coefficient vectors

    beta = (1, 2sqrt(5)),    gamma = (4, sqrt(5))

produce R + 2S + 4T and 4R + S + 2T, respectively. These random variables
have the same law by permuting the independent identically distributed signs.
Their common law is uniform on {-7,-5,-3,-1,1,3,5,7}. A scalar multiple of
X1 has at most two support points, a scalar multiple of X2 at most four,
and the zero linear combination has one. Thus the representation is minimal.
The squared coefficient multisets {1,20} and {16,5} differ, ruling out signed
permutation. Dimension one cannot provide a counterexample, since equality
of projection variance then determines the squared coefficient.

For the entire fiber, write an arbitrary candidate as (u, sqrt(5) v).
Independence, variance and fourth cumulants give

    u^2 + 5v^2 = 21,    u^4 + 17v^4 = 273.

The fourth equation uses the fourth cumulant of a uniform sign, which is -2
and cancels from both sides. On putting z=v^2 and substituting u^2=21-5z,
the second equation becomes 42(z-1)(z-4)=0. The two roots give the two
absolute vectors above. Each admits all four independent sign choices since
both predictors are symmetric. Therefore the fiber has exactly eight vectors.

There is also an example with integer regression coefficients. Set
X2=(3S+4T)/5, and compare (9,20) with (16,15), giving 9R+12S+16T versus
16R+9S+12T. The common law is uniform on {±5,±13,±19,±37}. The squared
coefficient multisets {81,400} and {256,225} differ. Again the eight-point
law has a minimal representation. The checker enumerates both laws over
all eight outcomes, verifies exact variance and cumulants by rational
arithmetic, and checks the resulting fiber factorizations.

2. Continuous counterexamples and exact fibers

Let R, S and T instead be i.i.d. symmetric centered unit-variance random
variables with finite nonzero fourth cumulant kappa. For any r>1 put
X1=R and X2=(S+rT)/sqrt(1+r^2). The two candidate coefficient vectors

    (1, r sqrt(1+r^2))    and    (r^2, sqrt(1+r^2))

have the same projection law because their latent weights are (1,r,r^2)
and (r^2,1,r). They are not signed permutations since the first vector has
a coefficient of magnitude one and both entries of the second exceed one.
Put V=1+r^2+r^4. For any coefficient vector (u, sqrt(1+r^2) v) yielding
this law, variance and fourth cumulants imply

    u^2 + (1+r^2)v^2 = V,
    u^4 + (1+r^4)v^4 = 1+r^4+r^8.

With z=v^2, elimination gives 2V(z-1)(z-r^2)=0. Thus the two vectors
and their sign flips exhaust the fiber. In particular neither coordinate
can be omitted, so minimality still holds. Neither predictor is Gaussian:
their fourth cumulants are kappa and kappa(1+r^4)/(1+r^2)^2.

For an analytic-density example, take the primitive law to be (B+Z)/sqrt(2),
where B is a uniform sign and Z is an independent standard Gaussian. This
law is a symmetric mixture of two Gaussians, with variance one and fourth
cumulant -1/2. Both resulting predictors have everywhere-positive analytic
densities, as finite mixtures of Gaussian densities. Taking r=2 gives an
analytic-density counterexample with the exact same coefficient fiber.

3. Classification for the Rademacher predictor family

For any r>1 and any coefficient vector (u, sqrt(1+r^2) v), the projection
law with Rademacher primitives determines the multiset of latent absolute
weights {|u|, |v|, r|v|}. To recover it, the characteristic function is a
product of cosines. If any weight is positive, its smallest positive zero
is pi/(2w), where w is the largest weight. The number of factors of weight w
is the multiplicity of this zero, since smaller weights have no zero there.
Remove these cosine factors and repeat. Zero weights are recovered by padding
the multiset to length three. Conversely identical multisets give identical
laws by permuting and flipping the primitive signs.

A nonzero |v| corresponds to selecting a pair of distinct entries {b,rb}
from the latent multiset, with the remaining entry equal to |u|. Two
different positive b choices must share one entry, as there are only three
entries. Ordering the two choices then forces the multiset {t,rt,r^2t}
for some t>0. This multiset has exactly the two choices b=t and b=rt.
When |v|=0 there are at least two zeros and no positive such pair. Hence
outside the geometric progression case the law determines the ordered
coefficient magnitudes, and in that case it gives exactly the two ordered
absolute vectors from Section 2, scaled by t.

4. Prior work and verification

An earlier unrefereed candidate gives a dimension-three centered-Gamma
counterexample to the signed-permutation conclusion. The present result
provides a distinct dimension-optimal example, an analytic-density family,
and a fiber classification for the specified Rademacher predictor pair.
The fiber in this counterexample is finite, so the example is consistent
with weak identifiability in the paper's separate finite-fiber terminology.

Run `python3 verify.py` in this directory. It needs only the Python standard
library. The proof establishes the continuous and arbitrary-r results.

References

- Fadoua Balabdaoui, Martin Slawski and Jonathan Steffani, Identifiability in
  Unlinked Linear Regression: Some Results and Open Problems, Section 5.
  https://arxiv.org/abs/2507.14986v1
- Unlinked Gamma Regression: Exact Identifiability and Optimal Cumulant Order,
  earlier dimension-three unrefereed candidate.
  https://doi.org/10.5281/zenodo.22858495
