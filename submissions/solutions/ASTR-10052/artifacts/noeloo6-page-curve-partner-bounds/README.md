# A finite Page-curve test of a smooth independent partner

In a ten-qubit evaporation model with the Haar Page curve, suppose the newly emitted qubit $B$ has a distinct interior qubit $C$ and both admit a joint state with the earlier radiation $R$. After five qubits have been emitted, the **mean squared overlap** of $BC$ with a maximally entangled vacuum pair is less than 0.662. By the ninth emission boundary this upper bound falls below 0.274. A model requiring mean overlap at least 0.9 fails throughout the falling branch. A model allowing broken pair entanglement passes. This is an entanglement test within the finite model. A detector response or a claim about high-energy excitations at a gravitational horizon would require additional physics. [AMPS](https://arxiv.org/abs/1207.3123) · [Runnable calculation](page_bounds.py)

## Benchmark and partition

Choose one pure state on ten distinguishable qubits with the complex Haar measure. Reveal its qubits in a fixed order. After $k$ emissions $R$ contains the first $k$ qubits and $B$ is qubit $k+1$. This specifies all partitions on the same sample. No independent draws at adjacent times are required. With $m=\min(2^k,2^{10-k})$, $n=\max(2^k,2^{10-k})$ and harmonic numbers $H_j$, Page's mean radiation entropy in nats is
$$P_k=H_{mn}-H_n-\frac{m-1}{2n}.$$
The decrement $D_k=P_k-P_{k+1}$ is exactly $-\mathbb E S(B|R)$. In particular the nonlinear entropy is evaluated separately for each sample. [Page's formula](https://doi.org/10.1103/PhysRevLett.71.1291) · [Sen's proof](https://arxiv.org/abs/hep-th/9601132)

## From the Page decrement to a partner bound

For any joint density operator of three independent factors $R,B,C$, weak monotonicity gives $S(B|C)\ge -S(B|R)$. This follows by purifying $RBC$ with $D$, applying strong subadditivity to $S(B|C)\ge S(B|CD)$, then using purity. The argument applies even to an extension chosen separately for each sample, provided its $RB$ marginal is preserved.

Choose local bases for $B,C$ and let $f=\langle\Phi|\rho_{BC}|\Phi\rangle$ for the standard Bell vector. Averaging the state over $U\otimes\bar U$ preserves $f$, makes the marginal on $C$ maximally mixed, and gives eigenvalues $f,(1-f)/3,(1-f)/3,(1-f)/3$. Conditional entropy is concave and invariant under local unitaries, hence the average over rotations can only increase it. With natural logarithms,
$$S(B|C)\le G(f)=-f\log f-(1-f)\log((1-f)/3)-\log 2.$$
This applies to the Bell vector maximizing the overlap as well, since the argument works in each sample's chosen local bases. Jensen's inequality gives $D_k\le\mathbb E G(f)\le G(\mathbb E f)$. On $1/4<f<1$, $G'(f)=\log((1-f)/(3f))<0$. Therefore the larger solution of $G(f)=D_k$ bounds the mean overlap from above. The numbers below bound a mean over the ensemble. Individual samples can differ. [Isotropic twirl](https://arxiv.org/abs/quant-ph/9807091) · [Strong subadditivity](https://numdam.org/item/RCP25_1973__19__A5_0/)

| Earlier qubits $k$ | Mean radiation entropy (bits) | Mean decrease on this emission (bits) | Certified upper bound on mean Bell overlap |
| ---: | ---: | ---: | ---: |
| 5 | 4.279474 | 0.459077 | < 0.662 |
| 6 | 3.820397 | 0.864769 | < 0.450 |
| 7 | 2.955627 | 0.966192 | < 0.348 |
| 8 | 1.989435 | 0.991548 | < 0.298 |
| 9 | 0.997887 | 0.997887 | < 0.274 |

There is also an explicit broken-pair control. At $k=5,6,7,8$ designate qubit $k+2$ as $C$ and keep a fixed Bell vector. Haar invariance gives $\mathbb E\rho_{BC}=I/4$, so the mean overlap of this pair is exactly $1/4$ and the radiation has the stipulated Page curve. At $k=9$ there is no remaining qubit after emission. Appending a fresh independent maximally mixed $C$ gives overlap $1/4$ while preserving the final pure radiation state. The 0.274 bound at that endpoint applies to extensions, without presupposing a surviving interior. Identifying $C$ with a logical subsystem of $R$ changes the independent-factor assumption.

## Independent numerical checks

Run `python3 page_bounds.py`. The standard-library script computes the Page entropies as rational numbers in nats. It also integrates the known marginal eigenvalue density for a qubit coupled to an $n$-dimensional environment. That density is proportional to $(2x-1)^2[x(1-x)]^{n-2}$. Symmetry gives the entropy by integrating $-2x\log x$. Expanding the density and using $\int_0^1-x^j\log x\,dx=(j+1)^{-2}$ reproduces the Page result exactly for every $2\le n\le16$, including $1/3$ nat for two qubits. [Induced eigenvalue measure](https://arxiv.org/abs/quant-ph/0012101)

The script encloses each crossing in an interval of width 0.001. To enclose logarithms it reduces each rational argument to $u\in[1,2]$ by powers of two and sets $z=(u-1)/(u+1)$. The first 20 terms of $2\sum_{j\ge0}z^{2j+1}/(2j+1)$ give a lower bound and the remaining geometric majorant gives an upper bound. All five strict overlap comparisons use rational arithmetic. Only the displayed entropy values in bits use floating point.
