# Protecting a known non-Gaussian state from a Gaussian noise stage

Jacobs' Problems 10 and 11 distinguish correcting unknown quantum information from protecting one known non-Gaussian state. Consider deterministic finite-mode bosonic Gaussian processing with Gaussian ancillary states. All information carried from encoder to decoder passes through the specified Gaussian noise channel; this model describes linear processing before and after an inaccessible noisy stage. We characterize **exact single-pass protection of at least one normal non-Gaussian state**, including mixed states without energy bounds. We also give quantitative optimal fidelities for an attenuated single photon. [Source questions](https://arxiv.org/pdf/1304.0819)

In output phase-space coordinates, let Y be the noise covariance of the fixed channel and Ω the symplectic form. The answer for exact protection is the integer

    k = rank(Ω restricted to ker Y)/2.

If k=0, no deterministic Gaussian encoder and decoder restore even one known normal non-Gaussian state exactly. If k>0 they can perfectly transmit all states of k entire bosonic modes, including states entangled with a reference. The number k is maximal for exact Gaussian mode transmission. In particular, even rank-deficient noise can preclude all non-Gaussian fixed states when its noiseless variables commute.

Shirokov already identified noncommuting noiseless canonical variables as the condition for reversibility on a nonorthogonal family of pure states. Niset, Fiurášek and Cerf proved a Gaussian error-correction no-go theorem in terms of entanglement degradation. Related Gaussian Markov semigroup results describe their normal invariant states. Here the distinction is a **single known, possibly mixed** non-Gaussian state and arbitrary discrete Gaussian processing. The proof below shows why exact protection of even one such state forces a whole noiseless quantum subsystem. The photon calculation then addresses approximate protection explicitly. [Shirokov](https://arxiv.org/abs/1212.2354) · [Niset, Fiurášek and Cerf](https://arxiv.org/abs/0811.3128) · [Girotti and Poletti](https://arxiv.org/abs/2412.10020)

## Fixed states of the effective channel

Use covectors z for Weyl characteristic functions. A Gaussian channel transforms them by

    χout(z)=exp(iℓ(z)−zᵀYz/2) χin(Bz),
    Y + i(Ωout−BᵀΩin B)/2 ≥ 0.

Here B maps output phase-space covectors to input covectors and ℓ is real linear. If w∈ker Y, positivity of this Hermitian matrix implies (Ωout−BᵀΩin B)w=0: a positive semidefinite matrix annihilates any vector with zero quadratic form. Hence the commutator pairing with w is preserved against **all** covectors.

Now suppose a square effective channel has a fixed normal state ρ. Its characteristic function is continuous, equals one at zero and tends to zero at infinity. For the last fact approximate ρ in trace norm by finite Fock-matrix linear combinations; each matrix coefficient of a Weyl displacement is a polynomial times a Gaussian and the approximation is uniform since Weyl operators have norm one. Iteration gives

    |χ(z)| ≤ |χ(Bʲz)|,
    |χ(z)| ≤ exp(−Σ_{i<j} (Bⁱz)ᵀY Bⁱz/2).

If the orbit of any z were unbounded along a subsequence, the first bound would force χ(εz)=0 for every ε>0, contradicting continuity at zero. Thus B is power bounded in finite dimension. Split the real phase space into its semisimple unit-modulus spectral subspace W and its strictly stable subspace S. There is a sequence j→∞ with Bʲ tending to the identity on W (simultaneous recurrence of finitely many rotations). For any z, scale it down to a point with nonzero χ; the second bound then gives Σ‖Y^{1/2}Bⁱz‖²<∞. Returning along the recurrent subsequence shows W⊂ker Y.

By the commutator observation above, Ω(w,s)=Ω(Bʲw,Bʲs) for w∈W and s∈S. The right side tends to zero. Nondegeneracy of Ω on the full direct sum now gives nondegenerate restrictions to both summands. In particular **W is symplectic**. If W=0 then iteration of the fixed-point identity proves χ is Gaussian: the phase sum Σℓ(Bⁱz) and covariance sum Σ(Bⁱz)ᵀYBⁱz converge and χ(Bʲz) tends to one.

In fact χ(w+s)=χ(w)χ_G(s), with χ_G the same stable Gaussian series restricted to S. The iterated noise separates because Y annihilates W. Subtract the iterated expression at w, multiplied by the stable factor. The remaining characteristic functions at Bʲw+Bʲs and at Bʲw differ by a quantity tending to zero, by uniform continuity on the bounded orbit and Bʲs→0. Thus any non-Gaussian fixed state requires a nonzero noiseless symplectic summand. This reasoning assumes no moments of ρ.

## Passing back through the decoder

Write B_D for the decoder's covector map and Y_D for its noise. In the composition, the effective covariance is a sum of positive semidefinite terms, including Y_D and B_DᵀYB_D. Hence every w in the effective W lies in ker Y_D and satisfies B_Dw∈ker Y. On W the decoder's complete positivity preserves Ω under B_D, so B_D sends W injectively into a symplectic subspace of ker Y. Its dimension is at most 2k. This proves the obstruction and also the upper bound on transmitting identity channels.

Conversely select a 2k-dimensional symplectic subspace of ker Y. The noise channel's own complete positivity identifies its canonical pairs isometrically for the symplectic form with canonical pairs on the input side. Complete both sets of pairs to full symplectic bases. Gaussian basis-change unitaries at input and output, Gaussian ancillary modes on unused inputs, and discarding unused outputs then give the identity on the k transmitted modes; undo the known displacement. Equivalently, on this Weyl subalgebra the noise multiplier is exactly one after removing the displacement and the covector map preserves all canonical commutators. This construction is state independent.

## Optimal recovery of a lossy single photon

For the quantitative benchmark, prepare a single photon before a pure-loss channel with transmissivity η, with no pre-encoding. The state available to the decoder is ρ_η=(1−η)|0⟩⟨0|+η|1⟩⟨1|. Fidelity here means the probability of measuring exactly one photon after recovery.

**All deterministic Gaussian decoders.** For 1/2≤η≤1 the sharp optimum is **η**; the identity decoder attains it. The Wigner function of ρ_{1/2} is nonnegative (in standard complex coordinates it is a positive constant times |α|²exp(−2|α|²)). Gaussian processing preserves Wigner positivity, including addition of Gaussian ancillas and reduction to one output. A Wigner-positive state has nonnegative parity expectation at the origin, so its total probability of odd photon number is at most 1/2. Now ρ_η=(2η−1)|1⟩⟨1|+2(1−η)ρ_{1/2}. Linearity bounds the recovered one-photon probability by (2η−1)+2(1−η)/2=η. The proof also applies to any deterministic quantum channel preserving Wigner positivity. Berry and Lvovsky obtained related efficiency and one-half ceilings for passive linear optics with conditional measurements. [Prior linear-optics bounds](https://arxiv.org/abs/1004.2245)

**All gauge-covariant Gaussian decoders, full loss range.** Write κ for the intensity gain and n for the mean output photon number on vacuum. The allowed region is n≥0 and 0≤κ≤n+1. Equivalently the decoder consists of a pure attenuator of transmissivity κ/(n+1) followed by a quantum-limited amplifier of gain G=n+1. Both channels are phase insensitive; their characteristic-function transformation gives the general one-mode gauge-covariant Gaussian channel, up to a phase rotation irrelevant to photon counting.

An amplifier sends vacuum to exactly one photon with probability (G−1)/G², and sends one photon to exactly one photon with probability 1/G² (the zero-added-photon term of its two-mode squeezing dilation). After both attenuators the one-photon input weight to the amplifier is ηκ/G. Therefore the final overlap is

    F = n/(1+n)² + ηκ(1−n)/(1+n)³.

For n≤1 this is largest at κ=1+n. For n≥1 it is largest at κ=0, with value at most 1/4. Maximizing the resulting scalar function [η+(1−η)n]/(1+n)² gives the sharp optimum

| Transmission | Maximum | An attaining decoder |
| --- | --- | --- |
| 0≤η<1/3 | (1−η)²/[4(1−2η)] | Quantum-limited amplifier with n=(1−3η)/(1−η), G=1+n |
| 1/3≤η≤1 | η | Identity |

For the low-transmission case, multiplying the difference between the claimed optimum and the scalar objective by 4(1−2η)(1+n)² gives the square [(1−η)n−(1−3η)]². For the upper branch the cleared difference is n[(3η−1)+ηn]. For η<1/3 this exhibits **strict approximate fidelity improvement** despite the impossibility of exact non-Gaussian restoration. Allowing arbitrary displacements or squeezing below η=1/2 is outside the optimality claim in the table.

## Verification

`python check.py` verifies six rational symplectic-kernel examples, 21 attaining decoders and 4,725 exact photon probabilities against independent attenuator–amplifier counting. The two noise matrices diag(0,0,1,1) and diag(0,1,0,1) have equal ordinary rank but respectively one and zero transmissible modes. For other physical Gaussian channels, `python check.py noise.json` returns canonical pairs in ker Y (interleaved q,p order, rational numbers or fraction strings). Physical admissibility of the supplied channel is assumed. `PhotonRecovery.lean` proves the high-transmission bound and polynomial certificates for both optimal gauge-covariant branches. The Gaussian-channel structural results are proved above.
