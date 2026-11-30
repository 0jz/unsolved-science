# Which AMPS assumption does each resolution give up?

ASTR-10052.M1 asks for an explicit comparison of black-hole complementarity, islands and remnants against the AMPS firewall argument. The distinction between a unitary final state and a decrease in the entropy of radiation **at the chosen emission** matters. A remnant can retain information, while an island can change which subsystems may be counted independently. [Catalog milestone](https://github.com/Okidoki9903/unsolved-science/blob/main/web/data/milestones.json) · [Original AMPS argument](https://arxiv.org/abs/1207.3123)

## One old-hole emission

Let $R$ denote the radiation already collected, $B$ the outgoing mode, and $C$ its putative interior partner. Use base-two von Neumann entropies, with $H(B|R)=S(RB)-S(R)$. For this diagnostic the assumptions are the following.

- **U, global unitarity.** An initial pure state evolves to a pure state of all retained degrees of freedom. The stronger assertion that the *radiation alone* ends pure also requires anything left behind to decouple.
- **P, radiation purification.** The selected outgoing subsystem reduces radiation entropy, $H(B|R)<0$. This is a post-Page-time test, with a subsystem or group of modes chosen to have a falling entropy increment. Unitarity alone does not guarantee that every late mode has this property.
- **H, smooth partner.** The local vacuum-pair description implies $H(B|C)<0$ in this diagnostic. An ideal Bell qubit gives $-1$. A realistic horizon is not literally a Bell pair of two qubits.
- **F, independent factors.** $R,B,C$ admit one joint state on independent tensor factors with the indicated marginals. This is the part of the semiclassical subsystem description needed for the entropy argument.

For any state satisfying F, purify $RBC$ by $D$. Strong subadditivity gives $H(B|C)\ge H(B|CD)$, while purity gives $H(B|CD)=-H(B|R)$. Thus $H(B|C)+H(B|R)\ge0$. Negative values for both are impossible under F, even when their magnitudes differ from the Bell limit. [Lieb and Ruskai, strong subadditivity](https://numdam.org/item/RCP25_1973__19__A5_0/)

## Assumption tests

“Pass” means that the specified version retains or requires the assumption. The final column tests joint consistency at the selected emission. A row with incompatible requirements represents a failed model specification.

| Version being tested | U | P | H | F | Joint entropy test |
| --- | --- | --- | --- | --- | --- |
| Complementarity with an independent exterior/interior tensor-factor interpretation | Pass | Pass | Pass | Pass | **Fail.** The two negative conditional entropies violate the inequality. Making the two descriptions inaccessible to one observer does not construct such a joint state. |
| Complementarity in which the interior partner is a logical degree of freedom of the radiation | Pass | Pass | Pass in the infalling description | **Fail** for an additional independent copy of the partner | **Pass** at the level of the entropy test. A specified reconstruction is needed to implement this option. |
| Post-Page island reconstruction in an evaporating holographic model | Pass in the unitary description | Pass on the falling branch | Pass for the semiclassical vacuum pair in its regime of validity | **Fail** for counting the reconstructed island mode again as independent of $R$ | **Pass.** Reconstruction allows the radiation and the logical interior to describe the same purification. |
| Long-lived remnant storing partners, with Hawking-like emission during this stage | Pass for radiation plus remnant | **Fail** at the modeled emission | Pass | Pass for the three distinct physical systems | **Pass.** Information remains in the remnant. A finite final remnant of dimension $d$ can purify a radiation state of rank at most $d$. |
| Firewall control with a late radiation purifying partner | Pass | Pass | **Fail** | Pass | **Pass.** Breaking the vacuum correlation removes the entropy contradiction. |

The first row tests the extra independent-factor interpretation against the original complementarity postulates. The encoded row is an explicit alternative. Island calculations use generalized entropy and entanglement-wedge reconstruction in specific gravitational models. Remnant capacity follows from the Schmidt rank of a globally pure bipartite state. [Original complementarity proposal](https://arxiv.org/abs/hep-th/9306069) · [Penington on reconstruction](https://arxiv.org/abs/1905.08255) · [Almheiri et al. on evaporating black holes](https://arxiv.org/abs/1905.08762) · [Giddings on remnants](https://arxiv.org/abs/hep-th/9203059)

## Exact witnesses and interpretation

An $RB$ Bell pair with an independent pure $C$ has $(H(B|R),H(B|C))=(-1,+1)$ bits. Exchanging $R$ and $C$ gives $(+1,-1)$. For the encoded option, embed a logical qubit into two radiation qubits by $|0\rangle\mapsto|00\rangle$, $|1\rangle\mapsto|11\rangle$. Entangling $B$ with the logical qubit makes $H(B|R_1R_2)=-1$ and $H(B|C_{\rm logical})=-1$ under the inverse isometry on the code space. The latter qubit is represented inside $R_1R_2$.

Run `python3 witnesses.py` to check the exact rational density matrices, their partial traces and the entropies used in these examples. The script checks Hermiticity, unit trace and the identity $\rho^2=\rho/r$, which proves the nonzero eigenvalues are all $1/r$. These finite witnesses explain the logical alternatives in M1. Deciding whether a physical black hole has a firewall requires more than this consistency test. [Witness checker](witnesses.py)
