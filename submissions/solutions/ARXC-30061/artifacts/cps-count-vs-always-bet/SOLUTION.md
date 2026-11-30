# ARXC-30061 · Count thresholds do not imply Always-Bet resilience

This answers Problem 10 of [arXiv:2501.15751v4](https://arxiv.org/html/2501.15751v4) with a separation in the common immutable, single-representation setting. The filter satisfies **every** CPS distinct-error threshold at or below the independent Bernoulli benchmark with rate ε. An adversary wins the NOY Always-Bet game with probability ε + ε² after one probe, where that guarantee allows only ε plus a negligible term. For 0 < ε ≤ 1/2 the excess ε² is optimal among filters satisfying those CPS bounds.

## Experiments

Use point membership queries, no updates, one representation, and no random oracle. In [Clayton–Patton–Shrimpton, §3 and Figure 4](https://eprint.iacr.org/2019/1221.pdf#page=9), take unit error weight and a query budget q. The adversary wins if at least r distinct false positives have occurred. We use the exact tail Pr[Bin(q, ε) ≥ r] as the security bound. CPS defines the probability of winning as the advantage. The binomial tail here is the comparison baseline, as in their equation (8).

In [Naor–Oved, Definition 3.1](https://eprint.iacr.org/2022/1292.pdf) and [Tirmazi, §2.1.1](https://arxiv.org/html/2501.15751v4#S2.SS1.SSS1), the adversary uses the probe answer to choose a fresh nonmember as its final challenge. It wins if the challenge is a false positive.

## Construction

Let the universe contain n + 3 points. For each adversarially chosen n-element set S, label its three nonmembers a, b, c in a public, fixed order. Choose a hidden mode with the following distribution. A query returns yes exactly on S and on the extra points specified by the mode.

| Extra points | Probability |
| --- | --- |
| None | 1 − ε − ε² |
| a and b | ε² |
| c | ε |

Every member is always accepted. At any fixed nonmember the false-positive probability is ε or ε². For fixed positive dyadic ε ≤ 1/2, setup samples the mode exactly with finitely many fair bits, and lookup only needs the three complement labels and the mode. Both algorithms take polynomial time. Fixing ε = 1/2 gives a two-bit sampler and a constant 1/4 advantage above the AB bound at every security parameter.

For CPS ERR-Priv1, keep the mode private. A Reveal call on the sole representation forfeits the win by the CPS rules. The same separation works for CPS ERR-Pub1 by putting the mode in the private CPS key and exposing only the three complement labels as the representation. The adversary already knows these labels from S. For NOY, construction keeps both the labels and mode in its hidden representation.

## Count bound and sharp separation

Fix the adversary's coins. Its first query is fixed, so the probability of one false positive at budget q = 1 is at most ε. For q ≥ 2, a positive error count can occur only in the pair or singleton mode, with combined probability ε + ε². For ε ≤ 1/2,

`ε + ε² ≤ 2ε − ε² = Pr[Bin(2, ε) ≥ 1] ≤ Pr[Bin(q, ε) ≥ 1].`

Two distinct false positives can occur only in the pair mode, with probability ε² = Pr[Bin(2, ε) ≥ 2]. Three distinct false positives are impossible. The cases r = 0 and q = 0 follow directly from the experiment. Averaging over adversary coins preserves every inequality. These bounds allow arbitrary adaptivity, early stopping, and repeated queries.

In the AB game, query a. If the answer is yes, challenge b. Otherwise challenge c. This wins in both nonempty modes, with exact probability ε + ε². The challenge is fresh in both branches.

For any filter satisfying the CPS bounds, the AB adversary's success on the yes branch of its first nonmember probe is at most ε². The fixed two-query CPS strategy that asks for the probe and the yes-branch challenge obtains two distinct false positives whenever that branch of AB wins. On the no branch, the fixed one-query CPS strategy that asks for the no-branch challenge bounds that success contribution by ε. A probe of a known member only reveals a predetermined answer, so it reduces to the one-query bound. Fixing and averaging adversary coins gives the upper bound ε + ε².

The result uses the scalar count from CPS. The stronger NOY monotone test examines the ordered response vector and can test individual query positions. [Naor and Oved, Theorem 4.8](https://eprint.iacr.org/2022/1292.pdf) already gave an AB-resilient construction that fails a count threshold. Their Theorem 4.10 separates the weaker expected-count guarantee from AB. [Lotan and Naor, Theorems 2–3](https://doi.org/10.62056/A3TXOM2HD) proved that the full monotone test implies AB and separated the monotone and BP tests. The result here separates the full suite of count thresholds from AB and gives the exact one-probe optimum. Tirmazi also lists Problem 10 in the [ePrint copy](https://opencryptology.org/2025/125/versions/20260428T172000Z.pdf).

## Verification

`Solution.lean` formalizes finite, rational event probabilities, adaptive query trees, distinct error sets, and the Bernoulli tail recurrence. The main theorems are `count_thresholds`, `always_bet_exact`, `ab_at_most_add_sq`, and `separation`. The rational model allows exact arithmetic, and the dyadic instantiation gives the finite fair-coin implementation above. The formal comparison concerns one immutable representation and point membership queries.

Run the checker from the repository root with its Lean 4.36.0 toolchain and Mathlib cache available.

```sh
python3.14 tools/lean_check.py --require-compile \
  submissions/solutions/ARXC-30061/artifacts/cps-count-vs-always-bet/Solution.lean
```
