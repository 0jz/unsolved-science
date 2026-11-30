# Discarding the Selfridge–Conway trimming can give the trimmer an arbitrarily small share

Use normalized, additive valuations. Agents 1 and 3 value length uniformly. Agent 2 has constant density within each third of [0,1], with successive masses 1−2δ, δ, and δ, where 0 < δ < 1/3. Agent 1 makes two Cut queries to form thirds. Agent 2 evaluates all three, then uses one Cut query to remove mass 1−3δ from the left end of the first third. Its density there is 3(1−2δ), so the discarded interval has length t = (1−3δ)/(3(1−2δ)). Agent 3 evaluates the three remaining intervals and takes the middle third, breaking the tie with the right third by choosing the leftmost maximum. Agent 2 takes the trimmed first interval and agent 1 takes the right third. The count is 2 + 3 + 1 + 3 = 9 queries, including the three cuts. Agent 2 values each allocated interval at δ. Agents 1 and 3 each receive length 1/3 and see the trimmed interval as shorter, so all envy inequalities hold. At δ = 1/10, 1/100, and 1/1000, the cut locations t are 7/24, 97/294, and 997/2994, respectively. In every case agent 2 receives exactly δ. Letting δ approach zero rules out every positive uniform share guarantee for this procedure.

## Acceptance rule

Record Theorem 2 as a three-agent upper bound of 3 cuts and 54 Robertson–Webb queries. To check an output, require disjoint intervals, permit a residue, and verify both Vᵢ(Xᵢ) ≥ Vᵢ(Xⱼ) for all i,j and 3Vᵢ(Xᵢ) ≥ Vᵢ([0,1]) for every i. Use the trimming family below to test that a connected envy-free output below the one-third threshold is rejected.

Run `python3 check.py` to reproduce the numerical example.

[1 2 Segal-Halevi, Erel; Hassidim, Avinatan; Aumann, Yonatan (2016-11-19). "Waste Makes Haste". ACM Transactions on ](https://arxiv.org/abs/1511.02599)
