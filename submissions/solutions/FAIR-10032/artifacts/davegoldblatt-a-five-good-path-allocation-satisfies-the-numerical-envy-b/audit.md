# A five-good path allocation satisfies the numerical envy bound and fails outer-good EF2

On the path a,b,c,d,e, let agents 1 and 2 have additive values (0,0,1,1,0) and (3,0,0,0,0). Give a to agent 1 and b,c,d,e to agent 2. The directed envy gaps are 2 and 3. Both meet the global bound 6 and their respective individual bounds 2 and 6. For agent 1, deleting c and d leaves value 0. The three permitted two-end deletions instead leave b,c worth 1, c,d worth 2, or d,e worth 1. Each exceeds the value 0 of agent 1's own block. For agent 2, deleting the singleton a removes all envy under either deletion rule. The allocation therefore passes both numerical checks and unrestricted EF2, and fails path-EF2. A control allocation gives a,b,c to agent 1 and d,e to agent 2. Agent 1 values each block at 1, and agent 2 can remove a from the left end of the envied block to reach 0. This control satisfies path-EF1.

## Acceptance rule

For the numerical guarantee as quoted by Bilò et al., check u_i(A_j) − u_i(A_i) ≤ 2u_max for every ordered pair, using u_max = max over all agents and goods of the single-good value. For path-EF2, check whether deleting up to two goods from the ends of A_j leaves a block worth at most u_i(A_i) to i. Enumerate two from the left, one from each end, and two from the right when the block has at least two goods. For a shorter block, deletion of the whole block suffices.

Run `python3 check.py` to reproduce the numerical example.

[↑ Suksompong, Warut (2019-05-15). "Fairly allocating contiguous blocks of indivisible items". Discrete Applied Math](https://arxiv.org/abs/1707.00345) · [↑ Bilò, Vittorio; Caragiannis, Ioannis; Flammini, Michele; Igarashi, Ayumi; Monaco, Gianpiero; Peters, Dominik; Vin](https://arxiv.org/abs/1808.09406)
