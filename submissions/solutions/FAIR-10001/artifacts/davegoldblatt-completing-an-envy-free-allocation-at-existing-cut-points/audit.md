# Completing an envy-free allocation at existing cut points

Let s0 through s5 be six equal intervals whose boundaries have already been cut. The segment values are A = (6,0,5,1,1,0), B = (5,6,0,0,1,1), and C = (0,5,6,1,0,1), with constant density on each segment. Each row sums to 13 and can be normalized by dividing by 13. Give s0 to A, s1 to B, and s2 to C. Each agent values its own bundle at 6, its closest rival’s at 5, and the residue at 2. The domination edges are A to B, B to C, and C to A. Assigning all the residue to A, B, or C therefore causes B, C, or A, respectively, to see a rival receive 7 against its own 6. For a split assignment, A envies C exactly when C receives both s3 and s4. B envies A exactly when A receives both s4 and s5. C envies B exactly when B receives both s3 and s5. Each event permits three choices for the remaining segment, and each pair of events requires the same segment to go to different recipients. Hence 27 − 3 × 3 = 18 assignments are envy-free. Giving s3 to A, s4 to B, and s5 to C is one example. Each agent values its own bundle at 7 and the other bundles at 1 and 5.

## Acceptance rule

Label the expression as a protocol upper bound for complete envy-free allocation in the Robertson–Webb model. To check a completion of a fixed envy-free partial allocation X, require the residual bundles Rᵢ to partition the entire residue and test Vᵢ(Xᵢ) + Vᵢ(Rᵢ) ≥ Vᵢ(Xⱼ) + Vᵢ(Rⱼ) for every i,j. When one agent j receives all of R, this reduces to Vᵢ(Xᵢ) ≥ Vᵢ(Xⱼ) + Vᵢ(R) for every i ≠ j. An envy-free division of R is also sufficient, by addition of the two sets of envy inequalities.

Run `python3 check.py` to reproduce the numerical example.

[1 2 3 Aziz, Haris; MacKenzie, Simon (2016). "A discrete and bounded envy-free cake cutting protocol for any number ](https://arxiv.org/abs/1604.03655)
