# Minimum cross-region mismatch between participants' work region and institution region, from the Table 1 margins

Sources and inputs: Table 1, blocks 'GBD super-region of main work' and 'GBD super-region of institution', columns n=470 (round 1) and n=336 (completed all three rounds). Each block sums exactly to its column denominator, so each is treated as a single-choice classification. The results paragraph on non-resident high-income participants gives 21 of 42 and 30 of 104.

Derivation: for any joint table with these margins, the people working mainly on region r whose institution is elsewhere number at least max(0, work_r - institution_r). Among completers this gives 30 (sub-Saharan Africa), 7 (South Asia), 21 (southeast Asia/east Asia/Oceania), 8 (Latin America and Caribbean), 7 (north Africa and Middle East), 3 (central/eastern Europe and central Asia) and 0 (high-income). The total is 76, which equals the high-income institution surplus 134 - 58. So at most 260 of 336 (77.4%) can have matching regions and at least 76 (22.6%) cannot. At least 76 of 134 (56.7%) high-income-institution completers work mainly elsewhere. The two regions the paper tested carry 51 of the 76 forced mismatches (67.1%); the other four carry at least 25. At round 1 the same bound is 103 of 470 (21.9%), with 42 of 146 for sub-Saharan Africa and 35 of 75 for southeast Asia/east Asia/Oceania.

Boundaries: these are lower bounds from margins only. The true mismatch can be larger and the joint table is not identified. Institution region is not the same construct as country of residence, so the equality with the reported non-resident counts (30 and 21) is a consistency observation, not proof that the groups are the same people. The footnote attached to the region headings is not in the source extract. The bound assumes one region per participant, which the exact column sums support.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1016/s2666-7568(21)00302-0) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC8732284/)
