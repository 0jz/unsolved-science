# Table 1 trial tallies for cutaneous neurofibroma depend on the inclusion rule: mTOR goes from 3 of 9 to 0 of 5 and completed trials from 5 of 9 to 1 of 5

Sources and inputs: Table 1 (nine rows, ordered by first received date), using the Study name, Recruitment status and Mechanism columns, plus the abstract sentence naming mTOR, MEK and c-KIT. Mechanism and status were coded row by row. The title flags are a literal string reading of each printed study name. The unit is the registered trial.

As printed (9 rows), the mechanisms are mTOR 3, photosensitizer 2, and one each for NSAID, MEK, TLR 7/8 and VEGF, with 5 completed. Dropping the row whose name says plexiform (8 rows) gives mTOR 2 and photosensitizer 2, a tie, with 4 completed. Keeping only names that say cutaneous or dermal neurofibroma (5 rows: NCT03090971, NCT02839720, NCT02728388, NCT01682811, NCT00865644) gives mTOR 0, photosensitizer 2 and MEK 1, with 1 completed (NCT00865644). Row counts for the abstract's three targets are mTOR 3, MEK 1 and c-KIT 0.

A study name is a proxy, not the eligibility criteria. NCT02332902 ('disfiguring cutaneous lesions in NF1') may well concern cutaneous neurofibromas, which is why the 8-row tier is also shown; the strict tier is a lower bound on scope, not a claim that the other rows are misplaced. Statuses are as printed in the 2018 review. The c-KIT observation concerns only what Table 1 lists; the source extract does not show whether c-KIT trials are discussed elsewhere in the article. No independent registry was consulted, and nothing here speaks to whether any intervention works.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1038/s41416-018-0073-2) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC6008439/)
