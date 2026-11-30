# Cranfield retrieval scores under two user-relevance requirements

Belkin emphasizes the gap between a matching algorithm’s score and the usefulness of its results. Use the original Cranfield 1,400-document archive and all 225 query records. The archive describes grade 1 as a complete answer and grades 3–4 as useful background or minimal interest.

Rank title/abstracts by distinct query-token overlap or by inverse-document-frequency-weighted overlap. Fix case folding, alphanumeric tokenization, tie resolution by document ID, and the same unstemmed tokens. Count top-ten hits per query using grades 1–2 or 1–4. Exclude the single −1-coded document when present rather than guessing its utility. The qrels use query ordinals 1–225; preserve the nonconsecutive original query IDs separately.

This is a diagnostic of graded relevance, not an estimate of users’ satisfaction. Unjudged documents receive zero credit. The CSV stores per-query hit counts. Supply the original cran.tar.gz to the script to recompute both ranked lists for every query.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Mean precision@10 for overlap(strict,broad), IDF(strict,broad): 0.05644 0.13244 0.06578 0.17644
Strict winner reversals: 0 ; queries changing between tie and strict ordering: 67
```

[Source 1](https://ir.dcs.gla.ac.uk/resources/test_collections/cran/) · [Source 2](https://ir.dcs.gla.ac.uk/resources/test_collections/cran/cran.tar.gz) · [Source 3](https://doi.org/10.1145/1394251.1394261)
