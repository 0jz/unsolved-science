# More than 10% baseline noncompletion leaves a pooled QoL mean uncertain over more than 10 points on a 0–100 scale

Assume a defined baseline score for every consenting patient on a scale normalized to 0–100. If fraction f is missing and respondents average M, the full mean ranges from (1−f)M to (1−f)M + 100f. Its width is 100f. The source gives pooled f > 0.10, hence pooled width > 10. For two arms, the difference has width 100(fA + fB). The pooled rate does not supply either arm's rate. For example, equal-sized arms with 0% and 22% missing have 11% missing overall, yet one arm mean is known exactly.

Constructed follow-up example. Each randomized arm has 100 patients alive at assessment. In A, 80 stable patients return scores of 70 and 20 progressors return nothing. In B, 60 stable patients return scores of 70 and 40 progressors return nothing. In World 1 all progressors would score 30, giving full means of 62 and 54 and an A-minus-B difference of 8. In World 2 the missing A scores are still 30 and the missing B scores are 50, giving means of 62 and 62 and a difference of 0. The arm sizes, progression counts, completion counts and all observed scores are identical. The completer difference is zero in both worlds. Only the pooled baseline noncompletion threshold and the qualitative link between later dropout and progression come from the source.

## Proposed acceptance rule

Define the QoL scale, target population and time. Report eligible and observed counts by arm at each time, with reasons for noncompletion. For missing but defined scores, report worst-case bounds and the assumptions used to narrow them. State whether a claimed direction of benefit survives the prespecified sensitivity range. If patients die before assessment, define how death enters the target outcome before calculating bounds. Post-death QoL has no score to fill in without an explicit outcome convention.

## Exact checks

- `100*(0+0.22)/2 = 11`
- `100*(0+0.22) = 22`
- `(20*30+80*70)/100 = 62`
- `(40*30+60*70)/100 = 54`
- `62-54 = 8`
- `(40*50+60*70)/100 = 62`
- `62-62 = 0`

[Publication](https://doi.org/10.1093/annonc/12.suppl_3.s11) · [Article record](https://pubmed.ncbi.nlm.nih.gov/11804377/)
