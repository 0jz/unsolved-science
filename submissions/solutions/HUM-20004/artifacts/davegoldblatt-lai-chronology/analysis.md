# Which secondary exemplars fit the chronology of the *Lai de l’Ombre*?

In his analysis of Jean Renart’s *Lai de l’Ombre*, Paolo Trovato proposes that witnesses E and F sometimes borrowed readings from relatives of A and B. One can ask how much of that proposal the dates alone support. Take the three named representatives on that branch, its reconstructed ancestor x and the surviving A and B. On the published pedigree with the OpenStemmata date ranges, **all three must precede F, while each can precede or follow E**. All nine assignments of one of these three donors to each recipient admit at least one common chronology. This leaves the textual evidence to distinguish them from one another and from unnamed relatives. Trovato discusses specific readings of F on p. 370 and E on pp. 372–373, where he favors a relative closer to B. [Trovato 2013](https://www.persee.fr/doc/roma_0035-8029_2013_num_131_523_7418)

## The witnesses and the two reconstructions

The first diagram is Bédier’s *Schéma n° 1*, printed on p. 166 of his 1928 retrospective. He describes it there as the division into families he had previously adopted. The second is the final diagram in Trovato’s 2013 study, p. 377. The seven surviving manuscripts have the same sigla and shelfmarks in both. Counts compare alternatives conditional on each edition’s diagram. [Bédier, p. 166](https://www.persee.fr/doc/roma_0035-8029_1928_num_54_214_4345?pageId=T1_166) · [Trovato, p. 377](https://www.persee.fr/doc/roma_0035-8029_2013_num_131_523_7418?pageId=T3_377)

| Witness | Bibliothèque nationale de France | OpenStemmata date |
|---|---|---|
| A | français 837 | 1278–1300 |
| B | français 1593 | 1251–1300 |
| C | français 12603 | 1281–1320 |
| D | français 19152 | 1301–1320 |
| E | nouvelles acquisitions françaises 1104 | 1281–1300 |
| F | français 14971 | 1301–1400 |
| G | français 1553 | 1285–1290 |

The catalog dates come from the Trovato record in OpenStemmata. Its Bédier record leaves those fields empty. I applied the dates across diagrams by manuscript identity. A constraint enters only when the end of one interval lies strictly before the start of another. A, B, E and G each precede D and F by this rule. Overlapping intervals supply no order. The results concern these relative constraints, with no year assigned to a hypothetical exemplar. A codex date can also be coarser than the dating of the relevant hand. Trovato identifies B as composite and discusses the hand that copied the *Lai*. [Catalog date fields](https://github.com/OpenStemmata/database/blob/4a73b76589da41e21f32113d1052f4a0884a51d5/data/fro/Trovato_2013_LaiOmbre/metadata.txt) · [Trovato, pp. 342–343](https://www.persee.fr/doc/roma_0035-8029_2013_num_131_523_7418?pageId=T3_343)

Bédier’s image contains 13 named nodes and 12 primary links. Trovato’s image contains 13 named nodes and 11 solid links. His external source r appears separately, with a dashed line to z. In the preceding discussion he interprets the presence of verses 562–565 in D, E and F as recovery from outside the surviving archetype’s tradition. The OpenStemmata graph adds an unlabeled common root O above Archetipo and r. I omitted that encoding node and its two edges after comparing the transcription to the printed image. Bédier’s O appears in print and is included. Trovato also asks readers to imagine the affinities of E and F with the x branch. Those undrawn links enter the named-donor test above as hypotheses. [Bédier transcription and image](https://github.com/OpenStemmata/database/tree/4a73b76589da41e21f32113d1052f4a0884a51d5/data/fro/Bedier_1928_lai) · [Trovato transcription and image](https://github.com/OpenStemmata/database/tree/4a73b76589da41e21f32113d1052f4a0884a51d5/data/fro/Trovato_2013_LaiOmbre) · [Trovato, pp. 376–377](https://www.persee.fr/doc/roma_0035-8029_2013_num_131_523_7418?pageId=T3_376)

## How much does dating resolve?

Each entry counts distinct sets of **exactly two** directed secondary-exemplar links, each from a different vertex than its recipient. Both links must fit the same chronology. In the third row one of the two links is already specified. The final column also intersects C’s catalog interval with dates after 1300, following Trovato’s description of C as early fourteenth century. That sensitivity case adds precedence from A, B, E and G to C. [Trovato, pp. 342–343](https://www.persee.fr/doc/roma_0035-8029_2013_num_131_523_7418?pageId=T3_343)

| Permitted nodes and required links | Pedigree alone | With catalog dates | With C after 1300 |
|---|---:|---:|---:|
| Bédier, all named nodes | 6,450 | 5,021 | 4,460 |
| Trovato, all named nodes, r→z optional | 6,963 | 5,627 | 5,028 |
| Trovato, all named nodes, r→z required | 115 | 103 | 96 |
| Both links between surviving witnesses A–G only, on either solid pedigree | 840 | 540 | 426 |

For example, 108 individual secondary arrows fit Trovato’s solid diagram and the catalog dates. After selecting r→z, 103 further arrows are possible. Four previously possible arrows would now close a cycle, namely z→r, D→r, E→r and F→r. These follow directly from z’s parentage of D, E and F. In the extant-only control no solid edge leaves any of A–G, so the induced chronology among them depends only on the date constraints. The counts measure a space of named hypotheses. They give no probabilities of scribal contact. An undrawn donor, a change of exemplar partway through a text, or subsequent correction of the same codex requires further evidence and a corresponding change of model.

## Counting a graph once across possible chronologies

Hoenen’s one-secondary-edge-type calculation gives a binomial count for a fully ordered primary tree. With n distinct ordered witnesses and n−1 primary links, there are m = n(n−1)/2 − (n−1) available directions, hence binom(m,s) choices for s additional links. A partial order can support several of those complete chronologies. Adding the binomial counts across them counts some of the same graphs repeatedly. Two incomparable witnesses, for example, allow either direction individually, but the two directions cannot coexist. [Hoenen, “Counting Contamination Scenarios”](https://umanisticadigitale.unibo.it/article/download/8555/9188?inline=1)

For a fixed diagram let P consist of the solid edges, any accepted dashed edges, and any external date precedences. Let A contain the eligible directed pairs. Exclude self-links and links already present as physical primary or accepted secondary edges. A date relation can still be chosen as a donor link in its allowed direction. In the all-named calculation every named node, including the conjectural external r, may be considered at either end of an unknown arrow. This is a permissive search space. It places no relative dates on siblings based on their drawing positions.

Let F(S) be the polynomial for the induced subproblem on vertices S. The coefficient of degree s counts sets of s optional links from A whose union with P is acyclic. Set F(∅) = 1. For nonempty S, let M be its sinks under P. For each nonempty U ⊆ M, write h for the number of eligible arrows from S∖U into U. Then

```text
F(S) = ∑_{∅≠U⊆M} (−1)^(|U|+1) F(S∖U) (1+x)^h .
```

Every completed diagram has at least one sink. When every member of U is required to be a sink, no optional arrow can leave U. All h incoming arrows can be selected independently because none can complete a directed cycle through U. Every valid diagram on the remaining vertices can then be used. Inclusion–exclusion on the set of sinks gives the formula and counts each eligible graph once. For a previously selected dashed edge multiply the resulting polynomial by x to report counts by **total** secondary edges. The recurrence adapts the classical source/sink enumeration of labeled acyclic digraphs to fixed manuscript diagrams, optional donor pairs and independent dates. [Gessel, “Counting acyclic digraphs by sources and sinks”](https://www.sciencedirect.com/science/article/pii/0012365X9500119H)

## Reproduction and checks

Run `python3 count.py` in this directory with Python 3.10 or later. It reads `inputs.json`, recalculates all twelve polynomials, and compares the results to `results.json`. Each coefficient is an arbitrary-precision integer. Its array index gives the total number of secondary edges. Use `python3 count.py --write` to regenerate that file.

The program independently enumerates each admissible order and forms the union of its edge subsets on 64 four-node precedence inputs. For every manuscript case it checks all single- and double-arrow candidates with Python’s topological sorter, checks every coefficient against the binomial formula on one complete chronology, and counts linear extensions independently for the maximum-edge coefficient. The named-donor test tries the reverse direction to establish exactly which representatives must precede each recipient.

Simon Gabay transcribed the Bédier stemma for OpenStemmata. Jean-Baptiste Camps transcribed the Trovato stemma and supplied its catalog record. The normalized diagrams and date data in `inputs.json` adapt their records at commit `4a73b76589da41e21f32113d1052f4a0884a51d5` under CC BY-SA 4.0. The root omission and date sensitivity assumptions are documented above. Previous catalog contributions examine recovery from variant readings and matched synthetic copying controls. This calculation addresses the distinct question of how many donor hypotheses fit a named pedigree and a partial chronology. [OpenStemmata license](https://github.com/OpenStemmata/database/blob/4a73b76589da41e21f32113d1052f4a0884a51d5/LICENSE) · [PR 103](https://github.com/Okidoki9903/unsolved-science/pull/103) · [PR 250](https://github.com/Okidoki9903/unsolved-science/pull/250)
