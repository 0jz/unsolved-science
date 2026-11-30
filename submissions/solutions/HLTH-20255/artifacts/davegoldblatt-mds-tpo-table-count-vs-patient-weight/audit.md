# By enrolled patients, the two early-terminated trials outweigh the five 'no safety concern' rows in Table 1

Table 1 (Summary-Thrombomimetics in MDS-related thrombocytopenia), columns '# Pts', 'Safety' and 'Comments'. Rows are grouped by the table's own wording. 'No safety concern(s)': Greenberg 29, Oliva 90, Platzbecker 98, Mittelman 145, Svensson 12. AML or blast-increase counts without an early-termination comment: Kantarjian 44 ('2 AML4 Bl-inc', 'Safety concerns'), Sekeres 28 ('2 Bl-inc'), Kantarjian 40 ('2 AML', 'Not significant'), Wang 54 ('2 Bl-inc'). Comment 'Early terminated': Giagounidis 250 ('AML 6% vs 4.6%'), Dickinson 356 ('Futile', '12% AML').

Patient sums are 374, 166 and 606, total 1146. Row order is 5 > 4 > 2; enrolment order is 606 > 374 > 166, with shares of 52.9%, 32.6% and 14.5%. The early-terminated group moves from last to first while the other two keep their relative order, so this is a change of the leading group and not a full reversal. Removing the largest row (356) leaves 250 of 790 (31.6%) against 374 of 790 (47.3%). Removing the 250-patient row leaves 356 against 374. Each terminated trial alone is smaller than the five no-concern rows combined.

Boundaries: '# Pts' is total enrolment as printed, with no arm sizes. The Giagounidis safety cell gives a two-group figure, so the 606 includes comparison-group patients; these are weights on the review's labels, not event counts, event rates or comparative risks. The 6% vs 4.6% and 12% AML entries are not pooled or compared here. 'Early terminated' is a Comments entry; the Dickinson result is 'Futile', so the table does not attribute that termination to safety. The trials differ in agent, combination partner and MDS risk group, so the pooled enrolment has no clinical interpretation. The meta-analysis row (384) is left out because the table does not say which trials it pools: the six romiplostim primary rows sum to 445, and no subset of them sums to 384, so it is not a sum of listed rows and its overlap with them is unknown. The three-way grouping is this audit's reading of the Safety and Comments text.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.4084/mjhid.2018.046) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC6039085/)
