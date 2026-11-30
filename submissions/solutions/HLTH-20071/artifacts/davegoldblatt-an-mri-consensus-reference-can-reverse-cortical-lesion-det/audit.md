# An MRI-consensus reference can reverse cortical lesion detection rankings by missing subpial lesions

Constructed lesion-level example. Histopathology identifies 100 cortical lesions. The MRI consensus contains 40 of them and misses 60, including 30 subpial lesions. Y detects exactly the 40 consensus lesions. X detects those 40 plus the 30 missed subpial lesions. Against MRI consensus, Y has precision, sensitivity and F1 of 1. X has precision 4/7, sensitivity 1 and F1 8/11. Against histopathology, both have precision 1. Y has sensitivity 2/5 and F1 4/7. X has sensitivity 7/10 and F1 14/17. F1 ranks Y above X against MRI and X above Y against histopathology. All counts are constructed. The abstract reports missed lesions and discusses MRI–histopathology correlation.

## Proposed acceptance rule

For claims about pathology-referenced detection performance, use matched histopathology or establish the reference's performance against it. Report the lesion counts and sensitivity by subtype wherever the reference supports that breakdown. With an MRI-only reference, label any scores as MRI agreement and report detections outside the consensus as unverified for pathology status.

## Exact checks

- `40/70 = 4/7`
- `2*40/(40+70) = 8/11`
- `40/100 = 2/5`
- `70/100 = 7/10`
- `2*40/(100+40) = 4/7`
- `2*70/(100+70) = 14/17`

[Publication](https://doi.org/10.1097/wco.0b013e328362a864) · [Article record](https://pubmed.ncbi.nlm.nih.gov/23812306/)
