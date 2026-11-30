# A three-person entry in the Greek list of the Seventy

The pinned First1KGreek edition of the index attributed to Dorotheus has 84 TEI div elements with subtype section. These include introductory and other matter. The labels 1 through 68 are present. In the opening paragraph of section 68 the Greek ordinals ξηʹ, ξθʹ, οʹ precede Aristarchus, Pudens and Trophimus together. The passage expressly calls them three. Thus the last numbered TEI section of this sequence is 68, while its last three written ordinals are 68, 69 and 70.

Conversely, sections A4 and A4a both open with John and the fourth ordinal. The second is bracketed in this edition. Counting both as distinct subjects would overcount. The observations concern this edited digital text; they do not establish the number of independent manuscripts or identify the historical author. Guignard's article surveys the underlying traditions. Prior work in PR 890 studies leakage across manuscript-family holdouts.

To reproduce with Python's standard library, download the linked XML and run the following from its directory:

```python
import xml.etree.ElementTree as ET
from pathlib import Path

root = ET.parse(next(Path('.').glob('tlg1750.tlg004.1st1K-grc1.xml')))
ns = {'t': 'http://www.tei-c.org/ns/1.0'}
sections = root.findall('.//t:div[@subtype="section"]', ns)
print(len(sections))
for section in sections:
    if section.get('n') in {'68', 'A4', 'A4a'}:
        p = section.find('t:p', ns)
        print(section.get('n'), ' '.join(''.join(p.itertext()).split())[:105])
```

[Catalog source](https://doi.org/10.1515/zac-2016-0045) · [Guignard's research abstract](https://pinakes-dev.irht.cnrs.fr/notices/bibliographie/AGYZJ5R4/) · [First1KGreek pinned XML, Schermann edition](https://raw.githubusercontent.com/OpenGreekAndLatin/First1KGreek/ed91552c52530c8f5a3ddf2dd767e899372a804c/data/tlg1750/tlg004/tlg1750.tlg004.1st1K-grc1.xml) · [Earlier mixed-witness holdout audit](https://github.com/Okidoki9903/unsolved-science/pull/890)
