import json, re
d = json.load(open('web/data/shards/formal-sciences.json'))
L = d if isinstance(d, list) else next(v for v in d.values() if isinstance(v, list))
p = next(x for x in L if x['id'] == 'ARXC-30101')
s = p['statement']
low = s.lower()
r = dict(
    chars=len(s),
    truncated=s.rstrip().endswith('...'),
    numbers=re.findall(r'\d+(?:\.\d+)?', s),
    section_numbers=len(re.findall(r'\b\d\.\s', s)),
    rate_terms=[w for w in ['error','rate','bound','n^','epsilon','constant','sobolev','theorem'] if w in low],
    verifier=p['verification']['adapter'],
)
print(json.dumps(r, indent=1))
