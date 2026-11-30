import json, re
d = json.load(open('web/data/shards/physical-sciences.json'))
L = d if isinstance(d, list) else next(v for v in d.values() if isinstance(v, list))
p = next(x for x in L if x['id'] == 'ARXP-30053')
s = p['statement']
low = s.lower()
r = dict(
    chars=len(s),
    truncated=s.rstrip().endswith('...'),
    numbers=re.findall(r'\d+(?:\.\d+)?', s),
    quantity_terms=[w for w in ['raa','r_aa','gev','tev','mb','fm','gev/c','sigma','uncertainty','threshold','at least'] if re.search(r'\b'+re.escape(w)+r'\b', low)],
    review_terms=[w for w in ['review','challenges','results','open problems','discussing'] if w in low],
    verifier=p['verification']['adapter'],
)
print(json.dumps(r, indent=1))
