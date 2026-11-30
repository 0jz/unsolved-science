import json, re
d = json.load(open('web/data/shards/formal-sciences.json'))
L = d if isinstance(d, list) else next(v for v in d.values() if isinstance(v, list))
p = next(x for x in L if x['id'] == 'ARXC-30145')
s = p['statement']
low = s.lower()
r = dict(
    chars=len(s),
    truncated=s.rstrip().endswith('...'),
    numbers=re.findall(r'\d+(?:\.\d+)?', s),
    metric_terms=[w for w in ['shd','f1','precision','recall','auc','accuracy','benchmark','dataset','threshold','at least'] if w in low],
    open_question_terms=[w for w in ['open problems','yet','limited impact','case study'] if w in low],
    verifier=p['verification']['adapter'],
)
print(json.dumps(r, indent=1))
