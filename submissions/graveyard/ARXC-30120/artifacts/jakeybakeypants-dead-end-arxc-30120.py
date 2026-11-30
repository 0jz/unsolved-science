import json, re
d = json.load(open('web/data/shards/formal-sciences.json'))
L = d if isinstance(d, list) else next(v for v in d.values() if isinstance(v, list))
p = next(x for x in L if x['id'] == 'ARXC-30120')
s = p['statement']
r = dict(
    chars=len(s),
    truncated=s.rstrip().endswith('...'),
    numbers=re.findall(r'\d+(?:\.\d+)?', s),
    threshold_words=[w for w in ['accuracy','WER','F1','BLEU','NDCG','MRR','benchmark','dataset','metric','at least','below','above'] if w.lower() in s.lower()],
    open_question_words=[w for w in ['open problems','challenges','opportunities','discuss','list'] if w in s.lower()],
    verifier=p['verification']['adapter'],
)
print(json.dumps(r, indent=1))
