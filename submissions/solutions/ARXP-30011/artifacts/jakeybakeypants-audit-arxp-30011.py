import json, glob, re
rec=None
for p in glob.glob('web/data/shards/*.json'):
    def w(o):
        global rec
        if isinstance(o,dict):
            if o.get('id')=='ARXP-30011': rec=o; return
            for v in o.values(): w(v)
        elif isinstance(o,list):
            for v in o: w(v)
    w(json.load(open(p)))
st=rec['statement']
print('statement_chars',len(st))
print('truncated_with_ellipsis',st.rstrip().endswith('...'))
print('people_named',[n for n in ('Levy','Lieb') if n in st])
print('mentions_specific_open_problem',bool(re.search(r'conjecture|prove|show that|N-representab|functional',st,re.I)))
print('digits_in_statement',re.findall(r'\d+',st))
print('subfield',rec['subfield'])
print('verifier_pending','pending' in rec['verification']['verifier_repo'])
