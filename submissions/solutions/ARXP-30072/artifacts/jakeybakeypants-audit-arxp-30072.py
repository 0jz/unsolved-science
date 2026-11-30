import json, glob, re
rec=None
for p in glob.glob('web/data/shards/*.json'):
    def w(o):
        global rec
        if isinstance(o,dict):
            if o.get('id')=='ARXP-30072': rec=o; return
            for v in o.values(): w(v)
        elif isinstance(o,list):
            for v in o: w(v)
    w(json.load(open(p)))
st=rec['statement']
eqs=[e for e in ('NLS','NLKG','NLW') if e in st]
print('statement_chars',len(st))
print('truncated_with_ellipsis',st.rstrip().endswith('...'))
print('equation_families_named',eqs)
print('mentions_specific_open_problem', bool(re.search(r'conjecture|prove that|show that',st,re.I)))
print('digits_in_statement',re.findall(r'\d+',st))
print('field',rec['field'],'/',rec['subfield'])
print('verifier_pending', 'pending' in rec['verification']['verifier_repo'])
