import json, glob
rec=None
for f in glob.glob('web/data/shards/*.json'):
    def w(o):
        global rec
        if isinstance(o,dict):
            if o.get('id')=='PHYS-21088': rec=o; return
            for v in o.values(): w(v)
        elif isinstance(o,list):
            for v in o: w(v)
    w(json.load(open(f)))
st=rec['statement']
import re
nums=re.findall(r'\d+(?:\.\d+)?',st)
kw=['polymer','aging','ageing','glass','relaxation','modulus','nanocomposite','temperature','Tg']
hit=[k for k in kw if k.lower() in st.lower()]
print('statement_chars',len(st))
print('numeric_tokens',nums)
print('domain_keywords_in_statement',hit)
print('title_mentions_aging', 'aging' in rec['title'].lower())
print('quantitative_criterion_present', any(t in st.lower() for t in ['threshold','exponent','>=','<=']))
print('verifier',rec['verification']['adapter'],'sources',len(rec['sources']))
