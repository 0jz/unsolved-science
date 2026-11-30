import json
d=json.load(open('web/data/shards/physical-sciences.json')); L=d if isinstance(d,list) else d.get('problems',[])
p=[x for x in L if x.get('id')=='ARXP-30063'][0]
s=p['statement']
print('statement_chars',len(s),'truncated',s.endswith('...'))
print('year',p['publication_year'],'sources',len(p['sources']))
print('exact_quantity_in_statement',any(c.isdigit() for c in s))
print('adapter',p['verification']['adapter'])
