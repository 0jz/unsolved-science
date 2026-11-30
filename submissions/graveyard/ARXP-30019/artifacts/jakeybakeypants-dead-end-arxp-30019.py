import json
d=json.load(open('web/data/shards/physical-sciences.json')); L=d if isinstance(d,list) else d.get('problems',[])
p=[x for x in L if x.get('id')=='ARXP-30019'][0]
s=p['statement']
print('statement_chars',len(s),'truncated',s.endswith('...'))
print('digits_in_statement',sum(c.isdigit() for c in s))
print('sources',len(p['sources']),'year',p['publication_year'])
print('adapter',p['verification']['adapter'])
