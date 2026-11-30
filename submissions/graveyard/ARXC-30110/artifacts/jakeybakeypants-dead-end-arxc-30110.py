import json,glob
for f in glob.glob('web/data/shards/*.json'):
    d=json.load(open(f)); L=d if isinstance(d,list) else d.get('problems',[])
    for p in L:
        if p.get('id')=='ARXC-30110':
            s=p['statement']
            print('statement_chars',len(s),'ends_truncated',s.endswith('...'))
            print('mentions_82_problems','82 unresolved problems' in s)
            print('concrete_math_claim_in_entry', any(k in s.lower() for k in ('conjecture','prove that','theorem')))
            print('verifier_repo',p['verification']['verifier_repo'])
            print('sources',len(p['sources']))
