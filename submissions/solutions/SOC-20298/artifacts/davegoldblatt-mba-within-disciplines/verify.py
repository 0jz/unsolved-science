from fractions import Fraction as F
rows={'Accounting':(126,1),'Ethics':(60,5),'Careers':(46,0),'Communication':(79,2),'Consulting':(97,4),'Data analytics':(116,2),'Economics':(129,7),'Entrepreneurship':(50,2),'Finance':(176,6),'People management':(216,10),'ICT':(41,14),'International business':(88,15),'Marketing':(125,2),'Operations':(108,3),'Other':(116,4),'Strategy':(115,7)}
assert sum(t for t,n in rows.values())==1688 and sum(n for t,n in rows.values())==84
rates={k:F(n,t) for k,(t,n) in rows.items()}
print('Leaders by count:',sorted(rows,key=lambda k:rows[k][1],reverse=True)[:2])
print('Leaders by within-discipline percentage:',[(k,round(100*float(rates[k]),2)) for k in sorted(rates,key=rates.get,reverse=True)[:2]])
print('Entry-weighted vs discipline-weighted percent:',round(8400/1688,3),round(float(100*sum(rates.values())/len(rates)),3))
