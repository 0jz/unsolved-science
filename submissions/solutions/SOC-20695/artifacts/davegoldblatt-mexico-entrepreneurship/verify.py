from pathlib import Path
import csv, math
with Path(__file__).with_name('cells.csv').open() as stream:
    cells={r['bucket']:[int(r['PWGTP'+(str(k) if k else '')]) for k in range(81)] for r in csv.DictReader(stream)}
def report(label, statistic):
    estimates=[statistic({b:w[k] for b,w in cells.items()}) for k in range(81)]
    main=estimates[0]
    se=math.sqrt(4/80*sum((r-main)**2 for r in estimates[1:]))
    print(label,'estimate',round(main,4),'replicate SE',round(se,4))


def rate(c,g,types):
 return 100*sum(c[g+'.'+t] for t in types)/sum(v for b,v in c.items() if b.startswith(g+'.'))
for g in ('degree','other'):
 for types in [('inc',),('uninc','inc')]:report(g+' '+','.join(types)+' (%)',lambda c:rate(c,g,types))
report('Change in degree minus nondegree gap when dropping unincorporated (pp)',lambda c:rate(c,'other',['uninc'])-rate(c,'degree',['uninc']))
