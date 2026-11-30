from pathlib import Path
import csv, math
with Path(__file__).with_name('cells.csv').open() as stream:
    cells={r['bucket']:[int(r['PWGTP'+(str(k) if k else '')]) for k in range(81)] for r in csv.DictReader(stream)}
def report(label, statistic):
    estimates=[statistic({b:w[k] for b,w in cells.items()}) for k in range(81)]
    main=estimates[0]
    se=math.sqrt(4/80*sum((r-main)**2 for r in estimates[1:]))
    print(label,'estimate',round(main,4),'replicate SE',round(se,4))


def rate(c,g):return 100*c[g+'.yes']/(c[g+'.yes']+c[g+'.no'])
for g in ['foster','bio']:report(g+' hearing difficulty (%)',lambda c:rate(c,g))
report('foster minus biological child (pp)',lambda c:rate(c,'foster')-rate(c,'bio'))
