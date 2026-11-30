from fractions import Fraction as F
feedback=list(map(F,['81.20','91.33','93.86','94.95']))
control=list(map(F,['71.34','75.68','70.70','72.57']))
gaps=[a-b for a,b in zip(feedback,control)]
assert gaps[-1]-gaps[0]==F('12.52')
pooled=100*F('15.17')/(F('15.17')+F('3.57'))
assert abs(pooled-feedback[0])>F('0.2')
print('Four percentage-point gaps:',*[float(x) for x in gaps])
print('Endpoint contrast: 12.52 pp; feedback interview 1 ratio of counts:',round(float(pooled),3),'vs 81.20%')
