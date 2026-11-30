from fractions import Fraction as F
rows={'31':(3,2,6824),'32':(13,7,6027),'33':(13,8,6405),'all':(10,6,6346)}
for k,(a,g,r) in rows.items():print(k,'ratio of medians minus mean firm success (pp):',round(float(100*F(g,a)-F(r,100)),3))
order=lambda f:sorted(['31','32','33'],key=lambda k:f(*rows[k]),reverse=True)
print('Industry ranks by ratios and mean firm success:',order(lambda a,g,r:F(g,a)),order(lambda a,g,r:r))
firm=[(1,1),(9,0)]
assert sum(F(g,a) for a,g in firm)/2==F(1,2) and F(sum(g for a,g in firm),sum(a for a,g in firm))==F(1,10)
