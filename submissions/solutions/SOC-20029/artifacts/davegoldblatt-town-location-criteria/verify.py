from fractions import Fraction as F
q=lambda a,b:sum((x-y)**2 for x,y in zip(a,b))
towns=[(0,0),(4,0),(3,2),(0,2)]
assert [q((2,1),a) for a in towns]==[5,5,2,5]
p=(F(12,7),F(8,7))
def along(a,b,t):return tuple(x+t*(y-x) for x,y in zip(a,b))
assert p==along(towns[0],towns[2],F(4,7))==along(towns[1],towns[3],F(4,7))
second=[(5,0),(0,5),(-5,0),(3,-4)]
assert {q((0,0),v) for v in second}=={25} and q(second[0],second[2])!=q(second[1],second[3])
print('First fixture squared distances at bisector candidate:',[q((2,1),a) for a in towns])
print('Distance minimizer:',str(p[0]),str(p[1]),'; second fixture common radius: 5')
