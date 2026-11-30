arm=[841,8,4,486,11,1146]; U=2478
D=sum(arm)-U
def capacity(t):return sum(min(t,x) for x in arm)-t
low=next(t for t in range(1,D+1) if capacity(t)>=D)
def check(shared):
 counts=[sum(i in r for r in shared) for i in range(6)]
 single=[a-b for a,b in zip(arm,counts)]
 assert min(single)>=0 and sum(single)+len(shared)==U
 assert all(len(r)>=2 for r in shared)
 return len(shared)
assert low==4 and D==18
assert check([set(range(6))]*3+[{0,1,3,5}])==low
assert check([{0,5}]*D)==D
print('Excess memberships:',D,'distinct records retrieved by >=2 arms:',low,'through',D)
