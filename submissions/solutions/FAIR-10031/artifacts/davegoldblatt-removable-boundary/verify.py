from itertools import product
def split(values):
    total=sum(values);before=0
    if total==0:return 0,None
    for j,v in enumerate(values):
        if 2*(before+v)>=total:
            return (j if total-2*before<=2*(before+v)-total else j+1),j
        before+=v
checked=0
for m in range(1,8):
    for a in product(range(4),repeat=m):
        s,g=split(a);left=sum(a[:s]);right=sum(a[s:])
        if left!=right:
            assert abs(left-right)<=a[g] and ((g<s)==(left>right))
            assert g in (s-1,s)
        checked+=1
print('Cutter profiles checked:',checked,'; [2,7,1] returns (prefix length, zero-based witness):',split([2,7,1]))
