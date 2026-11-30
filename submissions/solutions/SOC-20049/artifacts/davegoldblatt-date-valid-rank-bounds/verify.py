from fractions import Fraction as F
n = 281
def counts(percentage):
    return [k for k in range(n+1) if abs(100*F(k,n)-percentage)<F(1,20)]
assert counts(F('81.1')) == [228] and counts(F('97.2')) == [273]
middle = 273-228
lo, hi = (228+F(middle,10))/n, (228+F(middle,2))/n
print('Rank 1 / 2–10 / outside ten:',228,middle,n-273)
print('MRR@10 range',f'{float(lo):.6f}', f'{float(hi):.6f}')
print('Untruncated MRR upper endpoint', f'{float(hi+F(8,11*n)):.6f}')
