"""Compress decimal reverse-and-add orbits after their first even-length term

If rev(n) reverses the canonical decimal digits of n, then rev(n)≡(−1)^(L−1)n mod 11 for digit length L, by 10≡−1 mod 11. Leading zeros in the reversed string have no effect. Hence n+rev(n) is a multiple of 11 whenever L is even; all subsequent terms stay multiples of 11 regardless of length. Once inside this invariant set write n=11q and iterate q→q+rev(11q)/11, testing the decimal digits of 11q for palindromicity. The checker compares both orbits exactly for the 196 trajectory and verifies a terminating positive control. Odd-length multiples of 11 can be palindromes (121), so the invariant alone cannot establish a Lychrel number.

Run with Python 3.10 or later.
"""

def rev(n):return int(str(n)[::-1])
for n in range(1,100000):
    assert (rev(n)-(-1)**(len(str(n))-1)*n)%11==0
n=196
while n%11:n+=rev(n)
q=n//11
for k in range(1000):
    assert n==11*q and n!=rev(n) and rev(11*q)%11==0
    q+=rev(11*q)//11
    n+=rev(n)
assert 47+rev(47)==121 and rev(121)==121
print("196: 1000 exact quotient steps; 47 reaches palindrome 121.")
