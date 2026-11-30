"""Reduce all late first hits in Recamán’s sequence to a diagonal crossing test

Let m>0 still be absent before step n. If n>m an addition a_(n−1)+n cannot equal m. A subtraction equals m exactly when a_(n−1)−n=m; positivity and absence make it the mandatory move. Thus, for every m, after inspecting its first m steps its entire remaining first-hit question is equivalent to the occurrence of m among the future differences a_(n−1)−n. This permits many missing-target tests in one forward traversal and accounts for repeated values produced by addition. The program checks the equivalence on first hits through step 200,000 and reports still-unseen small integers; it does not infer perpetual absence.

Run with Python 3.10 or later.
"""

seen={0};first={0:0};a=0;repeat=None;late=0
for n in range(1,200001):
    diagonal=a-n
    old=diagonal in seen
    nxt=diagonal if diagonal>=0 and not old else a+n
    if nxt not in seen:
        first[nxt]=n
        if n>nxt:
            assert diagonal==nxt and not old
            late+=1
    elif repeat is None:repeat=(n,nxt)
    seen.add(nxt);a=nxt
    assert a%2==(n*(n+1)//2)%2
assert repeat==(24,42)
print("Late first hits:",late,"first repeated term:",repeat,"missing through 1000:",[n for n in range(1,1001) if n not in seen][:30])
