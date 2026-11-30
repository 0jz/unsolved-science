"""Determine the least winning dimension at width three by minimax and a forced-threat strategy

Use full geometric winning lines on {0,1,2}^d: each varying coordinate runs straight across the board in either orientation; other coordinates remain fixed. Endpoints therefore have a coordinatewise integral midpoint, and each varying coordinate differs by two. At dimension one or two exhaustive minimax evaluates a win immediately, a full board as a draw, and every other node by the negated maximum value available to the opponent. Both boards draw under optimal play.

In three dimensions X starts at the center. The checker establishes a winning continuation against every first O reply by searching forcing moves. On X's turn an immediate X win succeeds. Two immediate O threats doom the branch. A single O threat restricts X's move to its blocking square. Next consider only X moves creating at least one winning threat. Two distinct winning squares force victory; one winning square forces O to cover it, since O has no immediate win after X's block. The remaining response tree decreases the search depth, so a successful branch certifies victory regardless of any failure of the restricted search to detect other wins. This proves that three is the first winning dimension at width three.

Run with Python 3.10 or later.
"""

from functools import cache
from itertools import product,combinations
def board(d):
    cells=list(product(range(3),repeat=d));index={x:i for i,x in enumerate(cells)}
    lines=[]
    for i,j in combinations(range(len(cells)),2):
        a,b=cells[i],cells[j]
        if any((s+t)%2 for s,t in zip(a,b)):continue
        mid=tuple((s+t)//2 for s,t in zip(a,b))
        lines.append((1<<i)|(1<<j)|(1<<index[mid]))
    return (1<<len(cells))-1,lines
def bits(m):
    while m:
        b=m&-m;yield b;m^=b
def threats(a,b,lines):
    result=0
    for line in lines:
        if not line&b and (a&line).bit_count()==2:result |= line&~a
    return result
for d in (1,2):
    full,lines=board(d)
    @cache
    def value(a,b):
        if any(b&l==l for l in lines):return -1
        return max((-value(b,a|s) for s in bits(full&~(a|b))),default=0)
    assert value(0,0)==0
full,lines=board(3)
assert len(lines)==49
@cache
def force(x,o,depth):
    if threats(x,o,lines):return True
    if not depth:return False
    t=threats(o,x,lines)
    if t.bit_count()>1:return False
    for s in bits(t or (full&~(x|o))):
        after=x|s;w=threats(after,o,lines)
        if w.bit_count()>1 or (w and force(after,o|w,depth-1)):return True
    return False
center=1<<13
for reply in bits(full^center):
    assert force(center,reply,5)
print("Widths fixed at 3: draw, draw, first-player win in dimensions 1, 2, 3.")
