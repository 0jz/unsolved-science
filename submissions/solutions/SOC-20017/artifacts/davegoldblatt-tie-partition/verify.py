"""Anonymous three-candidate Bucklin profiles and all nonempty bipartitions."""
from itertools import combinations_with_replacement, permutations
from functools import lru_cache

orders = tuple(permutations('ABC'))


@lru_cache(None)
def winners(votes, candidates):
    if not candidates:
        return ()
    ranks = [tuple(c for c in orders[i] if c in candidates) for i in votes]
    for level in range(1,len(candidates)+1):
        score = {c:sum(c in r[:level] for r in ranks) for c in candidates}
        high = max(score.values())
        if 2*high > len(votes):
            return tuple(c for c in candidates if score[c] == high)
    raise ValueError('empty electorate')


def possible(votes):
    # Work modulo swapping the two parts by keeping voter 0 on the first side.
    options = {'TP':{},'TE':{}}
    for mask in range(1,(1<<len(votes))-1,2):
        parts = [tuple(v for j,v in enumerate(votes) if ((mask>>j)&1) == side) for side in (1,0)]
        prelim = [winners(g,tuple('ABC')) for g in parts]
        for mode in options:
            promoted = sorted({c for win in prelim if mode=='TP' or len(win)==1 for c in win})
            final = winners(votes,tuple(promoted))
            if len(final)==1:
                options[mode].setdefault(final[0], parts)
    return options


if __name__ == '__main__':
    for n in range(2,6):
        counts = {'TP':0,'TE':0}
        example = {}
        for v in combinations_with_replacement(range(6),n):
            if winners(v,tuple('ABC')) == ('A',):
                continue
            result = possible(v)
            for mode,other in [('TE','TP'),('TP','TE')]:
                if 'A' in result[mode] and 'A' not in result[other]:
                    counts[mode] += 1
                    example.setdefault(mode,(v,result[mode]['A']))
        assert counts == {'TP':0,'TE':{2:0,3:2,4:6,5:14}[n]}
        print('voters',n,counts,example)
    assert winners((0,3,5),tuple('ABC')) == ('B',)
    assert winners((3,5),tuple('ABC')) == ('B','C')
    witness = possible((0,3,5))
    assert 'A' in witness['TE'] and 'A' not in witness['TP']
    # No pair of singleton first-round electorates can differ under TP and TE.
    assert all(possible(v)['TE']==possible(v)['TP'] for v in combinations_with_replacement(range(6),2))
