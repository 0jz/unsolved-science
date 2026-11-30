# Minimum opening cost for a stable shared facility serving three clients on a line

The cooperative location-game survey studies allocating the cost of facilities requested by groups. Here each nonempty coalition can locate one facility at its own median, paying opening fee F plus total distance to its clients.

The grand cost is F+a+b. The collocated singleton at one end and the other two together can instead pay 2F plus their distance. Considering both end-singleton splits yields F≥a and F≥b. Conversely charge (a,F,b) to left, middle and right. Each singleton can afford its charge when F≥max(a,b); each adjacent pair exactly meets its stand-alone cost and the outer pair can afford its joint charge.

The threshold is for three unweighted clients, absolute distance and one opening fee per coalition. It does not require equal charges or claim a solution for arbitrary location games.

Run `python3 verify.py` in this directory. The reproducible output is

```text
96 fee/location triples; for (−2,0,5) the minimum opening fee is 5 and charges are (2,5,5).
```

[Source 1](https://doi.org/10.1142/s021919891340015x)
