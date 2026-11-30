# A role-number reversal in two English PropBank frames

Consider a single sale told from opposite perspectives: “Eva bought the vase from Leo” and “Leo sold the vase to Eva.” The primary PropBank entries define buy.01 as buyer (0), thing bought (1), seller (2), and sell.01 as seller (0), thing sold (1), buyer (2). Their FrameNet links also name buyer, goods and seller for these three arguments. Matching by number identifies Eva with Leo in both person slots. Matching by participant roles fixes the correspondence as 0→2, 1→1, 2→0.

This check uses two English frames pinned to the same repository revision and a constructed event. It tests one direction of an annotation conversion and does not estimate cross-lingual error rates. The earlier audit measured label-transfer accuracy using Polish and Vietnamese corpora.

## Reproduce

Run with Python 3.

```python
buy = {0:"Eva",1:"vase",2:"Leo"}
sell = {0:"Leo",1:"vase",2:"Eva"}
print("same-number matches:",sum(buy[i]==sell[i] for i in buy),"/",len(buy))
print("aligned slots:",[(i,j) for i,x in buy.items() for j,y in sell.items() if x==y])
```

Output:

```text
same-number matches: 1 / 3
aligned slots: [(0, 2), (1, 1), (2, 0)]
```

[Recent developments and open questions in the field of semantic roles](https://doi.org/10.1075/sl.38.3.01kit) · [PropBank buy.01, fixed revision](https://github.com/propbank/propbank-frames/blob/c66e0ccf28b53f00051b187db83e937b5bee2e32/frames/buy.xml) · [PropBank sell.01, same revision](https://github.com/propbank/propbank-frames/blob/c66e0ccf28b53f00051b187db83e937b5bee2e32/frames/sell.xml) · [Earlier cross-lingual audit](https://github.com/Okidoki9903/unsolved-science/pull/169)
