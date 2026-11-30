# Exact finite-query minimax risk for two noisy root locations

The stochastic root-finding survey treats functions accessible through noisy simulations. Consider simulators returning x−Y on input x, with independent Y distributed as Bernoulli(theta) and an unknown theta in {0,q}. The unique root of the mean function is theta.

Each answer reveals the Bernoulli draw, regardless of x. Under theta=0 the all-zero draw sequence is certain. Under theta=q it occurs with probability a=(1−q)^m, and any nonzero draw identifies q. If the algorithm chooses q with probability p after all-zero draws, its two risks are at least p and a(1−p). Equalizing them gives the stated minimax risk. Choosing q after any observed one attains it. The bound also applies to locating the root within radius strictly less than q/2.

The proof assumes independent simulator draws and known q. It makes no claim about arbitrary simulators or additional variance-reduction oracles.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Exact worst-case risk, q=.1 and five queries: 59049/159049
Smallest query count for 5% worst-case risk at q=.01: 293
```

[Source 1](https://doi.org/10.1145/1921598.1921603)
