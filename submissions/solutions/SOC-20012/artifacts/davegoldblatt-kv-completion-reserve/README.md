# Exact KV-memory reserve for completing a batch without eviction

The LLM queueing paper stresses that active inference requests can have growing key-value caches. Consider a fixed admitted batch, without speculative decoding, external arrivals, preemption savings or shared cache blocks. Request i holds aᵢ and needs a further bᵢ at its peak before releasing its entire cache at completion.

For an order π, the needed initial free reserve is max(0,max_j[bπj−sum of previously released a]). After any completion the free reserve gains its original holding. Interchanging an inverted adjacent pair (larger b before smaller b) preserves feasibility at a given reserve, since the smaller request is already runnable and releases nonnegative memory. Thus ascending b attains the minimum, an application of the safe-sequence argument in the banker’s algorithm.

This is a deterministic one-resource admission test with known peak demand and incremental allocation. Latency, throughput, uncertain token lengths and concurrent batching efficiency require additional assumptions.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Permutations verified for 625 four-request batches; example capacity: 10
```

[Source 1](https://www.cs.utexas.edu/~EWD/transcriptions/EWD01xx/EWD123.html) · [Source 2](https://doi.org/10.1287/stsy.2025.0106)
