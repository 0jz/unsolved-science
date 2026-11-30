# Lean 4 formalization of the 𝒜_k series (ARXC-30003)

This is a Lean 4 formalization of the merged proof by [@Brean0](https://github.com/Brean0) in [PR #317](https://github.com/Okidoki9903/unsolved-science/pull/317). That submission, and the Python checker that accompanies it, prove the claim for every integer `k ≥ 1`. The writeup labels the claim “Conjecture 6”; in arXiv:2608.24245v2, Conjecture 6 is the *general* compress-with-another statement, and the statement about the specific series `𝒜_k` is Conjecture 8. This file is about Conjecture 8 only.

The Lean development uses Lean 4.36.0 core only (no Mathlib, no `sorry`, no custom axioms, no `native_decide`). Kernel `decide` is used for the finite cases `k = 1, 2`.

## What is machine-checked

States of `𝒜_k` are the naturals `0 … 3k+5`; letters are `Bool` with `true = a`, `false = b`. Words act left to right. The maps `δa` and `δb` follow the paper’s case split, in the same order as `verify_arxc30003_conj6.py` from PR #317.

- `δa_lt`, `δb_lt`: both letters map `Q = {0,…,3k+5}` into itself, for every `k`.
- `wk_compresses` (every `k ≥ 1`): `w_k = (ba)^(k+2)(ab)^(k+2)` has length `4k+8 = 4n/3` and sends `q₀`, `q₂` and `q_{2k+5}` to the same state `q₂`.
- `conj8_k1`, `conj8_k2` (full statement for `k = 1, 2`, i.e. `n = 9, 12`): `𝒜_k` is synchronizing; no word of length `< 4k+8` compresses `q₀` with another state; and the only word of length `4k+8` that does is `w_k`, which compresses `q₀` with exactly `q₂` and `q_{2k+5}`.

The three theorems depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## What is not formalized

Synchronization (Part 1) and the lower bound / uniqueness (Part 2) are not formalized for arbitrary `k`. Those parts of the general-`k` argument remain in the merged Markdown proof and the independent Python checker of PR #317.

## References

- Marek Szykuła, *Synchronizing Automata: Open Problems*, [arXiv:2608.24245v2](https://arxiv.org/abs/2608.24245v2)
- [@Brean0, PR #317](https://github.com/Okidoki9903/unsolved-science/pull/317)
