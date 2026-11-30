# CS-10004.M2 — A conditional barrier for the factoring threshold language

Under the **randomized integer-factorization hardness assumption**, the threshold language from CS-10004.M1 has no uniform classical bounded-error randomized polynomial-time decider. The assumption used here is worst-case search hardness: there is no uniform randomized classical algorithm that runs in time polynomial in the binary input length and returns a proper factor of every composite input with probability at least two thirds. Finding a proper factor is the standard splitting formulation of integer factorization. This milestone extends the deterministic reduction described in M1 with a Lean-checked adaptive error bound and explicit query and cost bounds. [CS-10004.M1](https://github.com/Okidoki9903/unsolved-science/pull/699) · [Handbook of Applied Cryptography, §3.2, Remark 3.5](https://cacr.uwaterloo.ca/hac/about/chap3.pdf)

## Reduction

For `n ≥ 2`, ask whether a proper divisor `d` satisfies `2 ≤ d ≤ k`. Treat a threshold at least `n` as affirmative. This makes the first affirmative threshold equal to the least prime divisor even when `n` is prime. Binary search on `[2,n]` returns that divisor after at most `b` comparisons, where `b` is the bit length of `n`. Each threshold has at most `b` bits. Only the supplied decider answers the threshold queries.

Suppose a randomized decider answers every query correctly with probability at least two thirds in polynomial time. Independent majority repetitions reduce the error probability for each fixed query to at most `1/(3b)` in `O(log(b + 1))` repetitions by Hoeffding's inequality. To analyze the adaptive search, fix `n` and consider the at most `b` thresholds that would be queried if all replies were correct. If the noisy decider agrees with the exact answers on those thresholds, its execution follows the same path. A union bound over the fixed thresholds therefore gives failure probability at most one third. The same seed can be reused across comparisons by giving it independent random blocks for the repetitions within each comparison. This realizes the finite-seed model in the Lean proof.

The binary search uses fixed-width addition, halving, comparison, increment and scanning, each with linear overhead per round on a multitape bit machine. The cost bound treats each threshold decision as a separately charged subroutine; its polynomial bound can include amplification and conversion to the canonical paired binary input from M1. If every call costs at most `C (b + bits(k) + 1)^d` and the search overhead is bounded by `H (b + 1)^2`, Lean proves a total bound of `(H + C 2^d) (b + 1)^(d + 2)`. Since an output equal to the least prime divisor is a proper factor on each composite input, a bounded-error polynomial-time decider would violate the stated assumption.

## Checked theorems

- `recover_correct` proves exact recovery from correct threshold answers.
- `recover_query_bounds` proves the comparison count and bit-width bounds.
- `recovery_cost_bound` proves the polynomial cost transfer with the stated overhead envelope.
- `recovery_errors_card_le` bounds the bad seeds by `b` times the worst fixed-query error count. `recovery_two_thirds` gives the corresponding success guarantee for a uniform finite seed source.
- `recovered_factor` proves the returned least divisor is prime and proper on composite inputs.

The Lean artifact checks the arithmetic reduction, accounting and finite-seed error transfer. The use of a multitape bit machine, majority amplification, and the factoring hardness assumption are the mathematical interpretation of those theorems.

## Reproduce the check

```bash
python tools/lean_check.py --require-compile submissions/solutions/CS-10004/artifacts/aghilliotti-randomized-threshold-barrier/FactoringBarrier.lean
```
