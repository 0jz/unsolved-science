# MATH-10024 — Circulant sign matrices

Let n ≥ 1 and let v be an integer vector indexed by Fin n. Each entry is 1 or −1. Set H = Matrix.circulant v, so Hᵢⱼ = v(i − j) with indices taken modulo n. Assume H Hᵀ = n I and write s = ∑ᵢ v(i).

1. **Row sum and square order — proved.** Every row and column of H sums to s because its indices permute Fin n. Sum one row of H Hᵀ and interchange the two finite sums. Each inner sum is a column sum of H, so the result is s times the chosen row sum, or s². The same row of n I sums to n. Thus s² = n. The theorem `rowSum_sq` also works for arbitrary integer entries.
2. **Divisibility by four — proved.** For n ≥ 2, rows 0 and 1 have dot product zero. Each agreeing column contributes 1 and each disagreeing column contributes −1. Hence n is twice the number of disagreements, as formalized in `order_even`. Since n = s², evenness forces |s| to be even. The theorem `four_dvd_order` obtains 4 ∣ n for n > 2 from the factorization below.
3. **Order of the form 4u² — proved.** In `order_four_times_square`, take t = |s|. If t were odd, then t² would have remainder 1 modulo 2. Thus t = 2u for some natural number u, giving n = 4u².
4. **Examples — proved.** The generating vectors [1] and [−1, 1, 1, 1] satisfy the sign condition and the full matrix identity. Both verifications use kernel `decide`. The optional order-16 exclusion was not attempted. The general conjecture remains open.

## Final checker output

```text
[PASS] CirculantHadamard.lean
   - axiom audit passed on 16 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
```

## Provenance
Produced with the Codex CLI (model gpt-6.2-astra); independently re-checked with `tools/lean_check.py`. All results are classical (Ryser; Turyn 1965 for the stronger 4u^2, u odd, non-prime-power form); no novelty is claimed.
