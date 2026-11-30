# Question 5.8 of arXiv:1410.1673 has answer NO: zero entropy and (Ch1) force (Ch)

Source: H. El Abdalaoui, J. Kulaga-Przymus, M. Lemanczyk, T. de la Rue, *The Chowla and the Sarnak conjectures
from ergodic theory point of view*, arXiv:1410.1673.

## The problem, as stated

> **Question 5.8.** Does there exist z ∈ {−1, 0, 1}^{N*} with h_top(z) = 0, for which (Ch) fails but that
> satisfies (Ch1)?

Definitions used.

* (Ch): for each choice of 1 ≤ a_1 < ... < a_r, r ≥ 0, and i_s ∈ {1, 2} not all equal to 2,
  (1/N) Σ_{n≤N} z^{i_0}(n) z^{i_1}(n+a_1) ... z^{i_r}(n+a_r) → 0.
* (Ch1): for each choice of 1 ≤ a_1 < ... < a_r, r ≥ 0,
  (1/N) Σ_{n≤N} z(n) z(n+a_1) ... z(n+a_r) → 0. (r = 0 says the mean of z tends to 0.)
* h_top(z) = lim_{n→∞} (1/n) log p_n(z), where p_n(z) is the number of n-blocks that appear in z.

## Answer

**No such z exists.** Precisely:

> **Theorem.** Let z ∈ {−1,0,1}^{N*} satisfy (Ch1). Put d = limsup_N (1/N) #{n ≤ N : z(n) ≠ 0}.
> Then h_top(z) ≥ (d/2) log 2. If h_top(z) = 0 then d = 0 and z satisfies (Ch).

So a zero-entropy z satisfying (Ch1) always satisfies (Ch), and the requested z cannot exist.

## Proof

**Step 1: d = 0 implies (Ch).** Every product z^{i_0}(n) ... z^{i_r}(n+a_r) with i_s ∈ {1,2} has absolute value
at most 1[z(n) ≠ 0]. So the averages in (Ch) are bounded by (1/N) #{n ≤ N : z(n) ≠ 0}, which tends to 0 when d = 0.
Hence, once d = 0, (Ch) holds. This is the only place (Ch) is used; the rest assumes only (Ch1).

**Step 2: a frequency bound from (Ch1).** Fix ℓ ≥ 1 and a word v ∈ {−1,0,1}^ℓ. Let S = {j ∈ {0,...,ℓ−1} : v_j ≠ 0}
and s = |S|. For n ≥ 1 put

  Φ_n = ∏_{j∈S} (1 + v_j z(n+j)).

Each factor lies in {0, 1, 2}, and it equals 2 exactly when z(n+j) = v_j. So Φ_n ≥ 0 and

  Φ_n ≥ 2^s · 1[ z(n+j) = v_j for all j ∈ {0,...,ℓ−1} ]   (the block of z at n equals v)    (1)

(if the block equals v then every factor is 2; if S = ∅ the product is 1 and (1) is trivial).
Expanding the product gives Φ_n = Σ_{A⊆S} v_A ∏_{j∈A} z(n+j), with v_A = ∏_{j∈A} v_j. The term A = ∅ is 1.
For A = {b_0 < b_1 < ... < b_r} ≠ ∅ put m = n + b_0 and a_i = b_i − b_0. The summand is
z(m) z(m+a_1) ... z(m+a_r). Summing over n ≤ N means summing over m in [1+b_0, N+b_0], which differs from
[1, N] by at most 2 b_0 terms, each of absolute value at most 1. By (Ch1),
(1/N) Σ_{n≤N} ∏_{j∈A} z(n+j) → 0. There are at most 2^ℓ sets A, so

  (1/N) Σ_{n≤N} Φ_n → 1.

Together with (1) this gives, for every word v of length ℓ,

  limsup_N (1/N) #{n ≤ N : block of z at n equals v} ≤ 2^{−s(v)},   s(v) = number of nonzero letters of v.   (2)

**Step 3: counting.** Suppose d > 0. Choose N_k → ∞ with (1/N_k) #{n ≤ N_k : z(n) ≠ 0} → d. Fix ℓ and let
σ_n be the number of nonzero letters in the block of length ℓ at n. Then

  (1/N) Σ_{n≤N} σ_n = Σ_{j<ℓ} (1/N) #{m ∈ [1+j, N+j] : z(m) ≠ 0} ≥ Σ_{j<ℓ} ( (1/N) #{m ≤ N : z(m) ≠ 0} − j/N ),

so liminf_k (1/N_k) Σ_{n≤N_k} σ_n ≥ ℓ d. Let t = dℓ/2 and F_N = #{n ≤ N : σ_n ≥ t}. Since σ_n ≤ ℓ,
Σ_{n≤N} σ_n ≤ t N + ℓ F_N, hence liminf_k F_{N_k}/N_k ≥ (ℓ d − t)/ℓ = d/2.

Let V be the set of blocks v of length ℓ that appear in z and have s(v) ≥ t. Then F_N = Σ_{v∈V} #{n ≤ N : block = v}
(a block that never appears in z contributes nothing, and V is finite). By (2) applied to each v ∈ V,

  d/2 ≤ liminf_k F_{N_k}/N_k ≤ Σ_{v∈V} limsup_N (1/N)#{n ≤ N : block = v} ≤ |V| 2^{−t}.

Therefore p_ℓ(z) ≥ |V| ≥ (d/2) 2^{dℓ/2} for every ℓ, and

  h_top(z) = lim (1/ℓ) log p_ℓ(z) ≥ (d/2) log 2 > 0.

If h_top(z) = 0 this is a contradiction, so d = 0, and Step 1 gives (Ch). ∎
