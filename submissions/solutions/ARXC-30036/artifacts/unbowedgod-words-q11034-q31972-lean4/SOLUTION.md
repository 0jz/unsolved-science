# Two exact answers to ARXC-30036

**Submission handle** `unbowedgod`

This report answers Questions **1.1.03.4** (p. 4) and **3.1.97.2** (pp. 16–17) in Jean Néraud's [Ten Conferences WORDS, arXiv:1705.04055v1](https://arxiv.org/abs/1705.04055v1). The catalog entry points to a survey with many separately numbered problems. The results below concern these two questions.

## Question 1.1.03.4 — A pure ternary morphic avoider of `aabaacbaab`

**Theorem.** The morphism `g` given below is prolongable on `0`, and its infinite fixed point `g^ω(0)` avoids every non-erasing instance of `aabaacbaab`.

| Letter | Image |
|---|---|
| `0` | `0121021201210` |
| `1` | `1202102012021` |
| `2` | `2010210120102` |

Use the output alphabet `{0,1,2}` and the disjoint variable alphabet `{a,b,c}`. Writing `A,B,C` for arbitrary nonempty images of the variables, an occurrence would be the consecutive factor `A A B A A C B A A B`. It starts with the nonempty square `AA`. We prove the stronger property that the fixed point has no nonempty square.

The image `g(0)` starts with `0`. Therefore `g^m(0)` is a prefix of `g^(m+1)(0)` for every nonnegative integer `m`. Since the prefix lengths are `13^m`, their union defines an infinite word `w` and `g(w)=w`. At positions `13i` through `13i+12`, its block is `g(w[i])`. Conversely, a fixed point starting with `0` has each `g^m(0)` as a prefix, so these equations specify the same word used in Lean.

### Finite checks

Use zero-based offsets and half-open slices. The proof uses the following finite assertions about the three explicit images.

1. Each image begins and ends with its source letter, and its 12 pairs of adjacent letters are unequal.
2. For every ordered pair of distinct letters `x,y`, set `u=g(x)g(y)`. For each offset `0 ≤ r < 13` and each `1 ≤ d ≤ 7`, the two slices `u[r:r+d]` and `u[r+d:r+2d]` differ. Both fit because `r+2d ≤ 26`.
3. Across all these pairs `x,y` and offsets `r`, equality of two slices of length eight starting at their respective offsets forces those offsets to be equal. Each such slice fits because `r+8 ≤ 20`.

The Python verifier enumerates the 546 pairs of slices in assertion 2 and groups the 78 eight-letter windows in assertion 3 by exact string equality. Lean checks assertion 2 by finite decision. For assertion 3 it computes the seven bits that record which consecutive letters advance by one modulo three. It checks a lookup from the resulting seven-bit integer to the offset for all 78 windows. Equal windows give equal keys, and the checked lookup assigns each observed key a unique offset. These finite checks cover the proof's entire local case space.

### Descent

Adjacent letters of `w` differ. To see this, induct on the position `i` of the first letter of an adjacent pair. If the pair lies within a block, assertion 1 applies. Otherwise `i=13j+12` and the letters at `i,i+1` are `w[j],w[j+1]` by the first and last letters of the blocks. Since `j<i`, the inductive hypothesis applies.

Suppose a square begins at position `i` with positive half-length `d`. Choose such a square with minimum `d`.

- For `d≤7`, the square fits into the two blocks starting at position `13 floor(i/13)`. Their source letters are distinct by adjacency. Assertion 2 rules out the square.
- For `d≥8`, the length-eight windows at `i` and `i+d` coincide. Each is contained in two consecutive blocks whose source letters are distinct. By assertion 3, `i` and `i+d` have the same residue modulo 13. Thus `d=13k` for some `k≥1`.

Write `i=13j+r` with `0≤r<13`. For every `0≤h<k`, the position `13(j+h)+12` lies in the first half of the square. Its letter is `w[j+h]` by assertion 1. The letter exactly `d` further on is `w[j+k+h]`. Equality of the square's halves gives `w[j+h]=w[j+k+h]` for each `h`. This is a square of half-length `k<d` at position `j`, contradicting minimality. Consequently `w` is square-free and avoids the stated pattern.

### Prior work

The morphism and its square-free fixed point are classical, dating to John Leech's 1957 construction. The contribution here is a self-contained, kernel-checked application to the exact wording of Question 1.1.03.4, with an independently implemented finite verifier. Ochem separately established ordinary binary avoidability using an 8-uniform morphism applied to a ternary source word. The pure ternary fixed point above directly supplies the D0L witness requested in the survey. [Leech (1957)](https://doi.org/10.2307/3610126), [Ochem (2006), Theorem 3.2](https://www.numdam.org/item/ITA_2006__40_3_427_0.pdf), [Néraud's 2018 update](https://bulletin.eatcs.org/index.php/beatcs/article/download/540/533).

## Question 3.1.97.2 — Polynomial-time extremal regular F-factorization

**Theorem.** Given a finite word `w` and explicit finite automata for `L,L_1,…,L_k`, one can compute a shortest and, if it exists, a longest regular F-factorization in polynomial time. The algorithm also detects absence of a factorization and unbounded attainable lengths. For deterministic automata with a `q`-state controller for `L`, the time and additional space are `O(kq(n+1)^2 + q(n+1))`, where `n=|w|`, after reading the automata, using indexed transitions and `k≥1`.

A factorization of length `m` consists of cuts `0=j_0≤j_1≤⋯≤j_m=n` and indices `i_1,…,i_m` such that `w[j_(t-1):j_t]∈L_(i_t)` for each `t` and `i_1⋯i_m∈L`. If factors must be nonempty, use strict inequalities between successive cuts. With the empty concatenation convention, a length-zero factorization is valid exactly when `w=ε` and `ε∈L`.

### Construction and correctness

Let `δ` be the transition function of the controller DFA, `s` its initial state and `F` its final set. Form the directed multigraph with vertices `(j,p)`, for `0≤j≤n` and controller state `p`. The start is `(0,s)` and the targets are the vertices `(n,p)` for `p∈F`. Add the labelled edge

```text
(j,p) --i--> (j',δ(p,i))
```

for each admissible pair of cuts `j≤j'` and each index `i` with `w[j:j']∈L_i`. Use `j<j'` in the nonempty convention. Each edge counts as one piece, even when `j=j'`. A convention requiring at least one piece can be enforced by one extra bit in the controller state, initially zero and set to one on every edge, with targets requiring bit one.

A factorization spells an accepting walk by pairing its successive cuts with the successive controller states. In the other direction, the cuts and labels on any walk from the start to a target determine legal consecutive factors whose indices form an accepted word. This preserves length in both directions, and for a DFA gives a bijection. Witnesses can be reconstructed from retained edge labels and endpoints.

1. Run breadth-first search from the start. If it reaches no target, there is no factorization. Otherwise the first target reached gives a shortest walk because every edge contributes one piece.
2. Restrict the graph to vertices both reachable from the start and able to reach a target. Reachability from targets is computed with the edges reversed. Every accepting walk lies entirely in this subgraph.
3. If this subgraph has a directed cycle, it has a walk from the start to that cycle and a walk from the cycle to a target. Traversing the cycle any number of times gives arbitrarily many pieces. Conversely, an accepting walk with at least as many edges as the graph has vertices repeats a vertex and hence contains a nonempty closed walk in this subgraph. Unboundedness is exactly the existence of a directed cycle here.
4. If the subgraph is acyclic, traverse it in topological order. Set the best length at the start to `0` and update the best length at the end of each edge by taking the larger of its current value and the source's best length plus one. The recurrence is exact because every nontrivial walk into a vertex ends in some incoming edge and all those source vertices precede it. Choose a target with maximum best length and recover a witness via predecessor edges.

If empty pieces are allowed, a largest factorization need not exist. For instance, let `k=1`, `L=1*`, `L_1={ε,0}` and `w=0`. There is a factorization with one `0` piece and any number of empty pieces. In the nonempty convention every edge strictly increases the cut, so the subgraph is always acyclic.

### Complexity

For each start cut and component DFA, scan the suffix once from the component's initial state. Record all accepting end cuts, including the start cut if appropriate. This uses `O(k(n+1)^2)` transitions and acceptance tests. There are `q(n+1)` vertices and at most `kq(n+1)(n+2)/2` edges. The searches, cycle test and topological dynamic program take time linear in those graph sizes. The stored graph, work lists and predecessor data give the stated space bound.

The same polynomial-time result holds for explicitly given nondeterministic automata and ordinary regular expressions. For the latter, use the linear-size Thompson construction. In the component automata, maintain the set of current states and close under epsilon transitions at each cut. Each update is polynomial in the encoded size. In the controller, use labelled transitions with epsilon moves absorbed by closure before and after the labelled step, and mark a state final whenever its epsilon closure contains an original final state. Add graph edges for every possible controller successor. This increases the edge bound by at most another factor of `q`. The path argument becomes a length-preserving equivalence of existence for each `m`, since an accepted index word can have multiple accepting runs. The optimization is unchanged.

### Independent test oracle

The oracle in `verify.py` tries every legal first piece and recurses on the remaining suffix and exact remaining piece count. It independently compares outcomes and validates the returned witnesses. Let `V=(n+1)q`. A shortest accepting walk always has at most `V−1` edges by deletion of repeated-vertex segments. To detect unboundedness, the oracle searches all budgets from `V` through `2V−1`. If there is a productive cycle, choose a simple cycle of length at most `V`, a shortest prefix from the start to a vertex on the cycle, and a shortest suffix from that vertex to a target. Their combined length before cycling is at most `2V−2`. If it is below `V`, repeat the cycle the minimum number of times needed to reach `V`; the result has length at most `2V−1`. The converse is Step 3 above. This proves the oracle's finite bound.

The tests cover all one- and two-state controllers over two indices with fixed initial state `0`, all pairs of component languages contained in `{ε,0,1}`, and all binary words of length at most two, under both cut conventions. Additional instances exercise length-two components. These exhaustive finite tests supplement the general proof. Lean verifies the label-preserving walk/factorization correspondence (`labelled_walk_iff`) and the exact-length reachability recurrence (`layer_iff`). The optimization, cycle criterion and complexity bounds are proved above.

The 2018 update still lists Question 3.1.97.2 without a resolution. A targeted literature search did not locate an attribution for this exact variant. The algorithm uses standard finite-state and graph constructions. [Karhumäki, Plandowski and Rytter (1999)](https://doi.org/10.1016/S0304-3975(98)00254-0), [Néraud's 2018 update](https://bulletin.eatcs.org/index.php/beatcs/article/download/540/533).

## Verification

From the directory containing this report, with Lean `leanprover/lean4:v4.36.0` installed:

```sh
python3 verify.py
TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1 python3 \
  ../../unsolved-science/tools/lean_check.py "$PWD/Solution.lean"
```

Observed output:

```text
PASS 1.1.03.4: 3 morphism images, 36 internal adjacencies, 6 boundaries
PASS 1.1.03.4: 546 short-square tests, 78 eight-letter windows (60 distinct)
PASS 3.1.97.2: 59198 instances against independent enumeration
[PASS] ./Solution.lean
   - axiom audit passed on 109 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
```

The Lean entry point `ARXC30036.question_1_1_03_4` existentially quantifies the ternary morphism and the infinite word, asserts the fixed-point equations and seed, and excludes all substitutions of nonempty words into the pattern at every position. The checker compiled the file and audited all declarations.

### Related survey items checked

Rao and Rosenfeld had already answered Question 1.6.13.8(2) negatively through exhaustive search on prefixes of Lyndon words. Müller, Puzynina and Rao had already answered Question 1.1.13.6 affirmatively by constructing infinite square-free self-shuffling words. Both are therefore outside the claims of this submission. [Rao and Rosenfeld](https://arxiv.org/abs/1507.02581), [Müller, Puzynina and Rao](https://arxiv.org/abs/1401.6536).
