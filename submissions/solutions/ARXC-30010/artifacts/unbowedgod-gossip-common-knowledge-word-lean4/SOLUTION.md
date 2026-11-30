# A uniform finite iteration for common knowledge in gossip

**Problem 3 of Apt and Wojtczak, [arXiv:1907.09097v1](https://arxiv.org/abs/1907.09097v1), §5, p. 7**  
**Author:** `unbowedgod`

## Result

For each fixed finite set of agents $A$ and each group $G\subseteq A$, there is a single finite word $t\in G^*$ such that $C_G\varphi\leftrightarrow K_t\varphi$ at every call history, for every formula $\varphi\in\mathcal L^{ck}$. This also holds with $\varphi$ replaced by any predicate of histories. In particular, the word works independently of the formula and covers arbitrary histories, including histories containing calls between the two members of a pair.

Let $n=|A|\ge 3$, $M=n(n-1)$, $B=M+2$, and
$$
Q=\sum_{j=0}^{2M} M^j,qquad D=(2B+1)(Q-1)+2B.
$$
For a pair $G=\{a,b\}$, one possible word is $t=(ab)^D$, where $a$ and $b$ denote the modalities $K_a$ and $K_b$. For $G=\varnothing$ use the empty word. For $G=\{a\}$ use $a$. For $|G|\ge3$, select any three distinct members $a,b,c$ and use $t=(abc)^{2(M+3)}$. These bounds are only upper bounds.

## Model and elementary facts

A history is any finite word in the $M$ ordered calls $xy$, $x\ne y$. Each agent starts with its own secret. A call replaces the holdings of its two endpoints by their union and leaves every other agent's holdings unchanged. Write `stationary` for a call that leaves the whole situation unchanged and `productive` otherwise. Holdings never decrease. Each productive call adds at least one agent–secret incidence and the total rises from $n$ to at most $n^2$, so at most $M$ calls in any history are productive.

The **view** of $a$ is the ordered list of its participating calls, with caller and callee retained, annotated by its holdings just after each call. The paper's relation $\sim_a$ in Definition 1 is precisely equality of views. Equality is an equivalence relation and satisfies all of Definition 1's generators. Conversely, for two equal views, strip trailing calls invisible to $a$ from each history. If the views are empty, the histories reduce to the empty history. Otherwise the last visible call and its annotation match. Apply induction to the histories before these two matching calls, append the matching call using Definition 1(ii), and restore the stripped calls using Definition 1(i). This proves the reverse inclusion.

An edge in the group graph is a pair $h\sim_g h'$ for some $g\in G$. All edges are symmetric, and each $\sim_g$ is reflexive. A chain with prescribed edge labels $g_1,\dots,g_k$ is exactly the accessibility relation of $K_{g_1}\cdots K_{g_k}$. This follows by induction on the word from the universal semantics of each $K_g$. Thus $C_G\varphi$ requires $\varphi$ at every history in the current group component.

Deletion of any subset of a history's stationary calls preserves the situation immediately before and after each retained call. Scan the history from left to right, noting that skipping an identity update preserves the induction invariant. In particular, if all deleted calls are invisible to $g$, the deletion is one $\sim_g$-edge. The productivity of each retained call stays the same.

## Two agents

Fix distinct $a,b$. Call a telephone call **mutual** if its endpoints are $a,b$, in either direction. Both agents' views determine the **mutual transcript** $T$, obtained by retaining only mutual calls and their post-call holdings. The annotation is the same at both endpoints, so $T$ is constant on every group component.

Partition $T$ into maximal runs of equal annotations, keeping the original directions throughout. Once the first mutual call of a run gives both agents a set $S$, any subsequent mutual call in that run again gives them $S$. The holdings of both agents therefore stay exactly $S$ between the first and last mutual calls of the run, inclusive. All mutual calls after the first in a run are stationary. A first mutual call has an annotation with at least two secrets. An annotation at the start of each new run strictly contains the previous one, so the number of runs is at most $n-1\le M$. There may be no mutual calls.

### Bounded distance to a finite set

For a fixed transcript $T$, define the deflation of a history with transcript $T$ by deleting every mutual call after the first of its annotation run. Define inflation on such deflated histories by inserting the deleted mutual calls of each run immediately after that run's first call, in their original order and directions. Deflation preserves the situations at retained calls by stationarity. Inflation preserves them because the two agents hold precisely $S$ immediately after the kept call, so every insertion there is an identity update.

For any history $h$ with transcript $T$, construct its representative $r(h)$ as follows.

1. Delete all stationary nonmutual calls. Partition these calls into those involving $b$ and those avoiding $b$. The former all avoid $a$ because they are nonmutual. Delete the first class in one $\sim_a$-edge and the second in one $\sim_b$-edge. The order of deletion preserves stationarity and all situations at retained calls.
2. Within each annotation run, move its mutual calls after the first to immediately after the first, keeping their relative order. Here is a chain realizing this rearrangement. From right to left, take each nonmutual call lying strictly between the first and last mutual calls of the original run. Move it right across the contiguous block of mutual calls immediately following it, stopping before any nonmutual call that has already moved. At each crossing, holdings of $a,b$ are $S$ before and after the moved call. The crossed mutual calls act as identities on both situations, so the only changes in the annotated history are relocations of the moved call. Choose whichever of $a,b$ did not participate in that nonmutual call. That agent's view is unchanged for the whole move, even when the contiguous block is arbitrarily long. After all moves, the mutual calls of the run are consecutive and all nonmutual calls have retained their relative order. Nonmutual calls preceding the first or following the last mutual call of a run stay outside that run. Each retained nonmutual call is productive, so there are at most $M$ moves over the whole history.

The result is the inflation of the deflation of the history after step 1. It lies within $B=M+2$ group edges of $h$. Its deflation has at most $M$ nonmutual calls and at most $M$ mutual calls. Over the fixed alphabet of $M$ calls there are at most $Q$ words of length at most $2M$. Inflation with fixed $T$ determines a unique word from each deflated word in its domain. Consequently, at most $Q$ representatives occur in the whole transcript fiber, regardless of the length of $T$. With empty $T$, no moves or insertions are needed and the same bound applies.

### Diameter bound

Fix a group component and form a finite undirected graph whose vertices are the representatives of its histories. Join representatives $r(u),r(v)$ whenever some $u,v$ in the component with those representatives are adjacent in the original group graph. This graph is connected because the image of an original path is a walk. Any two representatives have a simple path of at most $Q-1$ edges. Each of its edges lifts to a path of length at most $2B+1$ by going from $r(u)$ to $u$, taking the original edge, and then going from $v$ to $r(v)$. The two endpoint histories cost at most $B$ edges each to reach their representatives. This proves the bound $D$ on the diameter of every pair component.

Every word of length at most $D$ over $\{a,b\}$ appears as a subsequence of $(ab)^D$, by assigning its $i$-th letter to the $i$-th block. A path of at most $D$ edges thus pads to a path labeled exactly $(ab)^D$ by inserting reflexive edges. Conversely, any path labeled $(ab)^D$ stays within the component. The accessibility relation for this fixed knowledge word is precisely the pair-component relation.

## Zero, one, or at least three agents

The empty group only accesses the current history. A singleton accesses one equivalence class by reflexivity and transitivity.

For a group containing distinct $a,b,c$, every telephone call avoids at least one of those three agents. Partition the stationary calls of any history by a choice of one such agent and delete the parts, each by its invisible agent's equivalence. At most three edges leave a history of at most $M$ calls. Delete these remaining calls from the end, one at a time. Deleting a last call is an equivalence edge for a chosen agent who did not participate. Any history therefore reaches the empty history within $M+3$ edges labeled by $a,b,c$. Reversing another such path yields a chain between arbitrary histories of length at most $2(M+3)$. As for pairs, the cyclic word with that many blocks pads every such chain by reflexivity. This proves the claimed equivalence for every group.

## Verification

The proof applies to every finite agent set and every finite history. The zero-dependency Python program compares two transition implementations on every legal gossip situation for three and four agents. It also checks every history through length five for three agents and length four for four agents, every pair and triple in those suites, and every member of the specified repeated-mutual-call suite. The tests check each normalization edge and compare the components of the finite history graph with those of its representative quotient.

Run from this directory.

~~~sh
python3 -u verify.py
TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1 python3 ../../unsolved-science/tools/lean_check.py "$PWD/Solution.lean"
~~~

The Python verifier exited with code 0 and printed:

~~~text
PASS complete transition table: n=3, situations=64, transitions=384
PASS pair quotient, transitions and compression: n=3, histories=9331, pairs=3, max compression edges=2
PASS paths to the empty history: n=3, histories=9331, triples=1
PASS complete transition table: n=4, situations=4096, transitions=49152
PASS pair quotient, transitions and compression: n=4, histories=22621, pairs=6, max compression edges=2
PASS paths to the empty history: n=4, histories=22621, triples=4
PASS mixed-direction repeated mutual calls: 7,168 histories, n=3
~~~

Lean 4.36.0 verified the supporting lemmas in `Solution.lean`. These include Definition 1's equivalence with equality of views, preservation of the mutual transcript, simultaneous erasure of invisible stationary calls, stable-segment sorting, the finite-representative diameter bound, and its implication for a fixed knowledge word. The construction and cardinality bound for the representative set and the complete theorem for all groups are proved in the written argument. The repository checker exited with code 0.

~~~text
[PASS] ./Solution.lean
   - axiom audit passed on 170 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
~~~

## References

- Krzysztof R. Apt and Dominik Wojtczak, *Open Problems in a Logic of Gossips*, EPTCS 297 (2019), pp. 1–18, Definitions 1–2 and Problem 3. [arXiv:1907.09097v1](https://arxiv.org/abs/1907.09097v1)
- Krzysztof R. Apt and Dominik Wojtczak, *Common Knowledge in a Logic of Gossips*, EPTCS 251 (2017), pp. 10–27, Corollary 17 and §7. [arXiv:1707.08734](https://arxiv.org/abs/1707.08734)
