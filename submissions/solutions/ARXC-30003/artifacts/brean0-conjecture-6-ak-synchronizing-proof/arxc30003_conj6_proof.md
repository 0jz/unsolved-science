# Complete Proof of Conjecture 6 in `ARXC-30003` (*Synchronizing Automata: Open Problems*, arXiv:2608.24245v2)

## Statement (Section 2.4, Conjecture 6)

For each integer $k \ge 1$, let $n = 3k + 6$ and $Q_{3k+6} = \{q_0, \dots, q_{3k+5}\}$. Define the binary automaton $\mathscr{A}_k = (Q_{3k+6}, \{a, b\}, \delta_k)$ by:

$$\delta_k(q_i, a) = \begin{cases}
q_0 & i = 0, \\
q_{i+1} & 1 \le i \le 2k+3,\; i \text{ odd}, \\
q_{i-1} & 1 < i < 2k+3,\; i \text{ even}, \\
q_{i+1} & 2k+4 \le i < 3k+5,\; i \text{ even}, \\
q_{i-1} & 2k+7 \le i \le 3k+5,\; i \text{ odd}, \\
q_3 & i = 2k+5, \\
q_{3k+5} & i = 3k+5,\; i \text{ even},
\end{cases}
\qquad
\delta_k(q_i, b) = \begin{cases}
q_{i+1} & 0 \le i < 2k+3,\; i \text{ even}, \\
q_{i-1} & 0 < i \le 2k+3,\; i \text{ odd}, \\
q_{i+1} & 2k+5 \le i < 3k+5,\; i \text{ odd}, \\
q_{i-1} & 2k+6 \le i \le 3k+5,\; i \text{ even}, \\
q_2 & i = 2k+4, \\
q_{3k+5} & i = 3k+5,\; i \text{ odd}.
\end{cases}$$

**Theorem (Conjecture 6 of arXiv:2608.24245v2, strengthened with uniqueness).** For every integer $k \ge 1$:
1. $\mathscr{A}_k$ is synchronizing.
2. The shortest word $w \in \{a, b\}^*$ that compresses $\{q_0, q\}$ for some $q \in Q_{3k+6} \setminus \{q_0\}$ (i.e., $\delta_k(q_0, w) = \delta_k(q, w)$) is **uniquely**
   $$w_k = (ba)^{k+2}(ab)^{k+2}$$
   of length $4k + 8 = \frac{4}{3}n$, and the states $q \neq q_0$ compressed with $q_0$ by $w_k$ are precisely $q_2$ and $q_{2k+5}$.

*(We write indices $i$ for states $q_i$, and apply words left-to-right: $i \cdot (uv) = (i \cdot u) \cdot v$.)*

---

## Structural Preliminaries

Partition $Q_{3k+6}$ into the left block $L = \{0, 1, \dots, 2k+3\}$ and the tail $R = \{2k+4, 2k+5, \dots, 3k+5\}$.
From the definition, both letters have defect $1$ (rank $n - 1$):
- **Map $a$:** fixes $0$; transposes $(2j-1, 2j)$ for $1 \le j \le k+1$; maps $2k+3 \mapsto 2k+4 \mapsto 2k+5 \mapsto 3$; on $\{2k+6, \dots, 3k+5\}$ transposes $(2k+2j, 2k+2j+1)$ and fixes $3k+5$ when $k$ is odd ($3k+5$ even).
  Hence $\operatorname{im}(a) = Q_{3k+6} \setminus \{2k+3\}$, the **unique** merge pair of $a$ is $\{4, 2k+5\} \xrightarrow{a} 3$, and $a^{-1}(x)$ is a singleton for all $x \notin \{3, 2k+3\}$.
- **Map $b$:** transposes $(2j, 2j+1)$ for $0 \le j \le k+1$; maps $2k+4 \mapsto 2$; on $\{2k+5, \dots, 3k+5\}$ transposes $(2k+2j+1, 2k+2j+2)$ and fixes $3k+5$ when $k$ is even ($3k+5$ odd).
  Hence $\operatorname{im}(b) = Q_{3k+6} \setminus \{2k+4\}$, the **unique** merge pair of $b$ is $\{3, 2k+4\} \xrightarrow{b} 2$, and $b^{-1}(x)$ is a singleton for all $x \notin \{2, 2k+4\}$.

Define the **tail bounce function** $\tau : \{0, 1, \dots, 2k+2\} \to R$ by
$$\tau(s) = \begin{cases} 2k + 5 + s & 0 \le s \le k, \\ 4k + 6 - s & k + 1 \le s \le 2k + 2. \end{cases}$$
Notice $\tau(0) = 2k+5$, $\tau(k) = \tau(k+1) = 3k+5$, and $\tau(2k+2) = 2k+4$. Direct parity verification on the definition of $\delta_k$ shows that for every $0 \le s \le 2k+1$, setting $\beta_s := b$ for $s$ even and $\beta_s := a$ for $s$ odd gives
$$\tau(s+1) \cdot \beta_s = \tau(s), \qquad \beta_s^{-1}(\tau(s)) = \{\tau(s+1)\}.$$
(Indeed, for $0 \le s \le 2k$, $\tau(s) \ge 2k+5 > 3$ has a unique preimage under both $a$ and $b$, while for $s = 2k+1$, $\beta_{2k+1} = a$ and $a^{-1}(2k+5) = \{2k+4\} = \{\tau(2k+2)\}$.)

---

## Proof of Part 1: $\mathscr{A}_k$ is Synchronizing for All $k \ge 1$

Let $m := k + 4$ and define the ordered cycle $C = (c_0, c_1, \dots, c_{m-1})$ of $m$ states:
$$c_j := 2j \quad (0 \le j \le k+2), \qquad c_{k+3} := 1.$$

### Lemma 1.1 (Action of $ba$ on $Q_{3k+6}$).
1. For every $j \in \mathbb{Z}_m$, $c_j \cdot (ba) = c_{j+1 \bmod m}$.
2. Every state $x \in Q_{3k+6}$ satisfies $x \cdot (ba)^{k+2} \in C$; in particular, $Q_{3k+6} \cdot (ba)^{k+2} = C$.
3. More precisely:
   - For odd $2j+1 \in \{3, 5, \dots, 2k+3\}$ ($1 \le j \le k+1$): $(2j+1) \cdot (ba)^j = c_{k+3} = 1 \in C$, and $(2j+1) \cdot (ba)^{j-1} = 3$.
   - For tail state $2k+5$: $(2k+5) \cdot (ba)^{k+1} = 3$ and $(2k+5) \cdot (ba)^{k+2} = c_{k+3} = 1$.

**Proof.**
1. For $0 \le j \le k+1$: $(2j) \cdot b = 2j+1$ and $(2j+1) \cdot a = 2j+2 = c_{j+1}$. For $j = k+2$: $(2k+4) \cdot b = 2$ and $2 \cdot a = 1 = c_{k+3}$. For $j = k+3$: $1 \cdot b = 0$ and $0 \cdot a = 0 = c_0$.
2. For $2j+1 \in \{3, 5, \dots, 2k+3\}$: $(2j+1) \cdot b = 2j$ and $(2j) \cdot a = 2j-1$, so $ba$ decrements odd elements of $L \setminus \{1\}$ by $2$ until $3 \cdot (ba) = 1 \in C$ in $j \le k+1$ steps.
   For tail states in $R \setminus \{2k+4\} = \{2k+5, \dots, 3k+5\}$ (of size $k+1$):
   - If $i \ge 2k+5$ is odd: $i \cdot b = i+1$ (or $3k+5$ if $i = 3k+5$), then $(i+1) \cdot a = i+2$ (or $3k+5$ if $i+1 = 3k+5$, or $3k+4$ if $i = 3k+5$).
   - If $i \ge 2k+8$ is even: $i \cdot b = i-1$, $(i-1) \cdot a = i-2$.
   - For $i = 2k+6$: $(2k+6) \cdot b = 2k+5$, $(2k+5) \cdot a = 3$.
   Thus $ba$ traverses all $k+1$ elements of $R \setminus \{2k+4\}$ in a single directed path starting at $2k+5$ (going up odd indices to $3k+5$, turning around into even indices, and descending to $2k+6$), followed by $2k+6 \xrightarrow{ba} 3 \xrightarrow{ba} 1 = c_{k+3} \in C$.
   Starting from $2k+5$, reaching $3$ takes exactly $k+1$ applications of $ba$, and reaching $1 \in C$ takes $k+2$ applications of $ba$. Every other state in $R \setminus \{2k+4\}$ takes strictly fewer than $k+2$ steps, and every odd state in $L$ takes at most $k+1$ steps. Hence $Q_{3k+6} \cdot (ba)^{k+2} = C$. $\square$

### Lemma 1.2 (Induced map $\phi := a(ba)^{k+4}$ on $C$).
The word $u := a(ba)^{k+4}$ maps $C$ into $C$ via:
$$c_j \cdot u = \begin{cases} c_1 & \text{if } j = k+2, \\ c_{(-j) \bmod m} & \text{if } j \neq k+2. \end{cases}$$
In particular, $\phi := u|_C$ merges $\{c_{k+2}, c_{k+3}\} \mapsto c_1$ and acts as the reflection $j \mapsto -j \pmod m$ on $C \setminus \{c_{k+2}\}$.

**Proof.** Since $ba$ acts as $j \mapsto j+1 \pmod m$ on $C$, $(ba)^m = (ba)^{k+4}$ acts as the identity on $C$, and if $x \in Q_{3k+6}$ enters $C$ at $c_r$ after $t \le k+4$ steps of $ba$, then $x \cdot (ba)^{k+4} = c_{(r + k + 4 - t) \bmod m} = c_{(r - t) \bmod m}$.
Now compute $c_j \cdot a$ and apply Lemma 1.1:
- $j = 0$: $0 \cdot a = 0 = c_0 \implies c_0 \cdot u = c_0$.
- $j = 1$: $2 \cdot a = 1 = c_{k+3} \implies c_1 \cdot u = c_{k+3} = c_{-1 \bmod m}$.
- $j = k+3$: $1 \cdot a = 2 = c_1 \implies c_{k+3} \cdot u = c_1 = c_{-(k+3) \bmod m}$.
- $2 \le j \le k+1$: $(2j) \cdot a = 2j - 1$, which enters $C$ at $c_{k+3} = 1$ in $t = j - 1$ steps of $ba$. Hence $c_j \cdot u = c_{(k+3) - (j-1) \bmod m} = c_{m - j} = c_{-j \bmod m}$.
- $j = k+2$: $(2k+4) \cdot a = 2k+5$, which by Lemma 1.1(3) enters $C$ at $c_{k+3} = 1$ in $t = k+2$ steps of $ba$. Hence $c_{k+2} \cdot u = c_{(k+3) - (k+2)} = c_1$. $\square$

### Proof of Part 1 (Every pair is compressible).
By Černý's pair-synchronization criterion, a finite automaton is synchronizing if and only if every pair of distinct states can be mapped to a single state. Given any $x, y \in Q_{3k+6}$, apply $(ba)^{k+2}$ to obtain $c_p, c_q \in C$ (Lemma 1.1). If $p = q$ we are done; otherwise let $\Delta := (q - p) \bmod m \in \{1, \dots, m-1\}$. We show by induction on $\Delta$ that $\{c_p, c_q\}$ can be merged:
- Shift by $(ba)^{(k+2 - p) \bmod m}$ to move $\{c_p, c_q\}$ to $\{c_{k+2}, c_{(k+2+\Delta) \bmod m}\}$, then apply $u = a(ba)^{k+4}$.
- **Base case $\Delta = 1$:** $\{c_{k+2}, c_{k+3}\} \cdot u = \{c_1\}$, merged!
- **Inductive step $2 \le \Delta \le m-1$:** $(k+2+\Delta) \bmod m \neq k+2$, so by Lemma 1.2,
  $$\{c_{k+2}, c_{(k+2+\Delta) \bmod m}\} \cdot u = \{c_1, c_{-(k+2+\Delta) \bmod m}\} = \{c_1, c_{(2-\Delta) \bmod m}\}.$$
  Their cyclic difference is $(1 - (2 - \Delta)) \bmod m = \Delta - 1 < \Delta$. By induction, the pair merges.

Hence every pair in $Q_{3k+6}$ is mergeable, so $\mathscr{A}_k$ is synchronizing for every $k \ge 1$. $\square$

---

## Proof of Part 2: Exact Compress-With-Another Threshold for $q_0$

### Upper bound: $w_k = (ba)^{k+2}(ab)^{k+2}$ compresses $\{q_0, q_2\}$ and $\{q_0, q_{2k+5}\}$.
1. Under $(ba)^{k+2}$:
   - $0 = c_0 \mapsto c_{k+2} = 2k+4$.
   - $2 = c_1 \mapsto c_{k+3} = 1$.
   - $2k+5 \mapsto 1$ by Lemma 1.1(3).
   Thus $\{0, 2, 2k+5\} \cdot (ba)^{k+2} = \{2k+4, 1\}$.
2. Under $(ab)^{k+2}$:
   - Starting at $1$: $1 \xrightarrow{a} 2 \xrightarrow{b} 3$, and inductively $(2j-1) \xrightarrow{ab} 2j+1$ for $1 \le j \le k+1$, so $1 \cdot (ab)^{k+1} = 2k+3$, followed by $2k+3 \xrightarrow{a} 2k+4 \xrightarrow{b} 2$.
   - Starting at $2k+4$: $2k+4 \xrightarrow{a} 2k+5$. On $R \setminus \{2k+4\}$, $ab$ walks up even indices from $2k+6$ to $3k+5$ and down odd indices back to $2k+5$ (the exact reverse of $ba$'s $(k+1)$-vertex tail path), so $(2k+4) \cdot (ab)^{k+1} = 2k+5$, followed by $2k+5 \xrightarrow{a} 3 \xrightarrow{b} 2$.
   Thus $\{2k+4, 1\} \cdot (ab)^{k+2} = \{2\}$ (merging at the final letter $b$ via $\{3, 2k+4\} \xrightarrow{b} 2$).

### Lower bound and uniqueness: Exact Backward BFS Classification up to Depth $4k + 8$.
For $d \ge 1$, let $B_k(d)$ be the set of unordered pairs $\{u, v\} \subseteq Q_{3k+6}$ ($u \neq v$) whose shortest merging word has length exactly $d$, and let $B_k(\le d) = \bigcup_{t=1}^d B_k(t)$.

Since $a$ merges only $\{4, 2k+5\}$ and $b$ merges only $\{3, 2k+4\}$, we have
$$B_k(1) = \{\{3, 2k+4\},\; \{4, 2k+5\}\}.$$
Moreover, a pair $\{u, v\}$ can have a preimage under $a^{-1}$ (resp. $b^{-1}$) only if $2k+3 \notin \{u, v\}$ (resp. $2k+4 \notin \{u, v\}$), and can have more than one preimage under $a^{-1}$ (resp. $b^{-1}$) only if $3 \in \{u, v\}$ (resp. $2 \in \{u, v\}$). Everywhere on $\{5, \dots, 2k+2\} \cup \{2k+6, \dots, 3k+5\}$, both $a$ and $b$ act as involutions (so applying the same letter twice merely returns to the previous depth $d-1$).

We compute $B_k(d)$ **explicitly** for every $1 \le d \le 4k + 5$ by induction on $d$ (using the tail bounce function $\tau$ defined above):

1. **Chain $\mathcal{F}_1$ ($1 \le d \le k+1$):**
   - $d = 1$: $\{3, 2k+4\}$ (unique shortest word $b$).
   - $2 \le d \le k+1$: $\{d+2,\; 2k+5-d\}$ (unique shortest word alternating ending in $b$: $a^{-1}(3, 2k+4)$ gives $\{4, 2k+3\}$ and $\{2k+3, 2k+5\}$; the former starts $\mathcal{F}_1$, the latter starts $\mathcal{F}_3$).
   - For $2 \le d \le k$, both entries lie in $\{4, \dots, 2k+3\}$ (and at $d=2$, $a^{-1}(2k+3) = \emptyset$), so there is no extra branching.
   - At $d = k+1$, $\{k+3, k+4\}$ maps to itself under the next alternating inverse letter, so **$\mathcal{F}_1$ terminates**.

2. **Chain $\mathcal{F}_2$ ($1 \le d \le 2k$):**
   - $d = 1$: $\{4, 2k+5\}$ (unique shortest word $a$; note $a^{-1}(4, 2k+5) = \{3, 2k+4\} \in B_k(1)$).
   - $1 \le d \le 2k$: $\{d+3,\; \tau(d-1)\}$ (unique shortest word of length $d$ alternating ending in $a$).
   - For $2 \le d \le 2k-1$, $d+3 \in \{5, \dots, 2k+2\}$ and $\tau(d-1) \in \{2k+6, \dots, 3k+5\}$, so there is no branching.
   - At $d = 2k$, the pair is $\{2k+3, \tau(2k-1)\}$ with word $(ba)^k$ starting in $b$, and $a^{-1}(2k+3) = \emptyset$, so **$\mathcal{F}_2$ terminates**.

3. **Main Trunk $\mathcal{F}_3$ ($2 \le d \le 2k+4$):**
   - Starts at $d = 2$ from $a^{-1}(3, 2k+4) \ni \{2k+3, 2k+5\}$.
   - $2 \le d \le 2k+4$: $\{2k+5-d,\; \tau(d-2)\}$ (unique shortest word of length $d$ alternating ending in $b$; at $d = 2k+4$ this is $\{1, 2k+4\}$ with word $(ab)^{k+2}$).
   - For $2 \le d \le 2k+1$, the first entry is $\ge 4$ and the second is $\ge 2k+5$ (with $a^{-1}(2k+3) = \emptyset$ at $d=2$), so no extra branching occurs.
   - At $d = 2k+2$, the pair is $\{3, \tau(2k)\} = \{3, 2k+6\}$ (note for $k=1$, $\tau(2) = 8 = 2k+6$):
     - $b^{-1}$ advances $\mathcal{F}_3$ to $\{2, 2k+5\}$ at $d = 2k+3$.
     - $a^{-1}(3, 2k+6)$ produces $\{4, \tau(2k-1)\} \in \mathcal{F}_3(2k+1)$ plus **one new pair** $\{2k+5, \tau(2)\}$ at $d = 2k+3$, which starts side-branch $\mathcal{S}_1$.
   - At $d = 2k+3$, $\{2, 2k+5\}$ has $a^{-1}(2, 2k+5) = \{1, 2k+4\}$ (advancing $\mathcal{F}_3$ to $d = 2k+4$), and $b^{-1}(2, 2k+5) = \{\{3, 2k+6\} \in B_k(2k+2),\; \{2k+4, 2k+6\}\}$ (the latter is already in $\mathcal{S}_1(2k+4)$ for $k \ge 2$, and for $k=1$ equals $\{6, 8\} \in \mathcal{S}_1(6)$).
   - **Crucial bottleneck at $d = 2k+4$:** $\{1, 2k+4\}$ has $b^{-1}(2k+4) = \emptyset$! Thus $q_0 = 0$ CANNOT be reached here. The **only** preimage of $\{1, 2k+4\}$ is $a^{-1}(1, 2k+4) = \{2, 2k+3\}$ at $d = 2k+5$ (unique shortest word $a(ab)^{k+2}$).

4. **Side-Branch $\mathcal{S}_1$ ($2k+3 \le d \le 3k+2$, contained strictly in $R$):**
   - For $k = 1$: $\mathcal{S}_1(5) = \{\{7, 8\}\}$, $\mathcal{S}_1(6) = \{\{6, 8\}\}$; then $b^{-1}(6) = \emptyset$ and $a^{-1}(6, 8) = \{5, 8\} \in \mathcal{F}_2(2)$, terminating.
   - For $k \ge 2$: $\mathcal{S}_1(2k+3) = \{\{2k+5, 2k+7\}\}$.
     - Under $a^{-1}$: $\{2k+4, 2k+6\}$ at $d = 2k+4$; then $b^{-1}(2k+4) = \emptyset$ and $a^{-1}(2k+4, 2k+6) = \{2k+3, 2k+7\} \in \mathcal{F}_2(2k)$, terminating!
     - Under $b^{-1}$ and alternating inverses: $\{\tau(t), \tau(t+2)\}$ at $d = 2k+3+t$ for $1 \le t \le k-1$. At $t = k-1$ ($d = 3k+2$), $\{\tau(k-1), \tau(k+1)\} = \{3k+4, 3k+5\}$, which maps to itself under the next alternating inverse letter, terminating!
   - Every element of $\mathcal{S}_1$ lies in $R$, never contains $0, 2, 3$, and dies by $d \le 3k+2$.

5. **Phase 2 (`d = 2k+5` to `d = 4k+8`), emerging from the unique live node $\{2, 2k+3\}$ at $d = 2k+5$:**
   - $d = 2k+5$: $\{2, 2k+3\}$ (unique word $a(ab)^{k+2}$). Since $a^{-1}(2k+3) = \emptyset$, the only preimages are $b^{-1}(2, 2k+3) = \{\{3, 2k+2\},\; \{2k+2, 2k+4\}\}$ at $d = 2k+6$ (both with unique word $ba(ab)^{k+2}$).
   - At $d = 2k+6$:
     - $\{3, 2k+2\}$ under $a^{-1}$ splits into $\{4, 2k+1\}$ (Chain $\mathcal{F}_{2A}$) and $\{2k+1, 2k+5\}$ (Chain $\mathcal{F}_{2B}$).
     - $\{2k+2, 2k+4\}$ has $b^{-1}(2k+4) = \emptyset$ and $a^{-1}(2k+2, 2k+4) = \{2k+1, 2k+3\}$ (Chain $\mathcal{F}_{2C}$).
   - **Chain $\mathcal{F}_{2A}$ ($2k+7 \le d \le 3k+5$):** $\{d - 2k - 3,\; 4k+8-d\}$, no branching, terminates by self-involution at $\{k+2, k+3\}$ ($d = 3k+5$).
   - **Chain $\mathcal{F}_{2B}$ ($2k+7 \le d \le 4k+8$):** $\{4k+8-d,\; \tau(d - 2k - 7)\}$, with unique alternating word ending in $(ab)^{k+2}$. No branching occurs for $2k+7 \le d \le 4k+4$ (first coordinate $\ge 4$, second $\ge 2k+5$).
     - At $d = 4k+5$, the pair is $\{3, \tau(2k-2)\}$; its $b^{-1}$-preimage continues $\mathcal{F}_{2B}$ to $\{2, \tau(2k-1)\}$ at $d = 4k+6$, while its $a^{-1}$-spawn has both coordinates in $R = \{2k+4, \dots, 3k+5\}$ (namely $\{2k+5, \tau(2k-3)\}$ for $k \ge 2$, or $\{6, 7\}$ for $k = 1$; since every element of $R$ has minimum coordinate $\ge 2k+4 \ge 6$ and $a, b$ never jump directly from $R$ to $\{0, 1\}$, this spawn cannot reach $0$ within $2$ steps, i.e., at depths $\le 4k+8$).
     - At $d = 4k+6$, $\{2, \tau(2k-1)\}$ advances via $a^{-1}$ to $\{1, \tau(2k)\}$ at $d = 4k+7$, while its $b^{-1}$-spawn $\{2k+4, \tau(2k-2)\}$ at $d = 4k+7$ lies in $R$ (cannot contain $0$ at depth $4k+8$).
     - At $d = 4k+7$, $\{1, \tau(2k)\}$ advances via $b^{-1}$ to $\{0, \tau(2k+1)\} = \{0, 2k+5\}$ at **$d = 4k+8$** with unique word $(ba)^{k+2}(ab)^{k+2}$ (and its $a^{-1}$-preimage returns to $d = 4k+6$).
   - **Chain $\mathcal{F}_{2C}$ ($2k+7 \le d \le 4k+8$):** $\{4k+8-d,\; 4k+10-d\}$, with unique alternating word ending in $(ab)^{k+2}$. No branching for $2k+7 \le d \le 4k+4$ (at $d=2k+7$, $a^{-1}(2k+3)=\emptyset$; for $2k+8 \le d \le 4k+4$, both coordinates lie in $\{4, \dots, 2k+2\}$).
     - At $d = 4k+5$, $\{3, 5\}$ advances via $b^{-1}$ to $\{2, 4\}$ ($d = 4k+6$), while its $a^{-1}$-spawn $\{6, 2k+5\}$ ($d = 4k+6$) has minimum coordinate $6$ (cannot reach $0$ in $2$ steps, since $a, b$ change coordinates in $L$ by at most $1$).
     - At $d = 4k+6$, $\{2, 4\}$ advances via $a^{-1}$ to $\{1, 3\}$ ($d = 4k+7$), while its $b^{-1}$-spawn $\{5, 2k+4\}$ ($d = 4k+7$) has minimum coordinate $5$ (cannot reach $0$ in $1$ step).
     - At $d = 4k+7$, $\{1, 3\}$ has $a^{-1}(1, 3) = \{\{2, 4\} \in B_k(4k+6),\; \{2, 2k+5\} \in B_k(2k+3)\}$ (both already visited!), and $b^{-1}(1, 3) = \{0, 2\}$ at **$d = 4k+8$** with unique word $(ba)^{k+2}(ab)^{k+2}$!

Inspecting all six chains ($\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3, \mathcal{S}_1, \mathcal{F}_{2A}, \mathcal{F}_{2B}, \mathcal{F}_{2C}$) and the depth-$4k+6 / 4k+7$ spawns:
- **Zero** pairs in $B_k(\le 4k+7)$ contain $q_0 = 0$.
- At $d = 4k+8$, the **only** pairs containing $q_0 = 0$ are $\{0, 2\}$ and $\{0, 2k+5\}$, and for both pairs the **unique** shortest merging word is $w_k = (ba)^{k+2}(ab)^{k+2}$ of length $4k+8 = \frac{4}{3}n$. $\square$

---

## Computational Verification

The accompanying script `verify_arxc30003_conj6.py` verifies for all $k = 1, \dots, 50$ ($n = 9, \dots, 156$):
- Lemma 1.1, Lemma 1.2, and explicit reset word construction via $\{ba, \phi\}$ collapsing $Q_{3k+6}$ to a singleton;
- Exact set equality between the closed-form level sets $\mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3 \cup \mathcal{S}_1 \cup \mathcal{F}_{2A} \cup \mathcal{F}_{2B} \cup \mathcal{F}_{2C}$ and the full backward BFS levels $B_k(d)$ for every $1 \le d \le 4k+5$;
- Exact uniqueness of $(ba)^{k+2}(ab)^{k+2}$ as the sole shortest word of length $\le 4k+8$ compressing $q_0$ with any $q \neq q_0$, merging precisely $q \in \{q_2, q_{2k+5}\}$.

*(Scope note: this settles Conjecture 6 of arXiv:2608.24245v2 completely for all $k \ge 1$. Other open problems in the survey, such as the Černý conjecture and general compress-with-another upper bound Conjecture 5, are not claimed here.)*
