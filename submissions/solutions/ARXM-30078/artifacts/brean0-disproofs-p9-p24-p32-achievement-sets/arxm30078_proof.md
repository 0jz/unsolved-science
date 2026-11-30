# Self-Contained Disproofs of Problems 9, 24, and 32 in Achievement Set Theory (ARXM-30078)

**Reference:** Szymon G\l\c{a}b and Franciszek Prus-Wi\'{s}niowski, *Achievement sets --- current results and open problems*, arXiv:2512.17285 (December 2025).

## Scope and Summary of Results

G\l\c{a}b and Prus-Wi\'{s}niowski's December 2025 survey compiles 36 open problems in the theory of achievement sets $E(x_n) = \bigl\{\sum_{n \in A} x_n : A \subseteq \mathbb{N}\bigr\}$ of absolutely convergent series. We resolve **three** of these open problems negatively by elementary, completely self-contained constructions (requiring no external theorems beyond the definitions in the survey and the Guthrie--Nymann Classification Theorem):

1. **Problem 9 (Disproved):** *Multigeometric positive-measure residue conjecture.* We construct coprime ($\gcd(k_i) = 1$) multigeometric series $(k_1, \dots, k_m; \tfrac{1}{n})$ with $|\Sigma| = n$, no $k_i$ divisible by $n$, and $\lambda(E) \ge 1 > 0$, whose subset-sum set $\Sigma$ covers only half of the residue classes modulo $n$:
   - Minimal coprime counterexample ($n = 12$): $(16, 16, 8, 1;\; \tfrac{1}{12})$, with $|\Sigma| = 12$, $\gcd = 1$, $12 \nmid k_i$, $\Sigma \bmod 12 = \{0, 1, 4, 5, 8, 9\}$, and exact index-shift identity $E(16, 16, 8, 1; \tfrac{1}{12}) = \{0, 2\} + E(8, 8, 2, 1; \tfrac{1}{12})$.
   - Strictly distinct coprime counterexample ($n = 28$): $(48, 32, 16, 8, 1;\; \tfrac{1}{28})$, with $48 > 32 > 16 > 8 > 1$, $\gcd = 1$, $28 \nmid k_i$, $|\Sigma| = 28$, $|\Sigma \bmod 28| = 14$, and $E(48, 32, 16, 8, 1; \tfrac{1}{28}) = \{0, 2\} + E(24, 16, 8, 2, 1; \tfrac{1}{28})$.
   - Infinite coprime family for every odd $q \ge 3$ ($n = 4q$), plus non-coprime interval counterexamples $(2, 2, 2; \tfrac{1}{4})$ and $(10, 6, 4, 2; \tfrac{1}{12})$ with $E = [0, 2]$.
   - Self-contained 5-line proof that $\lambda(E(D'; \tfrac{1}{n})) \ge 1$ whenever $D'$ is a complete residue system modulo $n$.

2. **Problem 24 (Disproved):** *Analogue of the Nymann--S\'{a}enz Lemma for endpoints of interval components of an achievable Cantorval.* Using the one-term perturbation $E = E(\tfrac{2}{15}, \tfrac{3}{4}, \tfrac{2}{4}, \tfrac{3}{16}, \tfrac{2}{16}, \dots) = C \cup (C + \tfrac{2}{15})$ of the Guthrie--Nymann Cantorval $C = E(3, 2; \tfrac{1}{4})$, we prove that $E$ is an achievable Cantorval, both $b = \tfrac{1}{24}$ and $a = \tfrac{2}{3}$ are left endpoints of distinct $E$-intervals, and yet for **no** $\epsilon > 0$ is $E \cap [a - \epsilon, a]$ a translate of $E \cap [b - \epsilon, b]$: explicitly, for every $r \ge 2$, the point $t_r = \frac{53}{60 \cdot 4^{2r-1}} \to 0^+$ satisfies $a - t_r \in E$ while $b - t_r \notin E$.

3. **Problem 32 (Disproved):** *Minimal representation characterization for Cantorvals.* The strictly decreasing 7-term multigeometric sequence
   $$(x_n) = \left(48, 32, 12, 8, 3, 2, 1;\; \tfrac{1}{64}\right)$$
   generates a Cantorval $E(x_n)$ and satisfies **$x_n > r_{n+1}$ for every $n \ge 1$** (so $\{n : x_n < r_{n+1}\} = \emptyset$ is finite; tightest ratio $r_{7k+1}/x_{7k} = \frac{235}{252} < 1$), yet $(x_n)$ is **not** a minimal representation: deleting the infinite subsequence $x_{7k} = 64^{-k}$ leaves the Guthrie--Nymann sequence $(3, 2; \tfrac{1}{4})$, whose achievement set is still a Cantorval.

*(Scope note: Other open problems in G\l\c{a}b & Prus-Wi\'{s}niowski's 36-problem survey are not addressed here.)*

All exact algebraic identities, rational bounds, and inequalities are independently verified by `verify_arxm30078.py`.

---

## 1. Disproof of Problem 9 (Multigeometric Positive-Measure Residue Conjecture)

**Problem 9 (G\l\c{a}b & Prus-Wi\'{s}niowski 2025, Sec. 2):** *Let $(k_1, \dots, k_m; \tfrac{1}{n})$ be a multigeometric series such that $k_i \in \mathbb{N}$, $\Sigma = \{\sigma_0 < \dots < \sigma_{n-1}\}$ has $n$ elements, none of $k_1, \dots, k_m$ is divisible by $n$, and $E(k_1, \dots, k_m; \tfrac{1}{n})$ has positive Lebesgue measure. Is it true that the set of remainders $t_i < n$ with $\sigma_i \equiv t_i \pmod n$ equals $\{0, 1, \dots, n - 1\}$?*

**Answer: NO.**

We first record a self-contained elementary lemma guaranteeing positive Lebesgue measure whenever a digit set is a complete residue system modulo $n$.

**Lemma 1.1.** *Let $n \ge 2$ and let $D' \subset \mathbb{Z}_{\ge 0}$ be a complete residue system modulo $n$ ($|D'| = n$ and $D' \bmod n = \{0, 1, \dots, n - 1\}$). Then the compact set $E' := \bigl\{\sum_{j=1}^\infty d_j n^{-j} : d_j \in D'\bigr\}$ satisfies $\lambda(E') \ge 1 > 0$.*

*Proof.* For each $k \ge 1$, set $D'_k := \bigl\{\sum_{j=0}^{k-1} d_j n^j : d_j \in D'\bigr\}$. By induction on $k$, $D'_k$ is a complete residue system modulo $n^k$: given $a \in \mathbb{Z}$, pick $d_0 \in D'$ with $d_0 \equiv a \pmod n$ and inductively pick $u \in D'_{k-1}$ with $u \equiv (a - d_0)/n \pmod{n^{k-1}}$, so $d_0 + n u \equiv a \pmod{n^k}$.

Now let $x \in [0, 1)$ be arbitrary. For every $k \ge 1$, choose $u_k \in D'_k$ with $u_k \equiv \lfloor n^k x \rfloor \pmod{n^k}$, and write $u_k = \lfloor n^k x \rfloor + m_k n^k$ with $m_k \in \mathbb{Z}$. Since $0 \le u_k \le \max(D') \frac{n^k - 1}{n - 1}$, every $m_k$ belongs to the finite set $\{-1, 0, \dots, \lfloor \max(D')/(n - 1) \rfloor\}$. Passing to a subsequence where $m_k = m$ is constant, the points $y_k := u_k / n^k \in E'$ (obtained by choosing $d_j = 0 \in D'$ for $j > k$ after translating $D'$ by $-\min D'$ if needed; here $0 \in D'$) satisfy $|y_k - (x + m)| = |\lfloor n^k x \rfloor / n^k - x| \le n^{-k} \to 0$. Since $E'$ is compact, $x + m \in E'$. Hence the projection $\pi : \mathbb{R} \to \mathbb{R}/\mathbb{Z}$ maps $E'$ surjectively onto $\mathbb{R}/\mathbb{Z}$. Because $\pi$ is measure-non-increasing ($\lambda_{\mathbb{R}/\mathbb{Z}}(\pi(A)) \le \lambda(A)$ for every Borel set $A \subset \mathbb{R}$), $\lambda(E') \ge \lambda_{\mathbb{R}/\mathbb{Z}}(\mathbb{R}/\mathbb{Z}) = 1$. $\square$

*(Remark: Alternatively, Theorem~\ref{NiteckiThm} of G\l\c{a}b & Prus-Wi\'{s}niowski's own survey already implies that $E'$ is an interval or a Cantorval, hence has nonempty interior and strictly positive Lebesgue measure.)*

**Theorem 1.2 (Counterexamples to Problem 9).**
1. *(Minimal coprime, $n = 12$):* Consider $(16, 16, 8, 1;\; \tfrac{1}{12})$. Then $\gcd(16, 16, 8, 1) = 1$, none of $16, 16, 8, 1$ is divisible by $12$, and
   $$\Sigma = \{0, 1, 8, 9, 16, 17, 24, 25, 32, 33, 40, 41\} = \{0, 1\} + \{0, 8, 16\} + 12 \cdot \{0, 2\}$$
   has $|\Sigma| = 12$, while $\Sigma \bmod 12 = \{0, 1, 4, 5, 8, 9\}$ has only $6$ residues. Yet
   $$E\!\left(16, 16, 8, 1;\; \tfrac{1}{12}\right) = \{0, 2\} + E\!\left(8, 8, 2, 1;\; \tfrac{1}{12}\right)$$
   has Lebesgue measure $\ge 1 > 0$.
2. *(Strictly distinct and coprime, $n = 28$):* Consider $(48, 32, 16, 8, 1;\; \tfrac{1}{28})$. All five parameters $48 > 32 > 16 > 8 > 1$ are strictly distinct with $\gcd = 1$, none is divisible by $28$, and
   $$\Sigma = \{0, 1\} + 8\{0, 1, \dots, 6\} + 28 \cdot \{0, 2\}$$
   has $|\Sigma| = 28$, while $\Sigma \bmod 28 = \{0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25\}$ has only $14$ residues. Yet
   $$E\!\left(48, 32, 16, 8, 1;\; \tfrac{1}{28}\right) = \{0, 2\} + E\!\left(24, 16, 8, 2, 1;\; \tfrac{1}{28}\right)$$
   has Lebesgue measure $\ge 1 > 0$.
3. *(Infinite coprime family):* For every odd integer $q \ge 3$ and $n = 4q$, take $(k_1, \dots, k_{q+1}; \tfrac{1}{4q}) = (\underbrace{16, \dots, 16}_{q-1}, 8, 1;\; \tfrac{1}{4q})$. Then $\gcd = 1$, $4q \nmid k_i$ for all $i$ (since $q \ge 3$ is odd, $q \nmid 4$ and $q \nmid 2$), $|\Sigma| = 4q$, $|\Sigma \bmod 4q| = 2q < 4q$, and $\lambda(E) \ge 1 > 0$.

*Proof.* For any odd $q \ge 3$ and $n = 4q$, let $\Sigma$ be a subset-sum set satisfying $\Sigma = \{0, 1\} + 8\{0, 1, \dots, q - 1\} + (4q) \cdot \{0, 2\}$ (verified directly for (1) with $q = 3$: $\{0, 8\} + \{0, 16\} + \{0, 16\} = 8\{0, 1, \dots, 5\} = 8\{0, 1, 2\} + 24\{0, 1\}$; for (2) with $q = 7$: $\{0, 8\} + \{0, 16\} + \{0, 32\} + \{0, 48\} = 8\{0, 1, \dots, 13\} = 8\{0, \dots, 6\} + 56\{0, 1\}$; and for (3): $\{0, 8\} + (q-1)\{0, 16\} = 8\{0, \dots, 2q - 1\} = 8\{0, \dots, q - 1\} + 8q\{0, 1\}$).

Then every element of $\Sigma$ is congruent to $0$ or $1 \pmod 4$, so $\Sigma$ misses all $2q$ residues congruent to $2$ or $3 \pmod 4$ and $|\Sigma \bmod 4q| = 2q < 4q$. On the other hand, writing each $x \in E = \sum_{j=1}^\infty \Sigma / n^j$ via independent choices $a_j \in \{0, 1\}$, $b_j \in 8\{0, \dots, q - 1\}$, and $c_j \in \{0, 2\}$:
$$\sum_{j=1}^\infty \frac{a_j + b_j + n c_j}{n^j} = c_1 + \sum_{j=1}^\infty \frac{(a_j + c_{j+1}) + b_j}{n^j}.$$
As $(a_j, b_j, c_j)$ range independently over their domains, $c_1$ ranges over $\{0, 2\}$ and $a_j + c_{j+1}$ ranges independently over $\{0, 1\} + \{0, 2\} = \{0, 1, 2, 3\}$. Thus
$$E = \{0, 2\} + \sum_{j=1}^\infty \frac{D'}{n^j}, \qquad D' := \{0, 1, 2, 3\} + 8\{0, 1, \dots, q - 1\}.$$
Check that $D'$ is a complete residue system modulo $n = 4q$: if $r_1 + 8 s_1 \equiv r_2 + 8 s_2 \pmod{4q}$ with $r_i \in \{0, 1, 2, 3\}$ and $s_i \in \{0, \dots, q - 1\}$, reducing modulo $4$ yields $r_1 = r_2$, and then $4q \mid 8(s_1 - s_2)$ gives $q \mid 2(s_1 - s_2)$, hence $s_1 = s_2$ since $q$ is odd. Thus $|D'| = 4q$ and $D' \bmod 4q = \{0, 1, \dots, 4q - 1\}$. By Lemma 1.1, $\lambda(E) \ge \lambda(\sum_{j=1}^\infty D' / n^j) \ge 1 > 0$. $\square$

*(Remark: Even without requiring $\gcd(k_i) = 1$, scaling directly gives counterexamples whose achievement set is the interval $[0, 2]$, such as $(2, 2, 2; \tfrac{1}{4})$ and strictly distinct $(10, 6, 4, 2; \tfrac{1}{12})$. Theorem 1.2 shows the conjecture remains false even under the strongest conceivable restrictions: $\gcd(k_i) = 1$, strictly distinct $k_i$, and $n \nmid k_i$.)*

---

## 2. Disproof of Problem 24 (Nymann--S\'{a}enz Analogue for Cantorval Interval Endpoints)

**Problem 24 (G\l\c{a}b & Prus-Wi\'{s}niowski 2025, Sec. 4):** *Is there an analogue of the Nymann--S\'{a}enz Lemma for endpoints of interval components of an achievable Cantorval? More precisely, if $E(x_n)$ is a Cantorval and $a$ and $b$ are left endpoints of two distinct $E$-intervals, does there exist $\epsilon > 0$ such that $E \cap [a - \epsilon, a]$ is a translate of $E \cap [b - \epsilon, b]$?*

**Answer: NO.**

Let $C := E(3, 2; \tfrac{1}{4}) = \bigl\{\sum_{j=1}^\infty d_j 4^{-j} : d_j \in \{0, 2, 3, 5\}\bigr\} \subset [0, \tfrac{5}{3}]$ be the Guthrie--Nymann Cantorval. We first prove two elementary self-contained properties of $C$.

**Lemma 2.1.** *The Guthrie--Nymann set $C = E(3, 2; \tfrac{1}{4})$ satisfies:*
1. *$[\tfrac{2}{3}, 1] \subseteq C$.*
2. *For every integer $m \ge 1$, the open interval $\bigl(\tfrac{2}{3} - \tfrac{1}{4^m},\; \tfrac{2}{3} - \tfrac{2}{3 \cdot 4^m}\bigr)$ is disjoint from $C$.*

*Proof.* (1) Define $C_0 := [0, \tfrac{5}{3}]$ and $C_{k+1} := \tfrac{1}{4}(\{0, 2, 3, 5\} + C_k)$, so $C = \bigcap_{k=0}^\infty C_k$. Set $M := [\tfrac{2}{3}, 1]$ and $N := [0, \tfrac{2}{3}]$. We prove $M \subseteq C_k$ and $N \subseteq C_k \cup (C_k - 1)$ by induction on $k$: for $k = 0$, $M, N \subseteq [0, \tfrac{5}{3}] = C_0$. Assuming the claim for $k$:
$$4 M = [\tfrac{8}{3}, 4] = (2 + M) \cup (3 + N) \cup (3 + M) \subseteq (2 + C_k) \cup \bigl((3 + C_k) \cup (2 + C_k)\bigr) \cup (3 + C_k) \subseteq 4 C_{k+1},$$
$$4 N = [0, \tfrac{8}{3}] = N \cup M \cup (1 + N) \cup (1 + M) \cup (2 + N) \subseteq \bigcup_{d \in \{-1, 0, 1, 2\}} (d + C_k) \subseteq 4\bigl(C_{k+1} \cup (C_{k+1} - 1)\bigr),$$
since $0, 2 \in \{0, 2, 3, 5\}$ and $-1, 1 \in \{0, 2, 3, 5\} - 4$. Intersecting over $k \ge 0$ gives $M = [\tfrac{2}{3}, 1] \subseteq C$.

(2) Induction on $m \ge 1$. For $m = 1$, the interval is $(\tfrac{5}{12}, \tfrac{1}{2})$: for $y = \tfrac{d_1}{4} + \tfrac{1}{4} y' \in C$ ($y' \in C \subseteq [0, \tfrac{5}{3}]$), $d_1 = 0 \implies y \le \tfrac{5}{12}$ and $d_1 \ge 2 \implies y \ge \tfrac{1}{2}$, so $(\tfrac{5}{12}, \tfrac{1}{2}) \cap C = \emptyset$. For $m \ge 2$, suppose $y = \tfrac{d_1}{4} + \tfrac{1}{4} y' \in C$ lies in $\bigl(\tfrac{2}{3} - \tfrac{1}{4^m}, \tfrac{2}{3} - \tfrac{2}{3 \cdot 4^m}\bigr)$. Since $\tfrac{2}{3} - \tfrac{1}{4^m} \ge \tfrac{29}{48} > \tfrac{5}{12}$ and $\tfrac{2}{3} < \tfrac{3}{4}$, we cannot have $d_1 = 0$ (which gives $y \le \tfrac{5}{12}$) or $d_1 \in \{3, 5\}$ (which gives $y \ge \tfrac{3}{4}$). Hence $d_1 = 2$ is forced, so $y' = 4y - 2 \in C$ lies in $\bigl(\tfrac{2}{3} - \tfrac{1}{4^{m-1}}, \tfrac{2}{3} - \tfrac{2}{3 \cdot 4^{m-1}}\bigr)$, contradicting the induction hypothesis. $\square$

**Theorem 2.2 (Counterexample to Problem 24).** *Let $(x_n)$ be the convergent positive series obtained by adjoining the single term $x_0 = \tfrac{2}{15}$ to the Guthrie--Nymann series $(3, 2; \tfrac{1}{4})$, so that*
$$E := E(x_n) = C \cup \left(C + \tfrac{2}{15}\right).$$
*Then:*
1. *$E$ is an achievable Cantorval.*
2. *$b := \tfrac{1}{24}$ and $a := \tfrac{2}{3}$ are left endpoints of two distinct $E$-intervals.*
3. *For every $\epsilon > 0$, $E \cap [a - \epsilon, a]$ is **not** a translate of $E \cap [b - \epsilon, b]$.*

*Proof.* For each $m \ge 1$, denote $I_m := \bigl(\tfrac{2}{3 \cdot 4^m},\; \tfrac{1}{4^m}\bigr)$.

**Step 1 ($E$ is an achievable Cantorval and $b = \tfrac{1}{24}$ is a left endpoint).** Since $C + \tfrac{2}{15} \subseteq [\tfrac{2}{15}, \infty)$, we have $E \cap [0, \tfrac{2}{15}) = C \cap [0, \tfrac{2}{15})$. Using $C \supseteq \tfrac{1}{16} C$ (taking $d_1 = d_2 = 0$), Lemma 2.1(1) gives $[\tfrac{1}{24}, \tfrac{1}{16}] = \tfrac{1}{16}[\tfrac{2}{3}, 1] \subseteq C \cap [0, \tfrac{2}{15}) \subseteq E$ (as $\tfrac{1}{16} < \tfrac{2}{15}$). On the other hand, for every $m \ge 3$, $b - I_m = \tfrac{1}{16}(\tfrac{2}{3} - I_{m-2}) \subseteq (0, \tfrac{1}{24}) \subset [0, \tfrac{2}{15})$. Since $C \cap [0, \tfrac{5}{48}] = \tfrac{1}{16} C$ (any $y \in C$ with $d_1 > 0$ or $d_2 > 0$ satisfies $y \ge \tfrac{1}{8} > \tfrac{5}{48}$) and $\tfrac{1}{24} < \tfrac{5}{48}$, Lemma 2.1(2) yields $(b - I_m) \cap E = (b - I_m) \cap C = \tfrac{1}{16}((\tfrac{2}{3} - I_{m-2}) \cap C) = \emptyset$ for all $m \ge 3$. Thus $E$ contains a nontrivial interval and infinitely many gaps accumulating at $b = \tfrac{1}{24}$ from the left; by the Guthrie--Nymann Classification Theorem, $E$ is an achievable Cantorval, and $b = \tfrac{1}{24}$ is the left endpoint of an $E$-interval.

**Step 2 ($a = \tfrac{2}{3}$ is a left endpoint of an $E$-interval).** By Lemma 2.1(1), $[\tfrac{2}{3}, 1] \subseteq C \subseteq E$. We claim that for every $r \ge 1$, the open interval $a - I_{2r} = \bigl(\tfrac{2}{3} - \tfrac{1}{4^{2r}},\; \tfrac{2}{3} - \tfrac{2}{3 \cdot 4^{2r}}\bigr)$ is disjoint from $E = C \cup (C + \tfrac{2}{15})$. Disjointness from $C$ is Lemma 2.1(2). Translating by $-\tfrac{2}{15}$ (noting $\tfrac{2}{3} - \tfrac{2}{15} = \tfrac{8}{15}$), it remains to prove by induction on $r \ge 1$ that
$$G_r := \left(\tfrac{8}{15} - \tfrac{1}{4^{2r}},\;\; \tfrac{8}{15} - \tfrac{2}{3 \cdot 4^{2r}}\right) \quad \text{is disjoint from } C.$$
- *Base case $r = 1$:* $G_1 = (\tfrac{8}{15} - \tfrac{1}{16}, \tfrac{8}{15} - \tfrac{1}{24}) = (\tfrac{113}{240}, \tfrac{118}{240}) \subset (\tfrac{100}{240}, \tfrac{120}{240}) = (\tfrac{5}{12}, \tfrac{1}{2})$, which is disjoint from $C$ by Lemma 2.1(2).
- *Inductive step $r \ge 2$:* Suppose $y = \tfrac{d_1}{4} + \tfrac{d_2}{16} + \tfrac{1}{16} y' \in C \cap G_r$. Since $\tfrac{8}{15} - \tfrac{1}{4^{2r}} \ge \tfrac{8}{15} - \tfrac{1}{256} > \tfrac{1}{2} > \tfrac{5}{12}$ and $\tfrac{8}{15} < \tfrac{3}{4}$, we must have $d_1 = 2$. Then $y_1 := 4y - 2 = \tfrac{d_2}{4} + \tfrac{1}{4} y' \in C$ satisfies $0 < y_1 < \tfrac{2}{15} < \tfrac{1}{2}$, which forces $d_2 = 0$. Hence $y' = 4 y_1 = 16y - 8 \in C \cap G_{r-1}$ (since $16 \cdot \tfrac{8}{15} - 8 = \tfrac{8}{15}$), contradicting the induction hypothesis.

Thus $(a - I_{2r}) \cap E = \emptyset$ for all $r \ge 1$, so gaps of $E$ accumulate at $a = \tfrac{2}{3}$ from the left. Hence $a = \tfrac{2}{3}$ is the left endpoint of an $E$-interval (distinct from the $E$-interval starting at $b = \tfrac{1}{24}$, since $b < \tfrac{1}{16} < \tfrac{2}{3}$ and gaps separate them).

**Step 3 (No local translation).** For every $r \ge 2$, define the explicit point $y_r \in C$ (base-4 digits $(2, 0)^{r-1}$ followed by $0, 5, 0, 0, \dots$):
$$y_r := \sum_{j=1}^{r-1} \frac{2}{4^{2j-1}} + \frac{5}{4^{2r}} = \frac{8}{15}\left(1 - \frac{1}{4^{2r-2}}\right) + \frac{5}{4^{2r}} \in C,$$
and set
$$t_r := \frac{8}{15} - y_r = \frac{1}{4^{2r-1}}\left(\frac{32}{15} - \frac{5}{4}\right) = \frac{53}{60 \cdot 4^{2r-1}} > 0.$$
Observe that $\tfrac{2}{3} = \tfrac{40}{60} < \tfrac{53}{60} < 1$, so $t_r \in I_{2r-1}$ for every $r \ge 2$. Therefore:
- Since $2r - 1 \ge 3$, Step 1 gives $b - t_r \in b - I_{2r-1}$, hence **$b - t_r \notin E$**.
- Yet $a - t_r = \tfrac{2}{3} - (\tfrac{8}{15} - y_r) = \tfrac{2}{15} + y_r \in C + \tfrac{2}{15} \subseteq E$, hence **$a - t_r \in E$**.

If $E \cap [a - \epsilon, a]$ were a translate of $E \cap [b - \epsilon, b]$ for some $\epsilon > 0$, then since $a = \max(E \cap [a - \epsilon, a])$ and $b = \max(E \cap [b - \epsilon, b])$, the translation would necessarily be $x \mapsto x + (a - b)$, requiring $a - t \in E \iff b - t \in E$ for all $t \in [0, \epsilon]$. Choosing $r \ge 2$ with $t_r < \epsilon$ gives an immediate contradiction. $\square$

---

## 3. Disproof of Problem 32 (Minimal Representation Characterization for Cantorvals)

**Problem 32 (G\l\c{a}b & Prus-Wi\'{s}niowski 2025, Sec. 6):** *A sequence $(x_n)$ is a minimal representation of a Cantorval or a multi-interval set if removing any infinite subsequence changes the topological type of the achievement set. It is known that if $E$ is an achievable multi-interval set, then $(x_n)$ is a minimal representation for $E$ if and only if $x_n < r_{n+1}$ for only finitely many $n$ (where $r_m = \sum_{i > m} x_i$). Does this characterization remain valid when $E$ is a Cantorval?*

**Answer: NO.**

**Theorem 3.1 (Counterexample to Problem 32).** *Let $(x_n)$ be the strictly decreasing multigeometric sequence*
$$(x_n) := \left(48, 32, 12, 8, 3, 2, 1;\; \tfrac{1}{64}\right),$$
*i.e., $x_{7(k-1) + i} = b_i / 64^k$ for $k \ge 1$ and $(b_1, \dots, b_7) = (48, 32, 12, 8, 3, 2, 1)$. Then:*
1. *$E(x_n)$ is an achievable Cantorval.*
2. *$x_n > r_{n+1}$ for **every** $n \ge 1$ (so $\{n \in \mathbb{N} : x_n < r_{n+1}\} = \emptyset$ is finite).*
3. *$(x_n)$ is **not** a minimal representation of $E(x_n)$: deleting the infinite subsequence $(x_{7k})_{k \ge 1} = (64^{-k})_{k \ge 1}$ yields the Guthrie--Nymann sequence $(3, 2; \tfrac{1}{4})$, whose achievement set is still a Cantorval.*

*Proof.* Observe that $(x_n)$ is the decreasing merge of the Guthrie--Nymann sequence $(a_m) = (3, 2; \tfrac{1}{4})$ (since $\tfrac{48}{64} = \tfrac{3}{4}, \tfrac{32}{64} = \tfrac{2}{4}, \tfrac{12}{64} = \tfrac{3}{16}, \tfrac{8}{64} = \tfrac{2}{16}, \tfrac{3}{64}, \tfrac{2}{64}$) and the sparse subsequence $(x_{7k})_{k \ge 1} = (4^{-3k})_{k \ge 1}$. This immediately proves (3), since deleting $(x_{7k})_{k \ge 1}$ leaves $E(3, 2; \tfrac{1}{4})$, which is a Cantorval.

For (1), $E(x_n) = C + E(64^{-k}) \supseteq C \supseteq [\tfrac{2}{3}, 1]$ contains a nontrivial interval (Lemma 2.1(1)). We show $E(x_n)$ also has infinitely many disjoint open gaps: for every $k \ge 1$, define
$$J_k := \frac{1}{4^{3k - 2}} \left(\frac{121}{252},\; \frac{1}{2}\right).$$
Let $s \in E(x_n)$ be any subsum.
- If $s$ includes at least one term from $\{a_{2j-1}, a_{2j} : 1 \le j \le 3k - 1\} \cup \{x_{7i} : 1 \le i \le k - 1\}$, then since the smallest such term is $a_{2(3k-1)} = \tfrac{2}{4^{3k-1}} = \tfrac{1}{2 \cdot 4^{3k-2}}$ (while $x_{7(k-1)} = \tfrac{1}{4^{3k-3}} = \tfrac{4}{4^{3k-2}}$ for $k \ge 2$), we have $s \ge \tfrac{1}{2 \cdot 4^{3k-2}}$.
- Otherwise, $s$ is a subsum solely of $\{a_{2j-1}, a_{2j} : j \ge 3k\} \cup \{x_{7i} : i \ge k\}$, so
  $$s \le \sum_{j = 3k}^\infty \frac{5}{4^j} + \sum_{i = k}^\infty \frac{1}{4^{3i}} = \frac{5}{3 \cdot 4^{3k - 1}} + \frac{64}{63 \cdot 4^{3k}} = \frac{1}{4^{3k - 2}}\left(\frac{5}{12} + \frac{4}{63}\right) = \frac{121}{252 \cdot 4^{3k - 2}}.$$

Hence $J_k \cap E(x_n) = \emptyset$ for every $k \ge 1$, with $0 \in E(x_n)$ to the left of $J_k$ and $\tfrac{1}{2 \cdot 4^{3k-2}} \in E(x_n)$ to the right. By the Guthrie--Nymann Classification Theorem, $E(x_n)$ is a Cantorval.

For (2), each block sums to $48 + 32 + 12 + 8 + 3 + 2 + 1 = 106$, so the tail after block $k$ (rescaled by $64^k$) is $T := \sum_{j=1}^\infty 106 / 64^j = \tfrac{106}{63}$. For every $k \ge 1$, multiplying by $64^k$ checks all seven residue classes modulo $7$:
- $n = 7k - 6$: $64^k r_{n+1} = 12 + 8 + 3 + 2 + 1 + \tfrac{106}{63} = \tfrac{1744}{63} < 48 = 64^k x_n$;
- $n = 7k - 5$: $64^k r_{n+1} = 8 + 3 + 2 + 1 + \tfrac{106}{63} = \tfrac{988}{63} < 32 = 64^k x_n$;
- $n = 7k - 4$: $64^k r_{n+1} = 3 + 2 + 1 + \tfrac{106}{63} = \tfrac{484}{63} < 12 = 64^k x_n$;
- $n = 7k - 3$: $64^k r_{n+1} = 2 + 1 + \tfrac{106}{63} = \tfrac{295}{63} < 8 = 64^k x_n$;
- $n = 7k - 2$: $64^k r_{n+1} = 1 + \tfrac{106}{63} = \tfrac{169}{63} < 3 = 64^k x_n$;
- $n = 7k - 1$: $64^k r_{n+1} = \tfrac{106}{63} < 2 = 64^k x_n$;
- $n = 7k$: $64^k r_{n+1} = \tfrac{1}{64}\bigl(32 + 12 + 8 + 3 + 2 + 1 + \tfrac{106}{63}\bigr) = \tfrac{3760}{4032} = \tfrac{235}{252} < 1 = 64^k x_n$.

Thus $x_n > r_{n+1}$ holds for every $n \ge 1$. $\square$
