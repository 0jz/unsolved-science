# Resolution of ARXM-30144, Problem 1 (Question 1.2): Polynomial Upper and Matching Lower Bounds on Branching Degree in the Gilbert–Steiner Problem

**Problem:** `ARXM-30144` — *Open problems from the Length Optimization event at MDS 2026* ([arXiv:2611.03403](https://arxiv.org/abs/2611.03403)), Section 1, **Question 1.2** (posed by Danila Cherkashin, following [arXiv:2507.13532](https://arxiv.org/abs/2507.13532)).

> **Scope note:** `ARXM-30144` records five open problems collected during the Minisymposium on Length Optimization at MDS 2026. This submission resolves **Problem 1 (Question 1.2)** — the headline problem listed in the catalog statement — by establishing matching (up to a $\log d$ factor) polynomial upper and lower bounds of order $d^{\frac{1}{2(1-p)}}$ for fixed $p \in (1/2, 1)$ and large $d$, together with a stretched-exponential lower bound $\exp(\Omega(\sqrt{d}))$ on the follow-up question of a $p$-independent bound. Problems 2–5 of the collection are not addressed here.

---

## 1. Main Results

Consider the finite Gilbert–Steiner problem in $\mathbb{R}^d$ ($d \ge 2$) with cost function $c(x) = x^p$ for a fixed exponent $p \in (1/2, 1)$. Let $D_{\mathrm{branch}}(d, p)$ denote the maximum possible degree of a branching point in a minimal Gilbert–Steiner flow in $\mathbb{R}^d$, and let $D_{\mathrm{source}}(d, p)$ denote the maximum possible degree of a source (or sink) terminal in a minimal flow.

Previously (Cherkashin 2025, [arXiv:2507.13532](https://arxiv.org/abs/2507.13532); MDS 2026, [arXiv:2611.03403](https://arxiv.org/abs/2611.03403)):
- For $d = 2$ or $p < 1/2$, $D_{\mathrm{branch}}(d, p) = 3$.
- For $p = 1/2$, $D_{\mathrm{branch}}(d, 1/2) = d + 1$ and $D_{\mathrm{source}}(d, 1/2) \ge 2d$.
- For fixed $p \in (1/2, 1)$ and large $d$, the best known lower bound was linear ($D_{\mathrm{branch}}(d, p) \ge d + 1$), and the best known upper bound was the exponential spherical-code bound $A(d, \alpha(p)) = 2^{\Theta_p(d)}$ derived from the pairwise angle threshold $\cos \alpha(p) = 2^{2p-1} - 1$.

We determine the polynomial growth rate $\frac{1}{2(1-p)}$ from both sides:

### Theorem 1 (Polynomial Upper Bound for Arbitrary Positive Masses)
Let $d \ge 2$ and $p \in (1/2, 1)$. Suppose $e_1, \dots, e_N \in S^{d-1} \subset \mathbb{R}^d$ are unit vectors and $m_1, \dots, m_N > 0$ are positive masses satisfying the local splitting optimality condition
$$\left\| \sum_{i \in I} m_i^p e_i \right\|^2 \le \left( \sum_{i \in I} m_i \right)^{2p} \qquad \text{for all } I \subseteq \{1, \dots, N\}. \tag{$\star$}$$
Then
$$N \le \left( 2 + \left\lfloor \frac{\log_2(3 d)}{1 - p} \right\rfloor \right) \left( \frac{16 p}{2p - 1} \, d \right)^{\frac{1}{2(1 - p)}} = O_p\!\left( d^{\frac{1}{2(1 - p)}} \log d \right).$$
Consequently, for every minimal Gilbert–Steiner flow in $\mathbb{R}^d$ with cost $c(x) = x^p$ (arbitrary finite measures $\mu^+, \mu^-$, arbitrary positive edge masses):
$$D_{\mathrm{source}}(d, p) \le U(d, p), \qquad D_{\mathrm{branch}}(d, p) \le 2 \, U(d, p),$$
where $U(d, p) := \left( 2 + \left\lfloor \frac{\log_2(3 d)}{1 - p} \right\rfloor \right) \left( \frac{16 p}{2p - 1} \, d \right)^{\frac{1}{2(1 - p)}}$. (For a single-source branching point, $D_{\mathrm{branch}}^{(1)}(d, p) \le U(d, p) + 1$.)

### Theorem 2 (Sharp Equal-Mass Upper Bound)
Under the hypotheses of Theorem 1, if $m_1 = m_2 = \dots = m_N > 0$, then the $\log d$ factor disappears:
$$N \le 2 \left( \frac{d}{2p - 1} \right)^{\frac{1}{2(1 - p)}}.$$

### Theorem 3 (Matching Superlinear Polynomial Lower Bound)
For every fixed $p \in (1/2, 1)$, let
$$c_p := \left( \frac{(1 - p)(1 - 2^{2p - 2})}{16} \right)^{\frac{1}{2(1 - p)}} > 0.$$
There exists $d_0(p)$ such that for every integer $d \ge d_0(p)$, letting $m := \left\lfloor c_p (d - 1)^{\frac{1}{2(1 - p)}} \right\rfloor$, there exist unit vectors $e_1, \dots, e_{2m}, e \in S^{d-1}$ satisfying the Volz–Brazil–Ras–Swanepoel–Thomas optimality conditions (Theorem 1.3 of [arXiv:2611.03403](https://arxiv.org/abs/2611.03403)) with unit masses $m_1 = \dots = m_{2m} = 1$:
$$\sum_{i=1}^{2m} e_i + (2m)^p e = 0, \qquad \left\| \sum_{i \in I} e_i \right\|^2 \le |I|^{2p} \quad \forall I \subseteq \{1, \dots, 2m\}.$$
Therefore, for all $d \ge d_0(p)$,
$$D_{\mathrm{branch}}(d, p) \ge 2m + 1 = \Omega_p\!\left( d^{\frac{1}{2(1 - p)}} \right), \qquad D_{\mathrm{source}}(d, p) \ge 2m = \Omega_p\!\left( d^{\frac{1}{2(1 - p)}} \right).$$
In particular, for equal-mass stars, the exact asymptotic order is $\Theta_p\!\left( d^{\frac{1}{2(1 - p)}} \right)$.

We also record an explicit deterministic construction (Proposition 4, lifting the cross-polytope in $\mathbb{R}^{d-1}$) attaining branching degree $2d - 1 > d + 1$ for all $d \ge d_1(p)$ (e.g. $d \ge 4$ for $p = 0.9$, $d \ge 7$ for $p = 0.75$).

### Theorem 5 (Superpolynomial Lower Bound for Uniform-in-$p$ Branching Degree)
Addressing Cherkashin's closing question on whether a $p$-independent upper bound $f(d)$ exists for every $d > 2$: choosing $p = 1 - 12 / \sqrt{d}$ in the construction of Theorem 3 yields, for all $d \ge 10^4$, an optimal star flow in $\mathbb{R}^d$ of branching degree at least $\exp(0.075 \sqrt{d})$. Hence any $p$-independent bound on branching degree in $\mathbb{R}^d$ (if one exists) must grow at least as $\exp(\Omega(\sqrt{d}))$ and cannot be polynomial in $d$.

---

## 2. Proof of Theorems 1 and 2 (Upper Bounds)

### 2.1 Reduction from Any Branching Point to ($\star$)
Let $o \in \mathbb{R}^d$ be any vertex (branching point or terminal) in a minimal Gilbert–Steiner flow. Partition its incident edges into outgoing edges $E^+$ (carrying positive mass $m_i > 0$ from $o$ to $p_i = o + \ell_i e_i$, $\ell_i > 0$, $e_i \in S^{d-1}$) and incoming edges $E^-$ (carrying mass $|m_j| > 0$ from $p_j = o + \ell_j e_j$ to $o$).

For any nonempty $I \subseteq E^+$ and any unit vector $u \in S^{d-1}$, consider the competitor obtained for sufficiently small $t > 0$ by introducing a vertex $o' = o + t u$, redirecting the edges $\{o p_i : i \in I\}$ to $\{o' p_i : i \in I\}$, and adding an edge $o o'$ carrying mass $M_I := \sum_{i \in I} m_i$. Flow conservation holds at $o$, $o'$, and all $p_i$. By subadditivity of $c(x) = x^p$ (if $o'$ coincides with an existing edge, merging only lowers cost), minimality implies
$$0 \le \lim_{t \to 0^+} \frac{1}{t} \left( \sum_{i \in I} m_i^p \left(\|p_i - o - t u\| - \|p_i - o\|\right) + M_I^p t \right) = M_I^p - \left\langle \sum_{i \in I} m_i^p e_i, \, u \right\rangle.$$
Taking $u$ codirected with $\sum_{i \in I} m_i^p e_i$ yields ($\star$) for all $I \subseteq E^+$. Applying the identical splitting argument (with reversed orientation) to $E^-$ yields ($\star$) for all $J \subseteq E^-$. Hence $\deg(o) = |E^+| + |E^-| \le 2 U(d, p)$.

### 2.2 Lemma 1 (Pairwise Inner Product Decay for Unequal Masses)
For any $i \neq j$ with $m_i \ge m_j > 0$ satisfying ($\star$) on $I = \{i, j\}$, let $t := m_j / m_i \in (0, 1]$. Then
$$\langle e_i, e_j \rangle \le \frac{3}{2} \, t^{1 - p}.$$

**Proof.** Expanding $\|m_i^p e_i + m_j^p e_j\|^2 \le (m_i + m_j)^{2p}$ and dividing by $2 m_i^p m_j^p = 2 m_i^{2p} t^p$ gives
$$\langle e_i, e_j \rangle \le \frac{(1 + t)^{2p} - 1 - t^{2p}}{2 t^p} \le \frac{(1 + t)^{2p} - 1}{2 t^p}.$$
Since $2p \in (1, 2)$, the function $x \mapsto x^{2p}$ is convex on $[1, 2]$. Writing $1 + t = (1 - t)\cdot 1 + t \cdot 2$ gives $(1 + t)^{2p} \le (1 - t) + 2^{2p} t = 1 + (2^{2p} - 1)t \le 1 + 3t$ (as $2^{2p} < 4$). Dividing by $2 t^p$ yields $\langle e_i, e_j \rangle \le \frac{3}{2} t^{1 - p}$. $\square$

### 2.3 Lemma 2 (Single-Bucket Projection and Gram Bounds)
Suppose $B \subseteq \{1, \dots, N\}$ has size $n_B = |B|$ and all masses in $B$ satisfy $m \le m_i \le 2m$ for some $m > 0$. Then:
1. For every $z \in S^{d-1}$ and every $I \subseteq B$, $\sum_{i \in I} |\langle z, e_i \rangle| \le 2 |I|^p$. (If all $m_i = m$ are equal, the factor $2$ sharpens to $2^{1-p}$.)
2. For every $z \in S^{d-1}$, $\sum_{i \in B} \langle z, e_i \rangle^2 \le \frac{4}{2p - 1} n_B^{2p - 1}$. (For equal masses: $\frac{4^{1-p}}{2p - 1} n_B^{2p - 1}$.)
3. $\sum_{i, j \in B} \langle e_i, e_j \rangle^2 \le \frac{4}{2p - 1} n_B^{2p}$ and $\sum_{i, j \in B} \langle e_i, e_j \rangle \le 4 n_B^{2p}$.

**Proof.**
1. Split $I = I_+ \sqcup I_-$ with $I_+ = \{i \in I : \langle z, e_i \rangle \ge 0\}$ and $I_- = \{i \in I : \langle z, e_i \rangle < 0\}$. Since $w_i := (m_i / m)^p \ge 1$ on $B$,
$$\sum_{i \in I_+} \langle z, e_i \rangle \le \sum_{i \in I_+} w_i \langle z, e_i \rangle = m^{-p} \left\langle z, \sum_{i \in I_+} m_i^p e_i \right\rangle \le m^{-p} \left( \sum_{i \in I_+} m_i \right)^p \le 2^p |I_+|^p,$$
and similarly $\sum_{i \in I_-} (-\langle z, e_i \rangle) \le 2^p |I_-|^p$. By concavity of $x \mapsto x^p$, $|I_+|^p + |I_-|^p \le 2^{1 - p} (|I_+| + |I_-|)^p = 2^{1-p} |I|^p$, so multiplying by $2^p$ gives $\sum_{i \in I} |\langle z, e_i \rangle| \le 2 |I|^p$. (When $m_i = m$, the factor $2^p$ is $1$, giving $2^{1-p} |I|^p$.)

2. Sort $\{|\langle z, e_i \rangle| : i \in B\}$ in nonincreasing order as $a_1 \ge a_2 \ge \dots \ge a_{n_B} \ge 0$. Applying part (1) to the top $k$ indices gives $k a_k \le \sum_{j=1}^k a_j \le 2 k^p$, hence $a_k \le 2 k^{p - 1}$ for all $1 \le k \le n_B$. Squaring and summing:
$$\sum_{i \in B} \langle z, e_i \rangle^2 = \sum_{k=1}^{n_B} a_k^2 \le 4 \sum_{k=1}^{n_B} k^{2p - 2} \le \frac{4}{2p - 1} n_B^{2p - 1}.$$
Here $\sum_{k=1}^n k^{2p-2} \le \frac{n^{2p-1}}{2p-1}$ follows by induction on $n$: the base $n=1$ is $1 \le \frac{1}{2p-1}$, and the step $(n+1)^{2p-2} \le \frac{(n+1)^{2p-1} - n^{2p-1}}{2p-1}$ rearranges to $\left(1 - \frac{1}{n+1}\right)^{2p-1} \le 1 - \frac{2p-1}{n+1}$, which holds by Bernoulli's inequality since $2p - 1 \in (0, 1)$.

3. Applying part (2) to each unit vector $z = e_j$ ($j \in B$) and summing over $j \in B$ yields
$$\sum_{i, j \in B} \langle e_i, e_j \rangle^2 = \sum_{j \in B} \sum_{i \in B} \langle e_j, e_i \rangle^2 \le \sum_{j \in B} \frac{4}{2p - 1} n_B^{2p - 1} = \frac{4}{2p - 1} n_B^{2p}.$$
For the second inequality, if $v := \sum_{i \in B} e_i \neq 0$, take $z = v / \|v\| \in S^{d-1}$; part (1) gives $\|v\| = \sum_{i \in B} \langle z, e_i \rangle \le 2 n_B^p$, hence $\sum_{i, j \in B} \langle e_i, e_j \rangle = \|v\|^2 \le 4 n_B^{2p}$. $\square$

### 2.4 Lemma 3 (Coordinate Cauchy–Schwarz Lower Bound)
For any finite set $S$ of unit vectors $e_i \in S^{d-1} \subset \mathbb{R}^d$,
$$\sum_{i, j \in S} \langle e_i, e_j \rangle^2 \ge \frac{|S|^2}{d}.$$

**Proof.** Writing $e_i = (e_{i, 1}, \dots, e_{i, d})$ in an orthonormal basis,
$$\sum_{i, j \in S} \langle e_i, e_j \rangle^2 = \sum_{r, s = 1}^d \left(\sum_{i \in S} e_{i, r} e_{i, s}\right)^2 \ge \sum_{r=1}^d \left(\sum_{i \in S} e_{i, r}^2\right)^2 \ge \frac{1}{d} \left(\sum_{r=1}^d \sum_{i \in S} e_{i, r}^2\right)^2 = \frac{|S|^2}{d}. \quad \square$$

### 2.5 Proof of Theorem 2 (Equal Masses)
Combine Lemma 3 with the equal-mass version of Lemma 2(3) on $B = \{1, \dots, N\}$:
$$\frac{N^2}{d} \le \sum_{i, j = 1}^N \langle e_i, e_j \rangle^2 \le \frac{4^{1 - p}}{2p - 1} N^{2p}.$$
Thus $N^{2(1-p)} \le \frac{4^{1-p}}{2p-1} d$, and raising to $\frac{1}{2(1-p)}$ yields $N \le 2 \left(\frac{d}{2p - 1}\right)^{\frac{1}{2(1 - p)}}$. $\square$

### 2.6 Proof of Theorem 1 (Arbitrary Positive Masses)
Partition $\{1, \dots, N\}$ into dyadic mass buckets $B_r := \{i : 2^r \le m_i < 2^{r+1}\}$ ($r \in \mathbb{Z}$), and set
$$K := 2 + \left\lfloor \frac{\log_2(3 d)}{1 - p} \right\rfloor \ge 2.$$
Split $\{1, \dots, N\}$ into $K$ residue classes $S_s := \bigcup_{r \equiv s \pmod K} B_r$ ($s = 0, \dots, K - 1$), with $N_s := |S_s| = \sum_{r \equiv s \pmod K} n_r$ where $n_r := |B_r|$.

Fix $s \in \{0, \dots, K - 1\}$ and let $\varepsilon := \frac{1}{2 d} \in (0, 1/4]$. For any $i \in B_r$ and $j \in B_{r'}$ with $r, r' \equiv s \pmod K$ and $r \neq r'$, we have $|r - r'| \ge K$, so $\min(m_i, m_j) / \max(m_i, m_j) < 2^{1 - K}$. By Lemma 1 and our choice of $K$,
$$\langle e_i, e_j \rangle \le \frac{3}{2} 2^{(1 - K)(1 - p)} \le \frac{1}{2 d} = \varepsilon.$$
Since $\langle e_i, e_j \rangle \ge -1$, every cross-bucket pair $(i, j)$ in $S_s$ satisfies $(\langle e_i, e_j \rangle + 1)(\langle e_i, e_j \rangle - \varepsilon) \le 0$.

Now compare two bounds on $\Sigma_s := \sum_{i, j \in S_s} (\langle e_i, e_j \rangle + 1)(\langle e_i, e_j \rangle - \varepsilon)$:
- **Lower bound:** Using Lemma 3 and $\sum_{i, j \in S_s} \langle e_i, e_j \rangle = \left\|\sum_{i \in S_s} e_i\right\|^2 \ge 0$,
  $$\Sigma_s = \sum_{i, j \in S_s} \langle e_i, e_j \rangle^2 + (1 - \varepsilon) \sum_{i, j \in S_s} \langle e_i, e_j \rangle - \varepsilon N_s^2 \ge \left(\frac{1}{d} - \varepsilon\right) N_s^2 = \frac{N_s^2}{2 d}.$$
- **Upper bound:** Dropping nonpositive cross-bucket terms and $-\varepsilon n_r^2 \le 0$, and applying Lemma 2(3) to each bucket $B_r \subseteq S_s$,
  $$\Sigma_s \le \sum_{r \equiv s \pmod K} \sum_{i, j \in B_r} \left(\langle e_i, e_j \rangle^2 + (1 - \varepsilon) \langle e_i, e_j \rangle\right) \le \sum_{r \equiv s \pmod K} \left(\frac{4}{2p - 1} + 4\right) n_r^{2p} = \frac{8 p}{2p - 1} \sum_{r \equiv s \pmod K} n_r^{2p}.$$
  Since $2p > 1$ and $n_r \ge 0$, $\sum_{r \equiv s \pmod K} n_r^{2p} \le \left(\sum_{r \equiv s \pmod K} n_r\right)^{2p} = N_s^{2p}$.

Combining both bounds gives $\frac{N_s^2}{2 d} \le \frac{8p}{2p - 1} N_s^{2p}$, hence $N_s \le \left(\frac{16 p}{2p - 1} d\right)^{\frac{1}{2(1 - p)}}$. Summing over $s = 0, \dots, K - 1$ completes the proof. $\square$

---

## 3. Proof of Theorem 3, Proposition 4, and Theorem 5 (Lower Bounds)

### 3.1 Cone-Lifted Antipodal Reduction
Fix $d \ge 3$, $p \in (1/2, 1)$, and $m \ge 1$, and set $n = 2m$, $a = n^{p - 1} \in (0, 1)$, and $e = (0, \dots, 0, 1) \in S^{d-1}$. Given any $m$ unit vectors $u_1, \dots, u_m \in S^{d-2} \subset e^\perp \cong \mathbb{R}^{d-1}$, define $2m$ unit vectors in $S^{d-1}$ by
$$e_j := -a e + \sqrt{1 - a^2} \, u_j, \qquad e_{m + j} := -a e - \sqrt{1 - a^2} \, u_j \qquad (1 \le j \le m).$$
Clearly $\sum_{i=1}^{2m} e_i = -2m a e = -(2m)^p e$, so equation (1) of Theorem 1.3 holds with unit masses $m_1 = \dots = m_{2m} = 1$.

For any subset $I \subseteq \{1, \dots, 2m\}$ of size $k = |I|$, let $v_I := \sum_{i \in I} u_i$ (with $u_{m+j} := -u_j$). Condition (2) of Theorem 1.3 reads
$$(1 - a^2) \|v_I\|^2 \le k^{2p} - k^2 a^2 =: \Phi(k).$$

**Lemma 4 (Monotonicity and Complement Symmetry of $\Phi$).** For $p \in (1/2, 1)$ and $n = 2m$:
1. $\Phi(k)$ is strictly increasing on $[0, m]$;
2. $\Phi(k) < \Phi(n - k)$ for all $k \in (0, m)$.

*Proof.* Set $x = k / n \in [0, 1/2]$ so $\Phi(k) = n^{2p} (x^{2p} - x^2)$.
1. $\frac{d}{dx}(x^{2p} - x^2) = 2x (p x^{2p - 2} - 1) \ge 2x (p \cdot 2^{2 - 2p} - 1) > 0$ on $(0, 1/2)$, because $g(p) := \ln p + (2 - 2p)\ln 2$ is strictly concave on $[1/2, 1]$ with $g(1/2) = g(1) = 0$.
2. Let $h(x) := ((1 - x)^{2p} - (1 - x)^2) - (x^{2p} - x^2)$. Then $h(0) = h(1/2) = 0$ and $h''(x) = 2p(2p - 1)((1 - x)^{2p - 2} - x^{2p - 2}) < 0$ on $(0, 1/2)$ since $2p - 2 < 0$ and $1 - x > x$. Thus $h(x) > 0$ on $(0, 1/2)$. $\square$

Since $\sum_{i=1}^{2m} u_i = 0$, we have $\|v_I\| = \|v_{I^c}\|$. If $|I| > m$, replacing $I$ by $I^c$ preserves $\|v_I\|$ and lowers $\Phi$. If $|I| = k \le m$, cancelling antipodal pairs $\{j, m + j\} \subseteq I$ writes $v_I = \sum_{j=1}^m \sigma_j u_j$ for some $\sigma \in \{-1, 0, +1\}^m$ with $s := |\operatorname{supp}(\sigma)| \le k$, and $\Phi(s) \le \Phi(k)$. For $s = 0, 1$, $(1 - a^2)\|v_I\|^2 \le \Phi(s)$ holds automatically (with equality at $s = 0, 1$). Therefore, the star flow is optimal if and only if for every $\sigma \in \{-1, 0, +1\}^m$ with $s = |\operatorname{supp}(\sigma)| \in \{2, \dots, m\}$,
$$\left\| \sum_{j=1}^m \sigma_j u_j \right\|^2 \le R_s \cdot s, \qquad R_s := \frac{s^{2p - 1} - s (2m)^{2p - 2}}{1 - (2m)^{2p - 2}}. \tag{$\dagger$}$$

### 3.2 Proposition 4 (Explicit Deterministic Lower Bound $2d - 1$)
Taking $m = d - 1$ and $u_1, \dots, u_{d-1}$ to be the standard orthonormal basis of $\mathbb{R}^{d-1}$ (the cross-polytope), every $\sigma \in \{-1, 0, +1\}^{d-1}$ with $|\operatorname{supp}(\sigma)| = s$ satisfies $\left\|\sum_j \sigma_j u_j\right\|^2 = s$. Hence ($\dagger$) holds iff $R_s \ge 1$ for all $2 \le s \le d - 1$, i.e., $(s - 1)(2d - 2)^{2p - 2} \le s^{2p - 1} - 1$. Since $s \mapsto \frac{s^{2p - 1} - 1}{s - 1}$ is decreasing on $[2, \infty)$, this holds iff $(d - 2)(2d - 2)^{2p - 2} \le (d - 1)^{2p - 1} - 1$, which holds for all sufficiently large $d \ge d_1(p)$ (explicitly $d \ge 4$ for $p = 0.9$, $d \ge 6$ for $p = 0.8$, $d \ge 7$ for $p = 0.75$, $d \ge 11$ for $p = 0.7$, $d \ge 66$ for $p = 0.6$), yielding an optimal branching point of degree $2d - 1$.

### 3.3 Lemma 5 (Elementary Rademacher Concentration Inequality)
Let $u_1, \dots, u_m$ be chosen independently and uniformly from $\left\{ \pm \frac{1}{\sqrt{d - 1}} \right\}^{d - 1} \subset S^{d - 2}$. For any fixed $\sigma \in \{-1, 0, +1\}^m$ with $s = |\operatorname{supp}(\sigma)| \ge 1$, let $X = \sum_{j=1}^m \sigma_j u_j$. Then for every $R > 1$,
$$\mathbb{P}\!\left( \|X\|^2 > R \cdot s \right) \le \exp\!\left( -\frac{d - 1}{2} \left( \sqrt{R} - 1 \right)^2 \right).$$

**Proof.** Each coordinate of $\sqrt{d - 1}\, X$ is an independent copy of $Y = \sum_{j=1}^s \varepsilon_j$ where $\varepsilon_j \in \{-1, +1\}$ are i.i.d. Rademacher.

*Claim:* $\mathbb{E}[Y^{2k}] \le \frac{(2k)!}{2^k k!} s^k$ for all $s, k \ge 0$.
Proof by induction on $s$: trivial for $s = 0$; for $s \to s + 1$,
$$\mathbb{E}[(Y + \varepsilon)^{2k}] = \sum_{r=0}^k \binom{2k}{2r} \mathbb{E}[Y^{2(k-r)}] \le \sum_{r=0}^k \frac{(2k)!}{(2r)! \, 2^{k-r} (k-r)!} s^{k-r} \le \frac{(2k)!}{2^k k!} \sum_{r=0}^k \binom{k}{r} s^{k-r} = \frac{(2k)!}{2^k k!} (s + 1)^k,$$
using $(2r)! \ge 2^r r!$.

Now for any $\theta \in (0, 1)$, since $\frac{(2k)!}{4^k (k!)^2} \le \frac{1}{2}$ for all $k \ge 1$ (induction from $k=1$: $\frac{2k+1}{2k+2} < 1$),
$$\mathbb{E}\!\left[ \exp\!\left( \frac{\theta}{2 s} Y^2 \right) \right] = \sum_{k=0}^\infty \frac{\theta^k}{(2s)^k k!} \mathbb{E}[Y^{2k}] \le 1 + \frac{1}{2} \sum_{k=1}^\infty \theta^k = 1 + \frac{\theta}{2(1 - \theta)} \le \exp\!\left( \frac{\theta}{2(1 - \theta)} \right).$$
By independence of the $d - 1$ coordinates, $\mathbb{E}\!\left[\exp\!\left(\frac{(d-1)\theta}{2s} \|X\|^2\right)\right] \le \exp\!\left(\frac{(d-1)\theta}{2(1 - \theta)}\right)$. Markov's inequality at $\theta = 1 - R^{-1/2} \in (0, 1)$ gives
$$\mathbb{P}(\|X\|^2 > R s) \le \exp\!\left( -\frac{d - 1}{2}\left(\theta R - \frac{\theta}{1 - \theta}\right) \right) = \exp\!\left( -\frac{d - 1}{2} (\sqrt{R} - 1)^2 \right). \quad \square$$

### 3.4 Proof of Theorem 3 (Union Bound)
Let $\gamma_p := 1 - 2^{2p - 2} > 0$, $c_p := \left(\frac{(1 - p)\gamma_p}{16}\right)^{\frac{1}{2(1 - p)}}$, and $m := \lfloor c_p (d - 1)^{\frac{1}{2(1 - p)}} \rfloor$. Let $s_0 := \max\!\left(2, \left\lceil (4 / \gamma_p)^{\frac{1}{2p - 1}} \right\rceil\right)$. Choose $d_0(p)$ large enough that $m \ge s_0$, $(2m)^{2p - 2} \le \frac{2^{2p - 1} - 1}{2(s_0 - 1)}$, and the tail bounds below sum to $< 1$.

The number of antipodal pairs $\{\sigma, -\sigma\} \subset \{-1, 0, +1\}^m$ with $|\operatorname{supp}(\sigma)| = s$ is $N_s = 2^{s-1} \binom{m}{s} \le \frac{1}{2} \left(\frac{2 e m}{s}\right)^s$.

- **Regime 1 ($s_0 \le s \le m$):** Since $s \le m$, $R_s \ge s^{2p - 1}(1 - (s/(2m))^{2 - 2p}) \ge \gamma_p s^{2p - 1} \ge 4$. For all $R \ge 4$, $\sqrt{R} - 1 \ge \frac{1}{2}\sqrt{R}$, so $(\sqrt{R_s} - 1)^2 \ge \frac{1}{4} \gamma_p s^{2p - 1}$. Meanwhile, setting $\alpha = 2 - 2p \in (0, 1)$, the function $s \mapsto s^\alpha \ln(2em / s)$ achieves its global maximum on $(0, \infty)$ at $s = 2em e^{-1/\alpha}$ with value $\frac{1}{\alpha e}(2em)^\alpha = \frac{2^\alpha e^{\alpha - 1}}{\alpha} m^\alpha \le \frac{2}{\alpha} m^\alpha = \frac{1}{1 - p} m^{2 - 2p}$. By our choice of $m$,
  $$s \ln\!\left(\frac{2 e m}{s}\right) \le \frac{1}{1 - p} m^{2 - 2p} s^{2p - 1} \le \frac{d - 1}{16} \gamma_p s^{2p - 1}.$$
  Hence the union-bound contribution of level $s \in [s_0, m]$ is at most
  $$N_s \exp\!\left( -\frac{d - 1}{8} \gamma_p s^{2p - 1} \right) \le \exp\!\left( -\frac{d - 1}{16} \gamma_p s^{2p - 1} \right) \le \exp(-s \ln(2e)) \le (2e)^{-s}.$$
  Summing over $s \ge 2$ gives $\sum_{s = s_0}^m (2e)^{-s} < \frac{1}{4}$.

- **Regime 2 ($2 \le s < s_0$):** Since $(2m)^{2p - 2} \le \frac{2^{2p - 1} - 1}{2(s_0 - 1)}$, we have $R_s \ge 1 + \frac{1}{2}(2^{2p - 1} - 1) =: 1 + \delta_p > 1$ for every $2 \le s < s_0$. Thus $(\sqrt{R_s} - 1)^2 \ge \eta_p := (\sqrt{1 + \delta_p} - 1)^2 > 0$, so
  $$\sum_{s = 2}^{s_0 - 1} N_s \exp\!\left( -\frac{d - 1}{2} \eta_p \right) \le s_0 (2 e m)^{s_0} \exp\!\left( -\frac{d - 1}{2} \eta_p \right) < \frac{1}{4}$$
  for all sufficiently large $d \ge d_0(p)$ (as $m$ is polynomial in $d$ while $\exp(-\frac{d-1}{2}\eta_p)$ decays exponentially).

Therefore the total failure probability is strictly less than $1/2 < 1$, so there exists a choice of $u_1, \dots, u_m$ satisfying ($\dagger$) for all $\sigma$. By Theorem 1.3, the resulting star flow is optimal with branching degree $2m + 1$. $\square$

### 3.5 Proof of Theorem 5 (Uniform-in-$p$ Stretched-Exponential Lower Bound)
For $d \ge 10^4$, set $\varepsilon := 12 / \sqrt{d} \in (0, 0.12]$ and $p := 1 - \varepsilon \in [0.88, 1)$. Then $\gamma_p = 1 - 2^{-2\varepsilon} \ge \varepsilon \ln 2$ (as $1 - e^{-x} \ge x/2$ on $[0, 1]$ and $2\varepsilon \ln 2 < 0.17$), so $B := \frac{\varepsilon \gamma_p}{16}(d - 1) \ge \frac{144 \ln 2}{16} \cdot 0.9999 > 6.23$. Taking $m := \lfloor B^{\frac{1}{2\varepsilon}} \rfloor$ gives
$$m \ge \frac{1}{2} \exp\!\left( \frac{\ln 6.23}{24} \sqrt{d} \right) > \exp(0.075 \sqrt{d}).$$
Checking the three ranges of $s \in [2, m]$:
1. $2 \le s \le 8$: $(s / (2m))^{2\varepsilon} \le 4^{0.24} B^{-1} < 0.23$, so $R_s \ge 0.77 \cdot 2^{0.76} > 1.30$, giving $(\sqrt{R_s} - 1)^2 > 0.019$, whereas $\ln N_s \le 8 \ln(2em) = O(\sqrt{d}) \ll 0.009 (d - 1)$.
2. $9 \le s < s_0 := \lceil (4 / \gamma_p)^{1/(1-2\varepsilon)} \rceil$: note $s_0 \le 0.95 \sqrt{d} \ll m^{1/2}$, so $(s/(2m))^{2\varepsilon} \le m^{-\varepsilon} < 0.45$, hence $R_s \ge 0.55 \cdot 9^{0.76} > 2.9$, giving $(\sqrt{R_s} - 1)^2 > 0.49$, so $\frac{d-1}{2}(\sqrt{R_s}-1)^2 > 0.24 d$, whereas $s \ln(2em/s) \le s_0 \ln(2em) < 0.12 d$.
3. $s_0 \le s \le m$: identical to Regime 1 of Theorem 3, using $s \ln(2em/s) \le \frac{1}{\varepsilon} m^{2\varepsilon} s^{1-2\varepsilon} \le \frac{d-1}{16} \gamma_p s^{1-2\varepsilon}$.

Summing all three regimes gives failure probability $< 1$, proving $D_{\mathrm{branch}}(d, 1 - 12/\sqrt{d}) \ge 2m + 1 > \exp(0.075 \sqrt{d})$. $\square$

---

## 4. Formal Verification (Lean 4) & Reproduction

The accompanying Lean 4 proof [`GilbertSteinerDegree.lean`](./GilbertSteinerDegree.lean) machine-checks the core results against the repository's pinned **Lean 4.36.0 / Mathlib v4.36.0** environment with zero `sorry`, zero custom axioms, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `GilbertSteinerDegree.equal_mass_upper_bound` (Theorem 2)
- `GilbertSteinerDegree.arbitrary_mass_upper_bound` (Theorem 1)
- `GilbertSteinerDegree.branching_total_degree_upper_bound` (Corollary for arbitrary incoming/outgoing branching points)
- `GilbertSteinerDegree.cross_polytope_lower_bound` (Proposition 4, deterministic super-$d+1$ branching construction)
- `GilbertSteinerDegree.rademacher_lower_bound` (Theorem 3, full superlinear polynomial lower bound $\Omega_p(d^{\frac{1}{2(1-p)}})$ via finite Rademacher concentration)

Check locally:
```bash
python tools/lean_check.py --require-compile submissions/solutions/ARXM-30144/artifacts/albertojrigail-gilbert-steiner-branching-degree/GilbertSteinerDegree.lean
```

---

## 5. References

- D. Cherkashin et al., *Open problems from the Length Optimization event at MDS 2026*, [arXiv:2611.03403](https://arxiv.org/abs/2611.03403) (2026), Section 1, Question 1.2.
- D. Cherkashin, *On branching points in the Gilbert–Steiner problem*, [arXiv:2507.13532](https://arxiv.org/abs/2507.13532) (2025).
- M. G. Volz, M. Brazil, C. J. Ras, K. J. Swanepoel, D. A. Thomas, *The Gilbert arborescence problem*, Networks 61(3):238–247 (2013).
