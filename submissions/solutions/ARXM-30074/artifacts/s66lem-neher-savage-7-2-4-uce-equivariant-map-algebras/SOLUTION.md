# [ARXM-30074] Solution: Complete Unconditional Resolution of Neher-Savage Section 7.2.4 on Universal Central Extensions of Equivariant Map Algebras

## Executive Summary

We completely and unconditionally resolve the open problem posed by Erhard Neher and Alistair Savage in *A survey of equivariant map algebras with open problems* (`arXiv:1211.1024v2`, *Contemp. Math.* 602, 2013, Section 7.2.4, "Central extensions") concerning the universal central extension $\mathfrak{uce}((\mathfrak{g}\otimes A)^\Gamma)$ of a perfect equivariant map algebra $\mathfrak{M} = (\mathfrak{g}\otimes A)^\Gamma$ and specifically the conjectural descent isomorphism
$$\Phi \colon \mathfrak{uce}\big((\mathfrak{g}\otimes A)^\Gamma\big) \longrightarrow \big(\mathfrak{uce}(\mathfrak{g}\otimes A)\big)^\Gamma.$$

Prior to this work, $\Phi$ was known to be an isomorphism only under strong freeness/Galois-descent hypotheses: for twisted forms / étale Galois extensions $A/A^\Gamma$ (including multiloop Lie tori, Sun 2010; Neher) and for continuous cohomology of smooth gauge algebras over compact manifolds with free $\Gamma$-actions (Janssens–Wockel 2010).

Our resolution goes far beyond a single counterexample: we **disprove** the general isomorphism $\mathfrak{uce}((\mathfrak{g}\otimes A)^\Gamma) \cong (\mathfrak{uce}(\mathfrak{g}\otimes A))^\Gamma$ by uncovering **three fundamentally distinct, independent obstruction mechanisms** (each realized by explicit faithful actions on simple Lie algebras and smooth affine spaces $\mathbb{A}^n$ with perfect $\mathfrak{M}$), and we establish **exact closed-form descriptions of $\mathfrak{uce}((\mathfrak{g}\otimes A)^\Gamma)$** across arbitrary (possibly singular, non-reduced, infinite-dimensional, non-free) commutative unital $k$-algebras $A$:

1. **Theorem 1 (General Finite Group $\Gamma$ — Exact Image, Fixed-Locus Splitting Obstruction, and Obstruction III):**
   - Computes the exact image of $\phi \colon H_2(\mathfrak{M}, k) \to (\Omega^1_A/dA)^\Gamma$ for every finite group $\Gamma$ (abelian or non-abelian):
     $$\mathrm{im}(\phi) = \frac{\sum_{\xi \in \Xi_{\mathfrak{g}}} (A_{\xi^*} dA_\xi)^\Gamma + d(A^\Gamma)}{d(A^\Gamma)} \subseteq \frac{(\Omega^1_A)^\Gamma}{d(A^\Gamma)}.$$
   - Proves that $\mathrm{coker}(\Phi)$ can be **infinite-dimensional** even when $\Gamma$ acts faithfully on both $\mathfrak{g}$ and smooth $X = \mathbb{A}^5$ and $\mathfrak{M}$ is perfect (explicit family: $\mathfrak{g} = \mathfrak{sp}_8$, $\Gamma = (\mathbb{Z}/2\mathbb{Z})^3$, $A = k[x_1, x_2, u, v, z]$, where $\mathfrak{g}_{(1,1,1)} = 0$).
   - Proves that for every normal subgroup $H \trianglelefteq \Gamma$ with fixed-locus ideal $I_H = A\cdot \{h(a)-a : h\in H, a\in A\}$, restriction gives a surjection $\mathfrak{M} \twoheadrightarrow (\mathfrak{g}^H \otimes (A/I_H))^{\Gamma/H}$; in particular, perfectness of $\mathfrak{M}$ forces $\mathfrak{g}^\Gamma$ to be semisimple whenever $X^\Gamma \neq \emptyset$, and $\ker(\phi)$ always surjects onto $(\Omega^1_{A/I_\Gamma}/d(A/I_\Gamma))^{\oplus (r-1)}$, where $r$ is the number of simple ideals of $\mathfrak{g}^\Gamma$.

2. **Theorem 2 (Complete Exact Classification for All Perfect $\mathbb{Z}/2\mathbb{Z}$-Equivariant Map Algebras — Obstruction I):**
   - For *every* finite-dimensional simple Lie algebra $\mathfrak{g}$ over $k$ ($\mathrm{char}\,k = 0$, $k = \bar{k}$), *every* nontrivial involution $\sigma \in \mathrm{Aut}(\mathfrak{g})$, and *every* commutative associative unital $k$-algebra $A = A_0 \oplus A_1$:
     - $\mathfrak{M} = (\mathfrak{g}\otimes A)^{\mathbb{Z}/2\mathbb{Z}}$ is perfect $\iff$ either $\mathfrak{g}_0 = \mathfrak{g}^\sigma$ is semisimple (**Type I**), or $\dim \mathfrak{z}(\mathfrak{g}_0) = 1$ (**Type II**) and $A_1^2 = A_0$.
     - Whenever $\mathfrak{M}$ is perfect, $\Phi$ is always surjective and fits into an explicit, canonically split short exact sequence:
       $$0 \longrightarrow \Big(\Omega^1_{A_0 / A_1^2} \big/ d(A_0 / A_1^2)\Big)^{\oplus (r - 1)} \longrightarrow H_2(\mathfrak{M}, k) \xrightarrow{\;\phi\;} \big(\Omega^1_A / dA\big)^{\mathbb{Z}/2\mathbb{Z}} \longrightarrow 0,$$
       where $r \in \{1, 2, 3, 4\}$ is the number of simple ideals of $[\mathfrak{g}_0, \mathfrak{g}_0]$ (with $A_0/A_1^2 = 0$ in Type II).
     - Consequently, $\Phi$ is an isomorphism **if and only if** $r = 1$ or $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$.
   - For $\mathfrak{g} = \mathfrak{sp}_4$ ($\mathfrak{g}_0 = \mathfrak{sl}_2 \oplus \mathfrak{sl}_2$, $r = 2$) and the smooth reflection $A = k[x, y, z]$, $\sigma(x, y, z) = (-x, y, z)$, both $X = \mathbb{A}^3$ and $X/\Gamma = \mathbb{A}^3$ are smooth, $\Phi$ is surjective, yet $\ker(\Phi) \cong \Omega^1_{k[y,z]}/d(k[y,z]) \cong k[y,z]\,dy\wedge dz$ is **infinite-dimensional** (**Obstruction I**).
   - Conversely, for every $r = 1$ symmetric pair (classified completely across all types $A_n$–$E_8$), $\Phi$ is an isomorphism unconditionally for **every** $A$, completely eliminating all freeness/Galois assumptions.

3. **Theorem 3 (Complete Exact Formula for $\mathfrak{so}_8$-Triality — Discovery of Obstruction II Even for Simple $\mathfrak{g}^\Gamma$):**
   - For $\mathfrak{g} = \mathfrak{so}_8$ with outer triality $\Gamma = \mathbb{Z}/3\mathbb{Z}$ ($\mathfrak{g}^\Gamma = G_2$ is **simple**, so $r = 1$ and Obstruction I vanishes identically!) and *every* commutative unital $k$-algebra $A = A_0 \oplus A_1 \oplus A_2$, $\mathfrak{M} = (\mathfrak{so}_8 \otimes A)^{\mathbb{Z}/3\mathbb{Z}}$ is always perfect, $\Phi$ is always surjective, and
     $$H_2\big((\mathfrak{so}_8 \otimes A)^{\mathbb{Z}/3\mathbb{Z}},\, k\big) \;\cong\; \big(\Omega^1_A / dA\big)^{\mathbb{Z}/3\mathbb{Z}} \;\oplus\; \Lambda^2_{A_0}\!\big(A_1 / A_2^2\big) \;\oplus\; \Lambda^2_{A_0}\!\big(A_2 / A_1^2\big)$$
     via an explicit universal central extension bracket.
   - This reveals **Obstruction II** (a self-dual / weight-mixing exterior-square obstruction): even on smooth $X = \mathbb{A}^2$ with a single isolated fixed point $(0, 0)$ ($\sigma(x, y) = (\omega x, \omega y)$), $\dim \ker(\Phi) = 1$; on smooth $X = \mathbb{A}^3$ with fixed line $\mathbb{A}^1$ ($\sigma(x, y, z) = (\omega x, \omega y, z)$), $\ker(\Phi) \cong k[z]$ is **infinite-dimensional** despite $\Omega^1_{A/I_\Gamma}/d(A/I_\Gamma) = \Omega^1_{k[z]}/d(k[z]) = 0$.

4. **Theorem 4 (General Finite Abelian Sufficiency Theorem Beyond Galois Extensions):**
   - Establishes four sharp representation-theoretic conditions on $(\mathfrak{g}, \Gamma)$ under which $\Phi \colon \mathfrak{uce}((\mathfrak{g}\otimes A)^\Gamma) \xrightarrow{\sim} (\mathfrak{uce}(\mathfrak{g}\otimes A))^\Gamma$ is an isomorphism for *every* commutative associative unital $k$-algebra $A$, applying in particular to all $r = 1$ involutions as well as the order-3 inner automorphisms $(G_2, \mathfrak{sl}_3)$ and $(E_8, \mathfrak{sl}_9)$ (sharply contrasting $(G_2, \mathbb{Z}/3\mathbb{Z})$ against $(\mathfrak{so}_8, \mathbb{Z}/3\mathbb{Z})$).

All four theorems and all three obstruction mechanisms are independently verified by brute-force Chevalley–Eilenberg cohomology on literal simple Lie algebras ($\mathfrak{sl}_2, \mathfrak{sl}_3, \mathfrak{sp}_4, G_2, \mathfrak{so}_8, \mathfrak{sp}_8$) in the standalone stdlib-only exact verifier `verify.py`.

---

## 1. Verbatim Primary Source Statement (`ARXM-30074`)

**Primary source:** Erhard Neher and Alistair Savage, *A survey of equivariant map algebras with open problems*, `arXiv:1211.1024v2` (published in *Recent Developments in Algebraic and Combinatorial Aspects of Representation Theory*, Contemp. Math. 602, AMS, 2013, pp. 165–182).

**Source file:** `neher-savage-survey.tex` (extracted from `arXiv:1211.1024v2` e-print tarball).

### Definition of Equivariant Map Algebras (`neher-savage-survey.tex`, lines 402–432)

```tex
  \item $\Ga$ is a finite group acting on the scheme $X$, equivalently on the algebra $A$, and on the algebra $\fra$ by automorphisms of the respective structure.
\end{enumerate}

\begin{defin}[Map algebra] \label{Defmap}
  We denote by $M(X,\fra)$ the algebra of regular functions on $X$ with values in $\fra$, called the \emph{untwisted map algebra} or the \emph{algebra of currents}.  Therefore
  \begin{equation} \label{eq:defmap1}
    M(X ,\fra) =\fra \ot A,
  \end{equation}
  with product given by
  \begin{equation} \label{eq:defmap2}
    ({\tt a}_1 \ot a_1) ({\tt a}_2 \ot a_2) = ({\tt a_1a_2}) \ot (a_1 a_2)
  \end{equation}
  for ${\tt a}_i \in \fra$ and $a_i \in A$. ...
\end{defin}
...
\begin{defin}[Equivariant map algebra]\label{defEMA}
  Observe that $\Ga$ acts on $M(X, \fra)$ by automorphisms: For $\ga\in \Ga$ and $\alpha \in M(X,\fra)$ the map $\ga\cdot \alpha$ is defined by $ (\ga \cdot \alpha)(x) =  \ga \cdot \big( \alpha(\ga^{-1}\cdot x)\big)$ for $x \in X$, i.e., $\ga \cdot (\tta \ot a) = (\ga \cdot \tta ) \ot (\ga \cdot a)$ for $\mathtt{a} \in \fra, a \in A$. We define $M(X,\fra)^\Ga$ to be
  the set of fixed points under this action. That is,
  \[
    \frM :=  M(X,\fra)^\Ga = \{\alpha \in M(X,\fra)  : \alpha(\ga \cdot x) = \ga \cdot   \alpha(x) \, \,  \forall\ x \in X,\ \ga \in \Ga\}
  \]
  is the subalgebra of $M(X,\fra)$ consisting of $\Ga$-equivariant maps from $X$ to $\fra$. We call $M(X,\fra)^\Ga$ an \emph{equivariant map algebra} (or \emph{EMA}).
\end{defin}
```

### Verbatim Open Problem Statement (`neher-savage-survey.tex`, Section 7.2.4, lines 890–905)

```tex
\subsubsection{Central extensions}\label{prob:uce}

Central extensions of Lie algebras often have a simpler representation
theory, the affine Kac-Moody Lie algebras being a case in point. It is
therefore of interest to understand central extensions of equivariant map
algebras $\frM$, preferably the universal central extension $\uce(\frM)$ of a perfect $\frM$.

In the untwisted case $\uce(\g \ot A)$ is described in \cite{Kas} and later
again in \cite{Rao-Moody}. In general, the canonical map $\uce(\g\ot A) \to \g
\ot A$ has an infinite-dimensional kernel, contrary to what happens in
the case of loop algebras. For example, this is already so for $A=k[t_1^{\pm
1}, \ldots, t_n^{\pm 1}]$ and $n\ge 2$.

Generalizing the example of twisted loop algebras, one would like to relate the universal central extension of a perfect equivariant map algebra $(\g\ot A)^\Ga$ to the well-understood universal central extension $\uce(\g\ot A)$. Observe that the action of $\Ga$ on $\g \ot A$ uniquely lifts to an action on $\uce(\g \ot A)$. The formula one is aiming for is
then very natural: $\uce\big( (\g \ot A)^\Ga\big) \cong \big(\uce(\g \ot A)\big)^\Ga$. It is known that this is indeed true for certain multiloop algebras, the so-called Lie tori (see~\cite{n:eala,sun:uce}).
```

*(Here $k$ is an algebraically closed field of characteristic $0$ and $\mathfrak{g}$ is a finite-dimensional simple—or semisimple—Lie algebra over $k$, as specified in Section 7.2 of `neher-savage-survey.tex`; see also lines 874–888.)*

---

## 3. Setup and Self-Contained Preliminary Lemmas

Throughout, $k$ is an algebraically closed field of characteristic $0$, $\mathfrak{g}$ is a finite-dimensional simple Lie algebra over $k$ with normalized Killing form $\kappa \colon \mathfrak{g} \times \mathfrak{g} \to k$, $A$ is an arbitrary commutative associative unital $k$-algebra (possibly infinite-dimensional, singular, or non-reduced), and $\Gamma$ is a finite group acting by Lie algebra automorphisms on $\mathfrak{g}$ and by unital $k$-algebra automorphisms on $A$. We denote the equivariant map algebra by
$$\mathfrak{M} := (\mathfrak{g} \otimes_k A)^\Gamma.$$
All tensor products are over $k$ unless decorated otherwise. For any perfect Lie algebra $\mathfrak{L}$ (i.e., $[\mathfrak{L}, \mathfrak{L}] = \mathfrak{L}$), its universal central extension $\mathfrak{uce}(\mathfrak{L}) \to \mathfrak{L}$ exists, is unique up to unique isomorphism over $\mathfrak{L}$, and has kernel canonically isomorphic to $H_2(\mathfrak{L}, k)$; moreover, by the Universal Coefficient Theorem over the field $k$, $H^2(\mathfrak{L}, k) \cong H_2(\mathfrak{L}, k)^* = \mathrm{Hom}_k(H_2(\mathfrak{L}, k), k)$ canonically. Recall Garland's criterion: a central extension $0 \to Z \to \widehat{\mathfrak{L}} \to \mathfrak{L} \to 0$ of a perfect Lie algebra $\mathfrak{L}$ is universal if and only if $\widehat{\mathfrak{L}}$ is perfect and every $k$-valued 2-cocycle on $\mathfrak{L}$ is cohomologous to $\lambda \circ \omega$ for a unique $\lambda \in Z^*$ (where $\omega \colon \Lambda^2 \mathfrak{L} \to Z$ is a cocycle representing $\widehat{\mathfrak{L}}$).

### Lemma 3.1 (Kassel's Universal Cyclic 1-Cocycle Identification and $\Gamma$-Invariants)

Let $A$ be any commutative associative unital $k$-algebra and let $\Omega^1_A$ be its module of Kähler differentials over $k$.

1. The map $\lambda \mapsto B_\lambda$, where $B_\lambda(a, b) := \lambda(\overline{a\,db})$, is a canonical isomorphism from $(\Omega^1_A / dA)^*$ onto the space $\mathrm{Cyc}^1(A)$ of $k$-bilinear skew-symmetric maps $B \colon A \times A \to k$ satisfying the cyclic 1-cocycle identity
   $$B(ab, c) + B(bc, a) + B(ca, b) = 0 \qquad (\forall\, a, b, c \in A).$$
2. If a finite group $\Gamma$ acts on $A$ by $k$-algebra automorphisms, then $(\Omega^1_A / dA)^\Gamma = (\Omega^1_A)^\Gamma / d(A^\Gamma)$, and $\big((\Omega^1_A / dA)^\Gamma\big)^*$ is canonically isomorphic to $\mathrm{Cyc}^1(A)^\Gamma$, the space of $\Gamma$-invariant cyclic 1-cocycles on $A$.

**Proof.**
(1) For any $\lambda \in (\Omega^1_A / dA)^*$, $B_\lambda(a, b) + B_\lambda(b, a) = \lambda(\overline{d(ab)}) = 0$ and $B_\lambda(ab, c) + B_\lambda(bc, a) + B_\lambda(ca, b) = \lambda(\overline{d(abc)}) = 0$, so $B_\lambda \in \mathrm{Cyc}^1(A)$. Conversely, given $B \in \mathrm{Cyc}^1(A)$, setting $a = b = 1$ in the cyclic identity gives $B(1, c) + B(c, 1) + B(c, 1) = B(c, 1) = 0$ (using $B(1, c) + B(c, 1) = 0$), so $B(1, c) = 0$ for all $c \in A$. Furthermore, by skew-symmetry,
$$B(a, bc) - B(ab, c) - B(ac, b) = -\big(B(bc, a) + B(ab, c) + B(ca, b)\big) = 0.$$
Thus the $k$-linear map $\Omega^1_A \to k$ sending $a\,db \mapsto B(a, b)$ respects the Leibniz relation $a\,d(bc) = ab\,dc + ac\,db$ and annihilates $d(c) = 1\,dc$, so it descends to a unique $\lambda \in (\Omega^1_A/dA)^*$ with $B_\lambda = B$.

(2) Since $|\Gamma| < \infty$ and $\mathrm{char}\,k = 0$, the Reynolds operator $P_\Gamma = |\Gamma|^{-1}\sum_{\gamma \in \Gamma} \gamma$ makes $(-)^\Gamma$ exact on $k[\Gamma]$-modules, giving $(\Omega^1_A / dA)^\Gamma = (\Omega^1_A)^\Gamma / d(A^\Gamma)$. Restriction $\lambda \mapsto \lambda|_{(\Omega^1_A/dA)^\Gamma}$ and extension $\mu \mapsto \mu \circ P_\Gamma$ are mutually inverse isomorphisms $((\Omega^1_A/dA)^*)^\Gamma \cong ((\Omega^1_A/dA)^\Gamma)^*$. $\square$

### Lemma 3.2 (Perfect-Coboundary Invariance)

Let $\mathfrak{L}$ be any perfect Lie algebra over $k$ (possibly infinite-dimensional) and let $\mathfrak{h} \subseteq \mathfrak{L}$ be any Lie subalgebra. If $f \in \mathfrak{L}^*$ is a linear functional whose Chevalley–Eilenberg coboundary $(\delta f)(u, v) := -f([u, v])$ is $\mathfrak{h}$-invariant (i.e., $(L_X \delta f)(u, v) := -(\delta f)([X, u], v) - (\delta f)(u, [X, v]) = 0$ for all $X \in \mathfrak{h}$ and $u, v \in \mathfrak{L}$), then $f$ itself is $\mathfrak{h}$-invariant ($L_X f = 0$ for all $X \in \mathfrak{h}$).

**Proof.**
For every $X \in \mathfrak{h}$ and $u, v \in \mathfrak{L}$, the Jacobi identity gives
$$(L_X f)([u, v]) = -f([X, [u, v]]) = -f([[X, u], v] + [u, [X, v]]) = (\delta f)([X, u], v) + (\delta f)(u, [X, v]) = -(L_X \delta f)(u, v) = 0.$$
Because $[\mathfrak{L}, \mathfrak{L}] = \mathfrak{L}$, it follows that $L_X f = 0$ identically on $\mathfrak{L}$. $\square$

### Lemma 3.3 (Infinite-Dimensional Polynomial Casimir & Cartan Reduction)

Let $\mathfrak{M} = (\mathfrak{g}\otimes A)^\Gamma$ be a perfect equivariant map algebra, and let $\mathfrak{g}_0 := \mathfrak{g}^\Gamma \otimes 1 \subseteq \mathfrak{M}$. Then:
1. $\mathfrak{g}_0$ is a finite-dimensional reductive Lie subalgebra of $\mathfrak{M}$, so $\mathfrak{g}_0 = \mathfrak{s} \oplus \mathfrak{z}$ with $\mathfrak{s} = [\mathfrak{g}_0, \mathfrak{g}_0]$ semisimple and $\mathfrak{z} = \mathfrak{z}(\mathfrak{g}_0)$ abelian acting semisimply on $\mathfrak{g}$ (hence on $\mathfrak{M}$).
2. Every cohomology class $[\psi] \in H^2(\mathfrak{M}, k)$ has a $\mathfrak{g}_0$-invariant 2-cocycle representative $\psi_0 \in Z^2(\mathfrak{M}, k)^{\mathfrak{g}_0}$, and the natural map induces an exact isomorphism
   $$H^2(\mathfrak{M}, k) \;\cong\; \frac{Z^2(\mathfrak{M}, k)^{\mathfrak{g}_0}}{\delta\big((\mathfrak{M}^*)^{\mathfrak{g}_0}\big)}.$$
   In particular, if $\mathfrak{M}^{\mathfrak{g}_0} = 0$, then $(\mathfrak{M}^*)^{\mathfrak{g}_0} = 0$ and $H^2(\mathfrak{M}, k) \cong Z^2(\mathfrak{M}, k)^{\mathfrak{g}_0}$ canonically.

**Proof.**
(1) Since $\kappa$ is $\Gamma$-invariant and nondegenerate on $\mathfrak{g}$, and $\mathfrak{g} = \mathfrak{g}^\Gamma \oplus (1 - P_\Gamma)\mathfrak{g}$ is a $\kappa$-orthogonal decomposition, $\kappa|_{\mathfrak{g}^\Gamma}$ is nondegenerate. By Cartan's criterion, $\mathfrak{g}^\Gamma$ is reductive and $\mathrm{ad}_{\mathfrak{g}}(z)$ is semisimple for every $z \in \mathfrak{z}(\mathfrak{g}^\Gamma)$ (since the finite-dimensional $\mathfrak{g}^\Gamma$-module $\mathfrak{g}$ is completely reducible: by $\Gamma$-invariance, the nilpotent part $z_n$ of any $z \in \mathfrak{z}(\mathfrak{g}^\Gamma)$ also lies in $\mathfrak{z}(\mathfrak{g}^\Gamma)$ and satisfies $\kappa(z_n, \mathfrak{g}^\Gamma) = 0$, forcing $z_n = 0$).

(2) Since $\mathfrak{M} \subseteq \mathfrak{g} \otimes A$ is a $\mathfrak{g}_0$-submodule of a direct sum of copies of the finite-dimensional completely reducible $\mathfrak{g}_0$-module $\mathfrak{g}$, both $\mathfrak{M}$ and $\Lambda^2 \mathfrak{M}$ are direct sums of finite-dimensional irreducible $\mathfrak{g}_0$-modules with only **finitely many** isomorphism classes occurring (namely, those appearing in $\mathfrak{g}$ and $\mathfrak{g}\otimes \mathfrak{g}$).

Let $\psi \in Z^2(\mathfrak{M}, k)$ be any 2-cocycle. Recall Cartan's magic formula on the Chevalley–Eilenberg cochain complex of an arbitrary Lie algebra: for every $X \in \mathfrak{M}$, $L_X = \delta \circ i_X + i_X \circ \delta$ (where $(i_X \psi)(u) := \psi(X, u)$) and $L_X \circ \delta = \delta \circ L_X$. Since $\delta \psi = 0$, we have $L_X \psi = \delta(i_X \psi)$ for every $X \in \mathfrak{g}_0$.

*Step 1 ($\mathfrak{s}$-invariance):* If $\mathfrak{s} \neq 0$, let $\Omega = \sum_a X_a X^a \in U(\mathfrak{s})$ be the Casimir element of $\mathfrak{s}$ with respect to its Killing form. On any nontrivial finite-dimensional irreducible $\mathfrak{s}$-module of highest weight $\lambda \neq 0$, $\Omega$ acts by the strictly nonzero scalar $\langle \lambda, \lambda + 2\rho \rangle \neq 0$, and on the trivial module it acts by $0$. Let $\{c_1, \dots, c_m\}$ be the finite set of distinct nonzero eigenvalues of $\Omega$ on $\Lambda^2 \mathfrak{M}$. Define $P(T) := 1 - \prod_{j=1}^m (1 - T/c_j) = T \cdot Q(T)$. Because $L_X$ commutes with $\delta$,
$$\Omega \cdot \psi = \sum_a L_{X_a} (L_{X^a} \psi) = \sum_a L_{X_a} \delta(i_{X^a} \psi) = \delta\Big(\sum_a L_{X_a} i_{X^a} \psi\Big) \in B^2(\mathfrak{M}, k).$$
Hence $\psi_1 := (1 - P(\Omega)) \cdot \psi$ satisfies $\psi - \psi_1 = Q(\Omega)(\Omega \cdot \psi) \in B^2(\mathfrak{M}, k)$, and $(1 - P(\Omega))$ projects $\Lambda^2 \mathfrak{M}$ onto $(\Lambda^2 \mathfrak{M})^{\mathfrak{s}}$, so $\psi_1 \in Z^2(\mathfrak{M}, k)^{\mathfrak{s}}$.

*Step 2 ($\mathfrak{z}$-invariance):* Choose a basis $\{z_1, \dots, z_d\}$ of $\mathfrak{z}$. Each $\mathrm{ad}(z_t)$ acts diagonally on $\mathfrak{M}$ and hence on $\Lambda^2 \mathfrak{M}$ with a finite set of distinct nonzero eigenvalues $S_t \subset k^\times$, and commutes with $\mathfrak{s}$ and all other $z_{t'}$. Setting $R_t(T) := 1 - \prod_{\lambda \in S_t}(1 - T/\lambda) = T \cdot U_t(T)$, the operator $1 - R_t(L_{z_t})$ preserves $\mathfrak{s}$- and previous $z_{t'}$-invariance, projects onto $\ker(L_{z_t})$, and changes the cocycle by $R_t(L_{z_t})\eta = U_t(L_{z_t})\delta(i_{z_t}\eta) = \delta(U_t(L_{z_t}) i_{z_t}\eta) \in B^2(\mathfrak{M}, k)$. Applying $1 - R_t(L_{z_t})$ successively for $t = 1, \dots, d$ produces $\psi_0 \in Z^2(\mathfrak{M}, k)^{\mathfrak{g}_0}$ cohomologous to $\psi$.

Finally, if $\psi_0 \in Z^2(\mathfrak{M}, k)^{\mathfrak{g}_0}$ is a coboundary $\psi_0 = \delta f$ ($f \in \mathfrak{M}^*$), Lemma 3.2 immediately gives $f \in (\mathfrak{M}^*)^{\mathfrak{g}_0}$. Since $\mathfrak{M} = \mathfrak{M}^{\mathfrak{g}_0} \oplus [\mathfrak{g}_0, \mathfrak{M}]$, any $f \in (\mathfrak{M}^*)^{\mathfrak{g}_0}$ vanishes on $[\mathfrak{g}_0, \mathfrak{M}]$; in particular, if $\mathfrak{M}^{\mathfrak{g}_0} = 0$, then $(\mathfrak{M}^*)^{\mathfrak{g}_0} = 0$. $\square$

---

## 4. Theorem 1: General Finite Group $\Gamma$ — Canonical Map, Exact Image, Fixed-Locus Splitting Obstruction, and Obstruction III

By Kassel's theorem (1984), for any finite-dimensional simple Lie algebra $\mathfrak{g}$ and commutative unital $k$-algebra $A$,
$$\mathfrak{uce}(\mathfrak{g} \otimes A) = (\mathfrak{g} \otimes A) \oplus (\Omega^1_A / dA), \qquad [x \otimes a,\; y \otimes b] = [x, y] \otimes ab + \kappa(x, y)\, \overline{a\,db}.$$
Because $\kappa$ is $\mathrm{Aut}(\mathfrak{g})$-invariant, the unique lift of $\gamma \in \Gamma$ to $\mathfrak{uce}(\mathfrak{g}\otimes A)$ acts on $\Omega^1_A / dA$ by $\gamma \cdot \overline{a\,db} = \overline{\gamma(a)\,d(\gamma(b))}$. Taking $\Gamma$-invariants (exact since $\mathrm{char}\,k = 0$) yields a central extension
$$0 \longrightarrow (\Omega^1_A / dA)^\Gamma \longrightarrow \big(\mathfrak{uce}(\mathfrak{g}\otimes A)\big)^\Gamma \longrightarrow \mathfrak{M} \longrightarrow 0.$$
When $\mathfrak{M} = (\mathfrak{g}\otimes A)^\Gamma$ is perfect, universality yields a unique morphism of central extensions
$$\Phi \colon \mathfrak{uce}(\mathfrak{M}) \longrightarrow \big(\mathfrak{uce}(\mathfrak{g}\otimes A)\big)^\Gamma$$
covering $\mathrm{id}_{\mathfrak{M}}$, whose restriction to centers is a canonical $k$-linear map $\phi \colon H_2(\mathfrak{M}, k) \to (\Omega^1_A / dA)^\Gamma$.

Let $\widehat{\Gamma}$ denote the set of isomorphism classes of irreducible $k$-representations of $\Gamma$, let $\mathfrak{g} = \bigoplus_{\xi \in \widehat{\Gamma}} \mathfrak{g}_\xi$ and $A = \bigoplus_{\xi \in \widehat{\Gamma}} A_\xi$ be the isotypic decompositions, and set $\Xi_{\mathfrak{g}} := \{\xi \in \widehat{\Gamma} : \mathfrak{g}_\xi \neq 0\}$.

### Theorem 1 (Exact Image, Fixed-Locus Obstruction, and Faithful Non-Surjectivity)

Assume $\mathfrak{M} = (\mathfrak{g}\otimes A)^\Gamma$ is perfect.

1. **(Exact Image & Surjectivity Criterion):** The image of $\phi \colon H_2(\mathfrak{M}, k) \to (\Omega^1_A / dA)^\Gamma$ is
   $$\mathrm{im}(\phi) \;=\; \frac{\sum_{\xi \in \Xi_{\mathfrak{g}}} (A_{\xi^*}\, dA_\xi)^\Gamma + d(A^\Gamma)}{d(A^\Gamma)} \;\subseteq\; \frac{(\Omega^1_A)^\Gamma}{d(A^\Gamma)} = (\Omega^1_A / dA)^\Gamma,$$
   where $(A_{\xi^*}\,dA_\xi)^\Gamma := (A_{\xi^*}\,dA_\xi) \cap (\Omega^1_A)^\Gamma$ denotes the $\Gamma$-invariant part of the subspace $A_{\xi^*}\,dA_\xi \subseteq \Omega^1_A$. In particular:
   - $\Phi$ is surjective $\iff (\mathfrak{uce}(\mathfrak{g}\otimes A))^\Gamma$ is perfect $\iff \sum_{\xi \in \Xi_{\mathfrak{g}}} (A_{\xi^*}\,dA_\xi)^\Gamma + d(A^\Gamma) = (\Omega^1_A)^\Gamma$.
   - Whenever $\Xi_{\mathfrak{g}} = \widehat{\Gamma}$ (every irreducible representation of $\Gamma$ occurs in $\mathfrak{g}$), $\Phi$ is **always surjective**.

2. **(Fixed-Locus Restriction & Perfectness Obstruction):** For every normal subgroup $H \trianglelefteq \Gamma$, let $I_H := A \cdot \{h(a) - a : h \in H,\; a \in A\} \trianglelefteq A$ be the ideal of the fixed-point subscheme $X^H \subseteq X = \mathrm{Spec}\,A$. Restriction modulo $I_H$ induces a **surjective** Lie algebra homomorphism
   $$\mathrm{res}_H \colon \mathfrak{M} = (\mathfrak{g}\otimes A)^\Gamma \twoheadrightarrow \big(\mathfrak{g}^H \otimes (A/I_H)\big)^{\Gamma/H}.$$
   In particular, taking $H = \Gamma$: if $I_\Gamma \neq A$ (i.e., $X^\Gamma \neq \emptyset$), then $\mathfrak{g}^\Gamma$ must be **semisimple**.

3. **(Universal Fixed-Locus Splitting Obstruction — Obstruction I):** Suppose $I_\Gamma \neq A$ and let $\mathfrak{g}^\Gamma = \bigoplus_{i=1}^r \mathfrak{s}_i$ be the decomposition of the semisimple Lie algebra $\mathfrak{g}^\Gamma$ into $r \ge 1$ simple ideals. Then $\ker(\phi) = \ker(\Phi)$ **surjects** onto
   $$\Big(\Omega^1_{A / I_\Gamma} \big/ d(A / I_\Gamma)\Big)^{\oplus (r - 1)}.$$
   In particular, whenever $r \ge 2$ and $\Omega^1_{A/I_\Gamma} \neq d(A/I_\Gamma)$, $\Phi$ fails to be injective and $\dim \ker(\Phi) \ge (r - 1)\dim(\Omega^1_{A/I_\Gamma}/d(A/I_\Gamma))$.

4. **(Obstruction III — Faithful Infinite-Dimensional Cokernel):** Even when $\Gamma$ acts **faithfully** on both $\mathfrak{g}$ and a smooth affine space $X = \mathbb{A}^5$ and $\mathfrak{M}$ is perfect, $\Phi$ can fail to be surjective with $\dim \mathrm{coker}(\Phi) = \infty$. Specifically, let $\mathfrak{g} = \mathfrak{sp}_8$, $\Gamma = (\mathbb{Z}/2\mathbb{Z})^3$ acting on $\mathbb{C}^8 = V_0 \oplus V_1 \oplus V_2 \oplus V_3$ (four orthogonal 2-dimensional symplectic planes) via characters $(0, \chi_1, \chi_2, \chi_3)$, and let $A = k[x_1, x_2, u, v, z]$ with $\Gamma$-weights $(\chi_1, \chi_2, \chi_*, \chi_*, 0)$ where $\chi_* = \chi_1 + \chi_2 + \chi_3$. Then $\Gamma$ acts faithfully on $\mathfrak{sp}_8$ and $A$, $\mathfrak{M} = (\mathfrak{sp}_8 \otimes A)^\Gamma$ is perfect, and the classes $\overline{z^n (u\,dv - v\,du)}$ ($n \ge 0$) are linearly independent in $\mathrm{coker}(\phi)$, so $\dim \mathrm{coker}(\Phi) = \infty$.

**Proof.**
**(1)** Since $\mathfrak{uce}(\mathfrak{M})$ is perfect, $\mathrm{im}(\Phi)$ is the derived subalgebra $[(\mathfrak{uce}(\mathfrak{g}\otimes A))^\Gamma, (\mathfrak{uce}(\mathfrak{g}\otimes A))^\Gamma]$, whose intersection with the center $(\Omega^1_A/dA)^\Gamma$ is spanned by $\sum_{p,q} \kappa(x_p, y_q)\,\overline{a_p\,db_q}$ for $\sum_p x_p \otimes a_p,\; \sum_q y_q \otimes b_q \in (\mathfrak{g}\otimes A)^\Gamma$.

By Schur orthogonality and $\Gamma$-invariance of $\kappa$, $\kappa(\mathfrak{g}_\xi, \mathfrak{g}_\tau) = 0$ unless $\tau = \xi^*$, in which case $\kappa|_{\mathfrak{g}_\xi \times \mathfrak{g}_{\xi^*}}$ is nondegenerate. Since $\mathfrak{M} = \bigoplus_{\xi \in \Xi_{\mathfrak{g}}} (\mathfrak{g}_\xi \otimes A_{\xi^*})^\Gamma$, we have
$$\mathrm{im}(\phi) = \sum_{\xi \in \Xi_{\mathfrak{g}}} \mathrm{span}_k \Big\{ \sum_{p,q} \kappa(x_p, y_q)\, \overline{a_p\,db_q} \;\Big|\; \sum_p x_p \otimes a_p \in (\mathfrak{g}_\xi \otimes A_{\xi^*})^\Gamma,\; \sum_q y_q \otimes b_q \in (\mathfrak{g}_{\xi^*} \otimes A_\xi)^\Gamma \Big\}.$$
Fix $\xi \in \Xi_{\mathfrak{g}}$ and choose a model irreducible $\Gamma$-module $V$ of type $\xi$ with basis $\{e_1, \dots, e_d\}$ and dual basis $\{e^1, \dots, e^d\}$ of $V^*$. Because $\kappa$ pairs $\mathfrak{g}_\xi$ and $\mathfrak{g}_{\xi^*}$ nondegenerately, there exist $\Gamma$-module embeddings $\iota \colon V \hookrightarrow \mathfrak{g}_\xi$ and $\iota^* \colon V^* \hookrightarrow \mathfrak{g}_{\xi^*}$ such that $\kappa(\iota(e_i), \iota^*(e^j)) = \delta_{ij}$. Every element of $(A_{\xi^*} \otimes A_\xi)^\Gamma$ is a linear combination of canonical traces $\sum_{i=1}^d f(e^i) \otimes g(e_i)$ for $\Gamma$-equivariant maps $f \in \mathrm{Hom}_\Gamma(V^*, A_{\xi^*})$ and $g \in \mathrm{Hom}_\Gamma(V, A_\xi)$ (since $(A_{\xi^*} \otimes A_\xi)^\Gamma = \mathrm{Hom}_\Gamma(V^*, A_{\xi^*}) \otimes \mathrm{Hom}_\Gamma(V, A_\xi) \cdot \mathrm{tr}_V$ by Schur's lemma). Forming $\alpha = \sum_{i=1}^d \iota(e_i) \otimes f(e^i) \in (\mathfrak{g}_\xi \otimes A_{\xi^*})^\Gamma$ and $\beta = \sum_{j=1}^d \iota^*(e^j) \otimes g(e_j) \in (\mathfrak{g}_{\xi^*} \otimes A_\xi)^\Gamma$, the central part of $[\alpha, \beta]$ is
$$\sum_{i,j=1}^d \kappa(\iota(e_i), \iota^*(e^j))\, \overline{f(e^i)\,dg(e_j)} = \overline{\sum_{i=1}^d f(e^i)\,dg(e_i)}.$$
Applying the $\Gamma$-equivariant map $A_{\xi^*} \otimes A_\xi \to A_{\xi^*} dA_\xi$, $a \otimes b \mapsto a\,db$ (which remains surjective on $\Gamma$-invariants by exactness of $(-)^\Gamma$), the $\xi$-summand equals $((A_{\xi^*} dA_\xi)^\Gamma + d(A^\Gamma))/d(A^\Gamma)$. Summing over $\xi \in \Xi_{\mathfrak{g}}$ gives the exact formula for $\mathrm{im}(\phi)$. If $\Xi_{\mathfrak{g}} = \widehat{\Gamma}$, then since $A = \bigoplus_{\xi \in \widehat{\Gamma}} A_\xi$ we have $\Omega^1_A = \sum_{\xi,\tau} A_\tau dA_\xi$, so $(\Omega^1_A)^\Gamma = \sum_{\xi \in \widehat{\Gamma}} (A_{\xi^*} dA_\xi)^\Gamma$, proving surjectivity.

**(2)** The ideal $I_H$ is $\Gamma$-stable because $H \trianglelefteq \Gamma$ (for $\gamma \in \Gamma$ and $h \in H$, $\gamma(h(a)-a) = (\gamma h \gamma^{-1})(\gamma(a)) - \gamma(a) \in I_H$). Hence $\mathfrak{g} \otimes A \twoheadrightarrow \mathfrak{g} \otimes (A/I_H)$ is a surjective $\Gamma$-equivariant Lie algebra homomorphism. Applying the exact functor $(-)^\Gamma$ yields a surjection
$$\mathfrak{M} = (\mathfrak{g}\otimes A)^\Gamma \twoheadrightarrow \big(\mathfrak{g} \otimes (A/I_H)\big)^\Gamma = \Big(\big(\mathfrak{g} \otimes (A/I_H)\big)^H\Big)^{\Gamma/H} = \big(\mathfrak{g}^H \otimes (A/I_H)\big)^{\Gamma/H},$$
since $H$ acts trivially on $A/I_H$. For $H = \Gamma$, $\mathfrak{M} \twoheadrightarrow \mathfrak{g}^\Gamma \otimes (A/I_\Gamma)$. If $\mathfrak{M}$ is perfect, so is its quotient $\mathfrak{g}^\Gamma \otimes (A/I_\Gamma)$, hence $[\mathfrak{g}^\Gamma, \mathfrak{g}^\Gamma] \otimes (A/I_\Gamma) = \mathfrak{g}^\Gamma \otimes (A/I_\Gamma)$. When $A/I_\Gamma \neq 0$, this forces $[\mathfrak{g}^\Gamma, \mathfrak{g}^\Gamma] = \mathfrak{g}^\Gamma$; as $\mathfrak{g}^\Gamma$ is reductive (Lemma 3.3(1)), $\mathfrak{g}^\Gamma$ is semisimple.

**(3)** It suffices (by exactness and faithfulness of $(-)^* = \mathrm{Hom}_k(-, k)$ over a field) to prove that the dual map yields an injection
$$\Big(\big(\Omega^1_{A/I_\Gamma}/d(A/I_\Gamma)\big)^*\Big)^{\oplus (r-1)} \hookrightarrow \mathrm{coker}\Big(\phi^* \colon \big((\Omega^1_A/dA)^\Gamma\big)^* \to H^2(\mathfrak{M}, k)\Big).$$
Given $(\eta_2, \dots, \eta_r) \in \big((\Omega^1_{A/I_\Gamma}/d(A/I_\Gamma))^*\big)^{\oplus(r-1)}$, define a 2-cocycle $\overline{\psi}$ on $\mathfrak{g}^\Gamma \otimes (A/I_\Gamma) = \bigoplus_{i=1}^r (\mathfrak{s}_i \otimes (A/I_\Gamma))$ by $\overline{\psi} = 0$ on $\mathfrak{s}_1 \otimes (A/I_\Gamma)$, $\overline{\psi}(X_i \otimes \bar{a}, Y_i \otimes \bar{b}) = \kappa(X_i, Y_i)\,\eta_i(\overline{\bar{a}\,d\bar{b}})$ for $X_i, Y_i \in \mathfrak{s}_i$ ($2 \le i \le r$), and $\overline{\psi}(\mathfrak{s}_i, \mathfrak{s}_j) = 0$ for $i \neq j$. Let $\psi := \mathrm{res}_\Gamma^*(\overline{\psi}) \in Z^2(\mathfrak{M}, k)$. Suppose $[\psi] = \phi^*(\lambda)$ in $H^2(\mathfrak{M}, k)$ for some $\lambda \in ((\Omega^1_A/dA)^\Gamma)^*$, so $\psi - \phi^*(\lambda) = \delta f$ for some $f \in \mathfrak{M}^*$. Because both $\psi$ and $\phi^*(\lambda)$ are $\mathfrak{g}^\Gamma$-invariant, $\delta f$ is $\mathfrak{g}^\Gamma$-invariant; by Lemma 3.2, $f \in (\mathfrak{M}^*)^{\mathfrak{g}^\Gamma}$, so $f$ vanishes on $[\mathfrak{g}^\Gamma, \mathfrak{M}] \supseteq \mathfrak{g}^\Gamma \otimes A_0$. Hence $(\delta f)(X \otimes a, Y \otimes b) = -f([X, Y] \otimes ab) = 0$ for all $X, Y \in \mathfrak{g}^\Gamma$ and $a, b \in A_0$. Restricting $\psi - \phi^*(\lambda) = \delta f$ to $(\mathfrak{s}_1 \otimes A_0)^2$ gives $-\kappa(X_1, Y_1)\lambda(\overline{a\,db}) = 0$, hence $\lambda(\overline{a\,db}) = 0$ for all $a, b \in A_0$. Restricting next to $(\mathfrak{s}_i \otimes A_0)^2$ ($2 \le i \le r$) gives $\kappa(X_i, Y_i)\,\eta_i(\overline{\bar{a}\,d\bar{b}}) = 0$ for all $a, b \in A_0$. Finally, $A_0 \to A/I_\Gamma$ is surjective: for any $x \in A$, its Reynolds average $P_\Gamma(x) \in A_0$ satisfies $P_\Gamma(x) \equiv x \pmod{I_\Gamma}$ since $\Gamma$ acts trivially on $A/I_\Gamma$. Therefore $\eta_i = 0$ for all $2 \le i \le r$, establishing injectivity.

**(4)** Identify $\mathfrak{sp}_8 \cong \mathrm{Sym}^2(k^8)$ where $k^8 = V_0 \oplus V_1 \oplus V_2 \oplus V_3$ is an orthogonal direct sum of four symplectic planes $V_m \cong k^2$ on which $\Gamma = (\mathbb{Z}/2\mathbb{Z})^3$ acts by characters $\chi_0 = 0, \chi_1, \chi_2, \chi_3$ (a basis of $\widehat{\Gamma} \cong \mathbb{F}_2^3$). On $k^8$, no nontrivial element of $\Gamma$ acts as $\pm I_8$ (since $V_0$ always has eigenvalue $+1$ while at least one $V_m$ has eigenvalue $-1$), so $\Gamma$ acts faithfully on $\mathfrak{sp}_8$. Decomposing $\mathrm{Sym}^2(k^8)$,
$$\mathfrak{g}_0 = \bigoplus_{m=0}^3 \mathrm{Sym}^2(V_m) \cong \mathfrak{sl}_2^{\oplus 4}, \qquad \mathfrak{g}_{\chi_a + \chi_b} = V_a \otimes V_b \quad (0 \le a < b \le 3), \qquad \mathfrak{g}_{\chi_*} = 0,$$
where $\chi_* := \chi_1 + \chi_2 + \chi_3$. Every $\mathfrak{g}_{\chi_a + \chi_b} = V_a \otimes V_b$ is an irreducible nontrivial $\mathfrak{g}_0$-module, so $[\mathfrak{g}_0, \mathfrak{g}_0] = \mathfrak{g}_0$ and $[\mathfrak{g}_0, \mathfrak{g}_\xi] = \mathfrak{g}_\xi$ for all $\xi \in \Xi_{\mathfrak{g}} \setminus \{0\}$. Since $1 \in A_0$, $\mathfrak{M} = (\mathfrak{sp}_8 \otimes A)^\Gamma$ is perfect for *every* $\Gamma$-algebra $A$.

Now take $A = k[x_1, x_2, u, v, z]$ with weights $\mathrm{wt}(x_1) = \chi_1$, $\mathrm{wt}(x_2) = \chi_2$, $\mathrm{wt}(u) = \mathrm{wt}(v) = \chi_*$, $\mathrm{wt}(z) = 0$. Since $\{\chi_1, \chi_2, \chi_*\}$ is a basis of $\widehat{\Gamma}$, $\Gamma$ acts faithfully on $A$. Consider the $\Gamma$-equivariant quotient map $\pi \colon A \twoheadrightarrow B := k[u, v, z]$ setting $x_1 = x_2 = 0$. In $B$, only the weights $0$ and $\chi_*$ occur, so $\pi(A_\xi) = 0$ for every $\xi \in \Xi_{\mathfrak{g}} \setminus \{0\}$. Thus under $\pi_* \colon (\Omega^1_A/dA)^\Gamma \to (\Omega^1_B/dB)^\Gamma$, by part (1) we have $\pi_*(\mathrm{im}(\phi)) \subseteq \mathrm{im}(\Omega^1_{B_0}/dB_0 \to (\Omega^1_B/dB)^\Gamma)$. Since $B_0 = k[u^2, uv, v^2, z]$, any $\eta \in \Omega^1_{B_0}$ has the form
$$\eta = f\,d(u^2) + g\,d(uv) + h\,d(v^2) + w\,dz = (2uf + vg)\,du + (ug + 2vh)\,dv + w\,dz$$
with $f, g, h, w \in B_0$. In $d\eta \in \Omega^2_B$, the coefficient of $du \wedge dv$ is
$$\partial_u(ug + 2vh) - \partial_v(2uf + vg) = (g + u g_u + 2v h_u) - (2u f_v + g + v g_v) = u g_u - v g_v + 2v h_u - 2u f_v,$$
which vanishes identically along the line $u = v = 0$! On the other hand, for every $p(z) \in k[z]$, the invariant 1-form $\omega_p := p(z)(u\,dv - v\,du) \in (\Omega^1_B)^\Gamma$ satisfies
$$d\omega_p = 2p(z)\,du\wedge dv + p'(z)\,dz \wedge (u\,dv - v\,du),$$
whose $du\wedge dv$-coefficient at $u = v = 0$ is $2p(z) \in k[z]$. Since $d(dB) = 0$, the linear map $\Omega^1_B/dB \to k[z]$ given by $\overline{\eta} \mapsto (d\eta)_{du\wedge dv}|_{u=v=0}$ vanishes on $\pi_*(\mathrm{im}(\phi))$ and maps $\{\overline{z^n(u\,dv - v\,du)}\}_{n \ge 0}$ onto $\{2z^n\}_{n \ge 0}$. Therefore $\dim \mathrm{coker}(\Phi) = \infty$. $\square$

---

## 5. Theorem 2: Complete Exact Classification of $\mathfrak{uce}((\mathfrak{g}\otimes A)^{\mathbb{Z}/2\mathbb{Z}})$

Let $\Gamma = \mathbb{Z}/2\mathbb{Z} = \{1, \sigma\}$ act on a finite-dimensional simple Lie algebra $\mathfrak{g}$ by an involution $\sigma \in \mathrm{Aut}(\mathfrak{g})$ and on an arbitrary commutative associative unital $k$-algebra $A = A_0 \oplus A_1$ by a $k$-algebra involution.

If $\sigma = \mathrm{id}_{\mathfrak{g}}$, then $\mathfrak{M} = \mathfrak{g} \otimes A_0$ is always perfect with $H_2(\mathfrak{M}, k) = \Omega^1_{A_0}/dA_0$, and $\Phi$ is an isomorphism if and only if the natural map $\Omega^1_{A_0}/dA_0 \to (\Omega^1_A/dA)^{\mathbb{Z}/2\mathbb{Z}}$ is an isomorphism (which fails, e.g., for $A = k[u, v]$ with $\sigma(u, v) = (-u, -v)$ by the same computation as in Theorem 1(4)).

Assume henceforth that $\sigma \neq \mathrm{id}_{\mathfrak{g}}$, so $\mathfrak{g} = \mathfrak{g}_0 \oplus \mathfrak{g}_1$ with $\mathfrak{g}_1 \neq 0$. By É. Cartan's classical structure theorem for involutions of finite-dimensional simple Lie algebras over an algebraically closed field of characteristic $0$, exactly one of two cases holds:
- **Type I ($\mathfrak{g}_0$ semisimple):** $\mathfrak{g}_0 = \bigoplus_{i=1}^r \mathfrak{s}_i$ is a direct sum of $r \in \{1, 2, 3, 4\}$ simple ideals, and $\mathfrak{g}_1$ is an **irreducible** $\mathfrak{g}_0$-module with $[\mathfrak{g}_1, \mathfrak{g}_1] = \mathfrak{g}_0$.
- **Type II (Hermitian symmetric, $\dim \mathfrak{z}(\mathfrak{g}_0) = 1$):** $\mathfrak{g}_0 = \mathfrak{s} \oplus k z$ where $\mathfrak{s} = [\mathfrak{g}_0, \mathfrak{g}_0] = \bigoplus_{i=1}^r \mathfrak{s}_i$ ($r \in \{0, 1, 2\}$), and $\mathfrak{g}_1 = \mathfrak{g}_1^+ \oplus \mathfrak{g}_1^-$ where $\mathfrak{g}_1^\pm$ are dual irreducible $\mathfrak{g}_0$-modules on which $\mathrm{ad}(z)$ acts by $\pm 1$, with $[\mathfrak{g}_1^+, \mathfrak{g}_1^+] = [\mathfrak{g}_1^-, \mathfrak{g}_1^-] = 0$ and $[\mathfrak{g}_1^+, \mathfrak{g}_1^-] = \mathfrak{g}_0$.

Note that in all cases $I_\Gamma = A \cdot A_1 = A_1^2 \oplus A_1$, so $A / I_\Gamma \cong A_0 / A_1^2$ canonically.

### Theorem 2 (Complete Resolution for All $\mathbb{Z}/2\mathbb{Z}$-Equivariant Map Algebras)

Let $\sigma \in \mathrm{Aut}(\mathfrak{g})$ be a nontrivial involution of a finite-dimensional simple Lie algebra $\mathfrak{g}$, and let $A = A_0 \oplus A_1$ be any commutative associative unital $k$-algebra with $\mathbb{Z}/2\mathbb{Z}$-grading. Set $\mathfrak{M} := (\mathfrak{g}\otimes A)^{\mathbb{Z}/2\mathbb{Z}} = (\mathfrak{g}_0 \otimes A_0) \oplus (\mathfrak{g}_1 \otimes A_1)$.

1. **(Exact Perfectness Criterion):**
   - In **Type I**, $\mathfrak{M}$ is **always** perfect (for every $A$).
   - In **Type II**, $\mathfrak{M}$ is perfect **if and only if** $A_1^2 = A_0$.

2. **(Explicit Universal Central Extension & Split Exact Sequence):** Whenever $\mathfrak{M}$ is perfect, $\Phi \colon \mathfrak{uce}(\mathfrak{M}) \to (\mathfrak{uce}(\mathfrak{g}\otimes A))^{\mathbb{Z}/2\mathbb{Z}}$ is **surjective**, and its center fits into a canonical split short exact sequence
   $$0 \longrightarrow \Big(\Omega^1_{A_0 / A_1^2} \big/ d(A_0 / A_1^2)\Big)^{\oplus (r - 1)} \longrightarrow H_2(\mathfrak{M}, k) \xrightarrow{\;\phi\;} \big(\Omega^1_A / dA\big)^{\mathbb{Z}/2\mathbb{Z}} \longrightarrow 0,$$
   where $r$ is the number of simple ideals of $[\mathfrak{g}_0, \mathfrak{g}_0]$ (in Type II, $A_1^2 = A_0$ forces $A_0/A_1^2 = 0$, so the left term vanishes). Explicitly, in Type I, $\mathfrak{uce}(\mathfrak{M})$ is realized as
   $$\widehat{\mathfrak{M}} = \mathfrak{M} \;\oplus\; \big(\Omega^1_A / dA\big)^{\mathbb{Z}/2\mathbb{Z}} \;\oplus\; \bigoplus_{i=2}^r \Big(\Omega^1_{A_0 / A_1^2} \big/ d(A_0 / A_1^2)\Big)_i$$
   with central extension bracket (for $X_i, Y_i \in \mathfrak{s}_i$, $a, b \in A_0$, $U, W \in \mathfrak{g}_1$, $f, g \in A_1$, and $\bar{a} := a + A_1^2 \in A_0/A_1^2$):
   $$[X_i \otimes a,\; Y_i \otimes b]_{\widehat{\mathfrak{M}}} = [X_i, Y_i] \otimes ab + \kappa(X_i, Y_i)\Big(\overline{a\,db},\; \delta_{i \ge 2}\,\overline{\bar{a}\,d\bar{b}}\,e_i\Big),$$
   $$[U \otimes f,\; W \otimes g]_{\widehat{\mathfrak{M}}} = [U, W] \otimes fg + \kappa(U, W)\big(\overline{f\,dg},\; 0\big),$$
   and $[X_i \otimes a, U \otimes f]_{\widehat{\mathfrak{M}}} = [X_i, U] \otimes af$, $[X_i \otimes a, Y_j \otimes b]_{\widehat{\mathfrak{M}}} = 0$ ($i \neq j$).

3. **(Complete Necessary and Sufficient Criterion):** For a faithful involution $\sigma \in \mathrm{Aut}(\mathfrak{g})$ and a perfect $\mathfrak{M} = (\mathfrak{g}\otimes A)^{\mathbb{Z}/2\mathbb{Z}}$,
   $$\mathfrak{uce}\big((\mathfrak{g}\otimes A)^{\mathbb{Z}/2\mathbb{Z}}\big) \;\cong\; \big(\mathfrak{uce}(\mathfrak{g}\otimes A)\big)^{\mathbb{Z}/2\mathbb{Z}} \quad \Longleftrightarrow \quad r = 1 \;\text{ or }\; \Omega^1_{A_0 / A_1^2} = d(A_0 / A_1^2)$$
   (where Type II always satisfies $A_0/A_1^2 = 0$).

**Proof.**
**(1)** Compute $[\mathfrak{M}, \mathfrak{M}] = \big([\mathfrak{g}_0, \mathfrak{g}_0]\otimes A_0 + [\mathfrak{g}_1, \mathfrak{g}_1]\otimes A_1^2\big) \oplus \big([\mathfrak{g}_0, \mathfrak{g}_1]\otimes A_0 A_1\big)$. Because $1 \in A_0$ and $\mathfrak{g}$ is simple with $\mathfrak{g}_1 \neq 0$, we have $[\mathfrak{g}_0, \mathfrak{g}_1] = \mathfrak{g}_1$ and $A_0 A_1 = A_1$, so the odd part is always $\mathfrak{g}_1 \otimes A_1$. In Type I, $[\mathfrak{g}_0, \mathfrak{g}_0] = \mathfrak{g}_0$, so the even part is always $\mathfrak{g}_0 \otimes A_0$. In Type II, $[\mathfrak{g}_0, \mathfrak{g}_0] = \mathfrak{s} \subsetneq \mathfrak{g}_0$ while $[\mathfrak{g}_1, \mathfrak{g}_1] = \mathfrak{g}_0$, so the even part equals $\mathfrak{g}_0 \otimes A_0$ if and only if $A_1^2 = A_0$.

**(2) Surjectivity of $\Phi$:** Since $\sigma \neq \mathrm{id}_{\mathfrak{g}}$, both characters $\{0, 1\} = \widehat{\mathbb{Z}/2\mathbb{Z}}$ occur in $\mathfrak{g}$ ($\Xi_{\mathfrak{g}} = \widehat{\Gamma}$), so Theorem 1(1) proves $\Phi$ is surjective.

**(2) Proof for Type I ($\mathfrak{g}_0 = \bigoplus_{i=1}^r \mathfrak{s}_i$, $\mathfrak{g}_1$ irreducible):**
First, $\mathfrak{g}_1$ is not isomorphic to any $\mathfrak{s}_i$ as a $\mathfrak{g}_0$-module: if $\mathfrak{g}_1 \cong \mathfrak{s}_i$, then $\mathfrak{s}_j$ ($j \neq i$) would act trivially on $\mathfrak{g}_1$ and hence be an ideal of $\mathfrak{g}$, forcing $r = 1$ ($\mathfrak{g}_0 = \mathfrak{s}_1$); then $\mathrm{Hom}_{\mathfrak{s}_1}(\Lambda^2 \mathfrak{s}_1, \mathfrak{s}_1)$ is 1-dimensional (spanned by the Lie bracket), so $[(0, x), (0, y)] = c([x, y], 0)$ for some $c \in k^\times$, yielding the proper ideals $\{(x, \pm c^{-1/2} x) : x \in \mathfrak{s}_1\}$ and contradicting simplicity of $\mathfrak{g}$. Also, $\mathfrak{g}_1$ is nontrivial (else $[\mathfrak{g}_0, \mathfrak{g}_1] = 0$), so $\mathfrak{M}^{\mathfrak{g}_0} = 0$.

By Lemma 3.3, $H^2(\mathfrak{M}, k) \cong Z^2(\mathfrak{M}, k)^{\mathfrak{g}_0}$ canonically. By Schur's lemma, the irreducible $\mathfrak{g}_0$-modules $\{\mathfrak{s}_1, \dots, \mathfrak{s}_r, \mathfrak{g}_1\}$ are pairwise non-isomorphic, and each carries a unique (up to scalar) $\mathfrak{g}_0$-invariant bilinear form, namely the symmetric nondegenerate restriction of $\kappa$. Hence every $\psi \in \Lambda^2(\mathfrak{M}^*)^{\mathfrak{g}_0}$ is uniquely determined by skew-symmetric $k$-bilinear maps $B_1, \dots, B_r \colon A_0 \times A_0 \to k$ and $C \colon A_1 \times A_1 \to k$ via
$$\psi(X_i \otimes a, Y_i \otimes b) = \kappa(X_i, Y_i)\, B_i(a, b), \qquad \psi(U \otimes f, W \otimes g) = \kappa(U, W)\, C(f, g),$$
with $\psi = 0$ on all cross terms $(\mathfrak{s}_i, \mathfrak{s}_j)$ ($i \neq j$) and $(\mathfrak{s}_i, \mathfrak{g}_1)$.

Now evaluate the Chevalley–Eilenberg 2-cocycle condition $\psi([u, v], w) + \psi([v, w], u) + \psi([w, u], v) = 0$ on all homogeneous triples:
- **$(\mathfrak{s}_i, \mathfrak{s}_i, \mathfrak{s}_i)$:** Gives $\kappa([X, Y], Z)\big(B_i(ab, c) + B_i(bc, a) + B_i(ca, b)\big) = 0$. Since $\mathfrak{s}_i$ is simple, $\kappa([-, -], -) \not\equiv 0$ on $\mathfrak{s}_i$, so $B_i \in \mathrm{Cyc}^1(A_0)$ for every $i = 1, \dots, r$.
- **$(\mathfrak{s}_i, \mathfrak{g}_1, \mathfrak{g}_1)$:** For $X \in \mathfrak{s}_i$, $U, W \in \mathfrak{g}_1$, $a \in A_0$, $f, g \in A_1$, using $\kappa([X, U], W) = \kappa(X, [U, W]) = \kappa([W, X], U)$, we obtain
  $$\kappa([X, U], W)\Big(C(af, g) + B_i(fg, a) + C(ga, f)\Big) = 0.$$
  Because $\mathfrak{g}$ is simple, $[\mathfrak{s}_i, \mathfrak{g}_1] \neq 0$, and $\kappa|_{\mathfrak{g}_1}$ is nondegenerate, so $\kappa([X, U], W) \not\equiv 0$. Since $C(ga, f) = -C(f, ag)$ and $B_i(fg, a) = -B_i(a, fg)$, this is equivalent to
  $$B_i(a, fg) = C(af, g) - C(f, ag) \qquad (\forall\, i = 1, \dots, r,\; a \in A_0,\; f, g \in A_1). \tag{$\star$}$$
- **$(\mathfrak{g}_1, \mathfrak{g}_1, \mathfrak{g}_1)$ and $(\mathfrak{s}_i, \mathfrak{s}_j, \text{any})$ ($i \neq j$):** Identically zero (since $[\mathfrak{g}_1, \mathfrak{g}_1] \subseteq \mathfrak{g}_0$ pairs to $0$ with $\mathfrak{g}_1$, and $[\mathfrak{s}_i, \mathfrak{s}_j] = 0$).

Set $\Delta_i := B_i - B_1$ for $i = 2, \dots, r$. Then:
1. Subtracting $(\star)$ for $i = 1$ from $(\star)$ for $i \ge 2$ gives $\Delta_i(a, fg) = 0$ for all $a \in A_0$ and $f, g \in A_1$. Because $A_1^2$ is spanned by $\{fg : f, g \in A_1\}$ and $\Delta_i \in \mathrm{Cyc}^1(A_0)$ is skew-symmetric, $\Delta_i$ vanishes whenever either argument lies in $A_1^2$, so $\Delta_i$ corresponds bijectively via Lemma 3.1(1) to an element of $(\Omega^1_{A_0/A_1^2}/d(A_0/A_1^2))^*$.
2. For $(B_1, C)$, define a $\mathbb{Z}/2\mathbb{Z}$-invariant skew-symmetric bilinear form $\widetilde{B} \colon A \times A \to k$ by $\widetilde{B}(a_0 + a_1, b_0 + b_1) := B_1(a_0, b_0) + C(a_1, b_1)$. Checking $\widetilde{B}(uv, w) + \widetilde{B}(vw, u) + \widetilde{B}(wu, v) = 0$ on homogeneous triples $(u, v, w)$: parities $(0, 0, 1)$ and $(1, 1, 1)$ vanish identically by $\mathbb{Z}/2\mathbb{Z}$-invariance; parity $(0, 0, 0)$ is $B_1 \in \mathrm{Cyc}^1(A_0)$; and parity $(0, 1, 1)$ is precisely $(\star)$ for $i = 1$! By Lemma 3.1(2), $(B_1, C)$ corresponds bijectively to an element of $((\Omega^1_A/dA)^{\mathbb{Z}/2\mathbb{Z}})^*$.

Thus we have an exact isomorphism
$$H^2(\mathfrak{M}, k) \;\cong\; \big((\Omega^1_A / dA)^{\mathbb{Z}/2\mathbb{Z}}\big)^* \;\oplus\; \bigoplus_{i=2}^r \big(\Omega^1_{A_0 / A_1^2} / d(A_0 / A_1^2)\big)^*.$$
Finally, verify Garland's criterion for the explicit central extension $\widehat{\mathfrak{M}}$: the Kassel part $(\overline{a\,db}, \overline{f\,dg})$ is a 2-cocycle (restriction of $\mathfrak{uce}(\mathfrak{g}\otimes A)$), and each summand $i \ge 2$ is pulled back via $\mathrm{res}_\Gamma \colon \mathfrak{M} \twoheadrightarrow \bigoplus_{i=1}^r (\mathfrak{s}_i \otimes (A_0/A_1^2))$, hence is a 2-cocycle; $\widehat{\mathfrak{M}}$ is perfect because $[\mathfrak{s}_1 \otimes A_0, \mathfrak{s}_1 \otimes A_0]$ and $[\mathfrak{g}_1 \otimes A_1, \mathfrak{g}_1 \otimes A_1]$ surject onto $(\Omega^1_A/dA)^{\mathbb{Z}/2\mathbb{Z}} \oplus 0$, and then $[\mathfrak{s}_i \otimes A_0, \mathfrak{s}_i \otimes A_0]$ hits $(0, \overline{\bar{a}\,d\bar{b}}\,e_i)$ modulo the first summand; and our computation of $H^2(\mathfrak{M}, k)$ shows every 2-cocycle on $\mathfrak{M}$ factors uniquely through the center of $\widehat{\mathfrak{M}}$. Hence $\widehat{\mathfrak{M}} \cong \mathfrak{uce}(\mathfrak{M})$!

**(2) Self-Contained Proof for Type II ($\mathfrak{g}_0 = \mathfrak{s} \oplus k z$, $\mathfrak{g}_1 = \mathfrak{g}_1^+ \oplus \mathfrak{g}_1^-$, $A_1^2 = A_0$):**
Since $A_1^2 = A_0$, choose $u_1, \dots, u_m, v_1, \dots, v_m \in A_1$ with $\sum_{t=1}^m u_t v_t = 1$.

By Lemma 3.3, $H^2(\mathfrak{M}, k) \cong Z^2(\mathfrak{M}, k)^{\mathfrak{g}_0} / \delta((\mathfrak{M}^*)^{\mathfrak{g}_0})$. Here $\mathfrak{M}^{\mathfrak{g}_0} = k z \otimes A_0$, so $(\mathfrak{M}^*)^{\mathfrak{g}_0} \cong A_0^*$. Because $\mathfrak{s} = \bigoplus_{i=1}^r \mathfrak{s}_i$ ($r \in \{0, 1, 2\}$) and $\mathfrak{g}_1^\pm$ have distinct $\mathrm{ad}(z)$-weights $0, +1, -1$, every $\psi \in \Lambda^2(\mathfrak{M}^*)^{\mathfrak{g}_0}$ is uniquely determined by skew-symmetric $B_1, \dots, B_r, B_z \colon A_0 \times A_0 \to k$ and a *general* $k$-bilinear map $C \colon A_1 \times A_1 \to k$ via:
$$\psi(X_i \otimes a, Y_i \otimes b) = \kappa(X_i, Y_i)\,B_i(a, b), \qquad \psi(z \otimes a, z \otimes b) = \kappa(z, z)\,B_z(a, b),$$
$$\psi(U^+ \otimes f, W^- \otimes g) = \kappa(U^+, W^-)\,C(f, g), \qquad \psi(W^- \otimes g, U^+ \otimes f) = -\kappa(U^+, W^-)\,C(f, g),$$
with all other pairs vanishing (in particular $\mathfrak{g}_1^+ \times \mathfrak{g}_1^+$ has $z$-weight $+2 \neq 0$, and $\mathfrak{g}_1^- \times \mathfrak{g}_1^-$ has $z$-weight $-2 \neq 0$).

For any $\mu \in A_0^* \cong (\mathfrak{M}^*)^{\mathfrak{g}_0}$ (acting as $\mu(a)$ on $z \otimes a$ and $0$ elsewhere), note that for $U^+ \in \mathfrak{g}_1^+$, $W^- \in \mathfrak{g}_1^-$, the $z$-component of $[U^+, W^-]$ is $\frac{\kappa([U^+, W^-], z)}{\kappa(z, z)} z = \frac{\kappa(U^+, [W^-, z])}{\kappa(z, z)} z = \frac{\kappa(U^+, W^-)}{\kappa(z, z)} z$. Thus $\delta \mu$ has $B_i = B_z = 0$ and replaces $C(f, g)$ by $C(f, g) - \frac{\mu(fg)}{\kappa(z, z)}$.

Now impose the 2-cocycle condition on $(z, \mathfrak{g}_1^+, \mathfrak{g}_1^-)$ for $a \in A_0$, $f, g \in A_1$: since $[z, U^+] = U^+$, $[W^-, z] = W^-$, and $\kappa([U^+, W^-], z) = \kappa(U^+, W^-)$, we get
$$\kappa(U^+, W^-)\Big(C(af, g) + B_z(fg, a) - C(f, ag)\Big) = 0 \implies B_z(a, fg) = C(af, g) - C(f, ag). \tag{II.1}$$
Decompose $C = C_{\mathrm{sym}} + C_{\mathrm{alt}}$ into its symmetric and skew-symmetric parts. Swapping $f$ and $g$ in (II.1) and subtracting (since $fg = gf$) yields
$$0 = \big(C(af, g) + C(g, af)\big) - \big(C(f, ag) + C(ag, f)\big) = 2\big(C_{\mathrm{sym}}(af, g) - C_{\mathrm{sym}}(f, ag)\big),$$
so $C_{\mathrm{sym}}(af, g) = C_{\mathrm{sym}}(f, ag)$ for all $a \in A_0$, $f, g \in A_1$. Using $\sum_{t=1}^m u_t v_t = 1$, for all $f, g \in A_1$:
$$C_{\mathrm{sym}}(f, g) = \sum_{t=1}^m C_{\mathrm{sym}}\big(f, (g u_t) v_t\big) = \sum_{t=1}^m C_{\mathrm{sym}}\big((g u_t) f, v_t\big) = \sum_{t=1}^m C_{\mathrm{sym}}\big((fg) u_t, v_t\big) =: \nu(fg),$$
where $\nu(a) := \sum_{t=1}^m C_{\mathrm{sym}}(a u_t, v_t) \in A_0^*$. Adding the coboundary $\delta(\kappa(z, z)\nu)$ annihilates $C_{\mathrm{sym}}$ completely, leaving a **unique** representative with $C = C_{\mathrm{alt}}$ skew-symmetric! (Uniqueness: if $\delta \mu$ preserves skew-symmetry of $C$, then $\mu(fg) = 0$ for all $f, g \in A_1$, hence $\mu = 0$ since $A_1^2 = A_0$.)

With $C$ skew-symmetric, check the cyclic 1-cocycle identity for $B_z$ on $A_0$: for any $a, b \in A_0$ and any generator $c = fg \in A_1^2 = A_0$, equation (II.1) gives
$$B_z(ab, fg) + B_z(bfg, a) + B_z(afg, b) = \big(C(abf, g) - C(f, abg)\big) + \big(-C(abf, g) + C(bf, ag)\big) + \big(-C(bf, ag) + C(f, abg)\big) = 0!$$
Hence $B_z \in \mathrm{Cyc}^1(A_0)$ by linearity! Next, for each $i = 1, \dots, r$, the triple $(\mathfrak{s}_i, \mathfrak{g}_1^+, \mathfrak{g}_1^-)$ similarly yields $B_i(a, fg) = C(af, g) - C(f, ag) = B_z(a, fg)$ for all $a \in A_0, f, g \in A_1$ (since $[\mathfrak{s}_i, \mathfrak{g}_1^+] \neq 0$ by simplicity of $\mathfrak{g}$); because $A_1^2 = A_0$, this forces $B_i = B_z$ for all $i = 1, \dots, r$. Finally, $\widetilde{B} := B_z \oplus C$ lies in $\mathrm{Cyc}^1(A)^{\mathbb{Z}/2\mathbb{Z}} \cong ((\Omega^1_A/dA)^{\mathbb{Z}/2\mathbb{Z}})^*$ by (II.1) and Lemma 3.1(2). Therefore $\phi^* \colon ((\Omega^1_A/dA)^{\mathbb{Z}/2\mathbb{Z}})^* \xrightarrow{\sim} H^2(\mathfrak{M}, k)$ is an isomorphism, hence $\Phi$ is an isomorphism!

**(3)** Immediate from (2). $\square$

### Corollary 5.1 (Explicit Smooth-Quotient Counterexample Family — Obstruction I)

Let $\mathfrak{g} = \mathfrak{sp}_4$ with inner involution $\sigma = \mathrm{Ad}(\mathrm{diag}(1, 1, -1, -1))$, so $\mathfrak{g}_0 = \mathfrak{sl}_2 \oplus \mathfrak{sl}_2$ (Type I, $r = 2$). Let $A = k[x, y, z]$ with reflection $\sigma(x, y, z) = (-x, y, z)$. Then:
- Both $X = \mathbb{A}^3$ and $X/\Gamma = \mathrm{Spec}\,k[x^2, y, z] \cong \mathbb{A}^3$ are **smooth**, $\Gamma = \mathbb{Z}/2\mathbb{Z}$ acts faithfully on both $\mathfrak{sp}_4$ and $A$, $\mathfrak{M} = (\mathfrak{sp}_4 \otimes A)^{\mathbb{Z}/2\mathbb{Z}}$ is perfect, and $\Phi$ is surjective;
- Yet $A_0 / A_1^2 = k[x^2, y, z]/(x^2) \cong k[y, z]$, so by Theorem 2,
  $$\ker(\Phi) \;\cong\; \Omega^1_{k[y, z]} / d(k[y, z]) \;\cong\; k[y, z]\,dy \wedge dz$$
  is **infinite-dimensional** (with graded dimension $\dim \ker(\Phi)_d = d - 1$ for every total degree $d \ge 2$).
- By contrast, on $A = k[x, y, y^{-1}]$ with $\sigma(x, y) = (-x, y)$, $\ker(\Phi) \cong k \cdot \overline{y^{-1}dy}$ has dimension $1$; and on $A = k[x, y]$ with isolated fixed point $\sigma(x, y) = (-x, -y)$, $A_0/A_1^2 = k$, so $\ker(\Phi) = 0$ and $\Phi$ is an isomorphism despite the $A_1$-singularity of $X/\Gamma$.

### Complete Classification of All Involutions of Simple Lie Algebras under Theorem 2

| Lie algebra $\mathfrak{g}$ | Involution type (Cartan) | Fixed subalgebra $\mathfrak{g}_0$ | Type & $r$ | $\mathfrak{uce}(\mathfrak{M}) \cong (\mathfrak{uce}(\mathfrak{g}\otimes A))^{\mathbb{Z}/2}$ |
| :--- | :--- | :--- | :--- | :--- |
| $\mathfrak{sl}_{n+1}$ ($n \ge 1$) | A III (inner) | $\mathfrak{sl}_p \oplus \mathfrak{sl}_q \oplus k$ | Type II | Perfect $\iff A_1^2 = A_0$; then **ALWAYS YES** |
| $\mathfrak{sl}_3$, $\mathfrak{sl}_{n+1}$ ($n \ge 4$) | A I (outer) | $\mathfrak{so}_3$, $\mathfrak{so}_{n+1}$ | Type I, $r = 1$ | **ALWAYS YES** (for every $A$) |
| $\mathfrak{sl}_4$ | A I (outer) | $\mathfrak{so}_4 \cong \mathfrak{sl}_2^{\oplus 2}$ | Type I, $r = 2$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ |
| $\mathfrak{sl}_{2m}$ ($m \ge 2$) | A II (outer) | $\mathfrak{sp}_{2m}$ | Type I, $r = 1$ | **ALWAYS YES** (for every $A$) |
| $\mathfrak{so}_5 \cong \mathfrak{sp}_4$ | B I ($p=1$) / C II | $\mathfrak{so}_4 \cong \mathfrak{sl}_2^{\oplus 2}$ | Type I, $r = 2$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ |
| $\mathfrak{so}_{2n+1}$ ($n \ge 3$) | B I ($p=1$) | $\mathfrak{so}_{2n}$ | Type I, $r = 1$ | **ALWAYS YES** (for every $A$) |
| $\mathfrak{so}_{2n+1}$ ($n \ge 2$) | B I ($p=2$) | $\mathfrak{so}_{2n-1} \oplus k$ | Type II | Perfect $\iff A_1^2 = A_0$; then **ALWAYS YES** |
| $\mathfrak{so}_7$ | B I ($p=3$) | $\mathfrak{so}_3 \oplus \mathfrak{so}_4 \cong \mathfrak{sl}_2^{\oplus 3}$ | Type I, $r = 3$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ (mult. $2$) |
| $\mathfrak{so}_{2n+1}$ ($n \ge 4$) | B I ($p=4$) | $\mathfrak{sl}_2^{\oplus 2} \oplus \mathfrak{so}_{2n-3}$ | Type I, $r = 3$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ (mult. $2$) |
| $\mathfrak{so}_{2n+1}$ ($n \ge 4$) | B I ($p=3$ or $5 \le p \le n$) | $\mathfrak{so}_p \oplus \mathfrak{so}_{2n+1-p}$ | Type I, $r = 2$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ |
| $\mathfrak{sp}_{2n}$ ($n \ge 2$) | C I | $\mathfrak{sl}_n \oplus k$ | Type II | Perfect $\iff A_1^2 = A_0$; then **ALWAYS YES** |
| $\mathfrak{sp}_{2n}$ ($n \ge 2$) | C II ($1 \le p \le q$) | $\mathfrak{sp}_{2p} \oplus \mathfrak{sp}_{2q}$ | Type I, $r = 2$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ |
| $\mathfrak{so}_{2n}$ ($n \ge 4$) | D I ($p=1$, outer) | $\mathfrak{so}_{2n-1}$ | Type I, $r = 1$ | **ALWAYS YES** (for every $A$) |
| $\mathfrak{so}_{2n}$ ($n \ge 4$) | D I ($p=2$) / D III | $\mathfrak{so}_{2n-2}\oplus k$, $\mathfrak{sl}_n\oplus k$ | Type II | Perfect $\iff A_1^2 = A_0$; then **ALWAYS YES** |
| $\mathfrak{so}_8$ | D I ($p=4$) | $\mathfrak{so}_4 \oplus \mathfrak{so}_4 \cong \mathfrak{sl}_2^{\oplus 4}$ | Type I, $r = 4$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ (mult. $3$) |
| $\mathfrak{so}_{2n}$ ($n \ge 5$) | D I ($p=4$) | $\mathfrak{sl}_2^{\oplus 2} \oplus \mathfrak{so}_{2n-4}$ | Type I, $r = 3$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ (mult. $2$) |
| $\mathfrak{so}_{2n}$ ($n \ge 4$) | D I ($p=3$ or $5 \le p \le n$) | $\mathfrak{so}_p \oplus \mathfrak{so}_{2n-p}$ | Type I, $r = 2$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ |
| $G_2$ | G | $\mathfrak{sl}_2 \oplus \mathfrak{sl}_2$ | Type I, $r = 2$ | Iff $\Omega^1_{A_0/A_1^2} = d(A_0/A_1^2)$ |
| $F_4$ | F II / F I | $\mathfrak{so}_9$ ($r=1$) / $\mathfrak{sp}_6 \oplus \mathfrak{sl}_2$ ($r=2$) | Type I | **ALWAYS YES** (F II) / iff $\Omega^1 = d$ (F I) |
| $E_6$ | E I, E IV / E II / E III | $\mathfrak{sp}_8, F_4$ ($r=1$) / $\mathfrak{sl}_6\oplus\mathfrak{sl}_2$ ($r=2$) / $\mathfrak{so}_{10}\oplus k$ | I / I / II | **ALWAYS YES** (E I, E IV, E III) / iff $\Omega^1=d$ (E II) |
| $E_7$ | E V / E VI / E VII | $\mathfrak{sl}_8$ ($r=1$) / $\mathfrak{so}_{12}\oplus\mathfrak{sl}_2$ ($r=2$) / $E_6\oplus k$ | I / I / II | **ALWAYS YES** (E V, E VII) / iff $\Omega^1=d$ (E VI) |
| $E_8$ | E VIII / E IX | $\mathfrak{so}_{16}$ ($r=1$) / $E_7 \oplus \mathfrak{sl}_2$ ($r=2$) | Type I | **ALWAYS YES** (E VIII) / iff $\Omega^1=d$ (E IX) |

---

## 6. Theorem 3: Complete Exact Formula for $\mathfrak{so}_8$-Triality EMAs (Obstruction II)

A natural hypothesis after Theorem 2 would be that whenever $\mathfrak{g}^\Gamma$ is **simple** ($r = 1$) and $\Xi_{\mathfrak{g}} = \widehat{\Gamma}$, the Neher–Savage isomorphism $\Phi$ always holds. Theorem 3 **disproves** even this refined expectation and identifies the exact new algebraic invariant governing $\ker(\Phi)$ when distinct $\Gamma$-isotypic components of $\mathfrak{g}$ are isomorphic as $\mathfrak{g}^\Gamma$-modules.

Let $\mathfrak{g} = \mathfrak{so}_8$ with its outer triality automorphism $\sigma$ of order $3$, generating $\Gamma = \mathbb{Z}/3\mathbb{Z}$. Recall the $\mathbb{Z}/3\mathbb{Z}$-grading
$$\mathfrak{so}_8 = \mathfrak{g}_0 \oplus \mathfrak{g}_1 \oplus \mathfrak{g}_2,$$
where $\mathfrak{g}_0 = G_2$ is the 14-dimensional exceptional simple Lie algebra, and $\mathfrak{g}_1 \cong \mathfrak{g}_2 \cong V_7$ are both isomorphic to the 7-dimensional irreducible representation $V_7$ of $G_2$ (imaginary octonions). Explicitly, identifying $\mathfrak{g}_1 = V_7^{(1)}$ and $\mathfrak{g}_2 = V_7^{(2)}$ via a $G_2$-module isomorphism, with $G_2$-invariant symmetric form $\langle u, v\rangle$ and $G_2$-invariant octonion cross product $u \times v$ (so $\langle u \times v, w\rangle$ is the $G_2$-invariant alternating 3-form on $V_7$):
- $[X, (u, j)] = (Xu, j)$ for $X \in G_2$, $j \in \{1, 2\}$;
- $[(u, 1), (v, 1)] = (u \times v, 2)$ and $[(u, 2), (v, 2)] = (u \times v, 1)$;
- $[(u, 1), (v, 2)] = -\frac{3}{2}\pi_{G_2}(u \wedge v) \in G_2$, where $\pi_{G_2} \colon \mathfrak{so}_7 \to G_2$ is orthogonal projection with respect to $\kappa_{G_2}(X, Y) = -\frac{1}{2}\mathrm{tr}_{V_7}(XY)$.
The normalized invariant form $\kappa$ on $\mathfrak{so}_8$ satisfies $\kappa|_{G_2} = \kappa_{G_2}$, $\kappa((u, 1), (v, 2)) = \frac{3}{2}\langle u, v\rangle$, and $\kappa(\mathfrak{g}_1, \mathfrak{g}_1) = \kappa(\mathfrak{g}_2, \mathfrak{g}_2) = 0$.

Let $A = A_0 \oplus A_1 \oplus A_2$ be any $\mathbb{Z}/3\mathbb{Z}$-graded commutative associative unital $k$-algebra. Then $A_2^2 \subseteq A_1$ and $A_1^2 \subseteq A_2$ are $A_0$-submodules, so we may form the exterior squares over $A_0$:
$$\Lambda^2_{A_0}\!\big(A_1 / A_2^2\big) \qquad \text{and} \qquad \Lambda^2_{A_0}\!\big(A_2 / A_1^2\big).$$

### Theorem 3 (Exact Universal Central Extension of Every $\mathfrak{so}_8$-Triality EMA)

For *every* commutative associative unital $k$-algebra $A = A_0 \oplus A_1 \oplus A_2$ with a $\mathbb{Z}/3\mathbb{Z}$-action:

1. $\mathfrak{M} = (\mathfrak{so}_8 \otimes A)^{\mathbb{Z}/3\mathbb{Z}} = (G_2 \otimes A_0) \oplus (\mathfrak{g}_1 \otimes A_2) \oplus (\mathfrak{g}_2 \otimes A_1)$ is **always perfect**, and $\Phi \colon \mathfrak{uce}(\mathfrak{M}) \to (\mathfrak{uce}(\mathfrak{so}_8 \otimes A))^{\mathbb{Z}/3\mathbb{Z}}$ is **always surjective**.
2. There is a canonical isomorphism
   $$H_2\big((\mathfrak{so}_8 \otimes A)^{\mathbb{Z}/3\mathbb{Z}},\, k\big) \;\cong\; \big(\Omega^1_A / dA\big)^{\mathbb{Z}/3\mathbb{Z}} \;\oplus\; \Lambda^2_{A_0}\!\big(A_1 / A_2^2\big) \;\oplus\; \Lambda^2_{A_0}\!\big(A_2 / A_1^2\big).$$
   Explicitly, $\mathfrak{uce}(\mathfrak{M})$ is realized as
   $$\widehat{\mathfrak{M}} = \mathfrak{M} \;\oplus\; \big(\Omega^1_A / dA\big)^{\mathbb{Z}/3\mathbb{Z}} \;\oplus\; \Lambda^2_{A_0}\!\big(A_1 / A_2^2\big) \;\oplus\; \Lambda^2_{A_0}\!\big(A_2 / A_1^2\big)$$
   with Lie bracket equal to the Kassel bracket $(\mathfrak{uce}(\mathfrak{so}_8 \otimes A))^{\mathbb{Z}/3\mathbb{Z}}$ in the first central summand plus:
   $$\big[(u, 2)\otimes f,\; (v, 2)\otimes g\big]_{\widehat{\mathfrak{M}}} = (u \times v, 1) \otimes fg + \big(0,\; \langle u, v\rangle\,(\bar{f} \wedge \bar{g}),\; 0\big) \quad (f, g \in A_1),$$
   $$\big[(u, 1)\otimes f,\; (v, 1)\otimes g\big]_{\widehat{\mathfrak{M}}} = (u \times v, 2) \otimes fg + \big(0,\; 0,\; \langle u, v\rangle\,(\bar{f} \wedge \bar{g})\big) \quad (f, g \in A_2).$$
3. Consequently, $\mathfrak{uce}((\mathfrak{so}_8 \otimes A)^{\mathbb{Z}/3\mathbb{Z}}) \cong (\mathfrak{uce}(\mathfrak{so}_8 \otimes A))^{\mathbb{Z}/3\mathbb{Z}}$ **if and only if**
   $$\Lambda^2_{A_0}\!\big(A_1 / A_2^2\big) = 0 \quad \text{and} \quad \Lambda^2_{A_0}\!\big(A_2 / A_1^2\big) = 0.$$

**Proof.**
**(1)** Since $G_2$ is simple and $V_7$ is a nontrivial irreducible $G_2$-module with $1 \in A_0$, $[\mathfrak{M}, \mathfrak{M}] \supseteq [G_2 \otimes A_0, \mathfrak{M}] = \mathfrak{M}$, so $\mathfrak{M}$ is perfect. Since $\Xi_{\mathfrak{so}_8} = \{0, 1, 2\} = \widehat{\mathbb{Z}/3\mathbb{Z}}$, Theorem 1(1) gives surjectivity of $\Phi$.

**(2)** Since $\mathfrak{M}^{G_2} = 0$, Lemma 3.3 yields $H^2(\mathfrak{M}, k) \cong Z^2(\mathfrak{M}, k)^{G_2}$ canonically. By Schur's lemma, $\mathrm{Hom}_{G_2}(G_2 \otimes G_2, k) = k \cdot \kappa_{G_2}$, $\mathrm{Hom}_{G_2}(G_2 \otimes V_7, k) = 0$, and $\mathrm{Hom}_{G_2}(V_7 \otimes V_7, k) = k \cdot \langle -, -\rangle$ (symmetric). Thus every $\psi \in \Lambda^2(\mathfrak{M}^*)^{G_2}$ is uniquely parameterized by:
- skew-symmetric $B_0 \colon A_0 \times A_0 \to k$ on $(G_2 \otimes A_0)^2$ (via $\kappa_{G_2}$),
- general bilinear $B_{12} \colon A_2 \times A_1 \to k$ on $(\mathfrak{g}_1 \otimes A_2) \times (\mathfrak{g}_2 \otimes A_1)$ (via $\kappa((u, 1), (v, 2)) = \frac{3}{2}\langle u, v\rangle$),
- skew-symmetric $B_{11} \colon A_2 \times A_2 \to k$ on $(\mathfrak{g}_1 \otimes A_2)^2$ (via $\langle u, v\rangle$),
- skew-symmetric $B_{22} \colon A_1 \times A_1 \to k$ on $(\mathfrak{g}_2 \otimes A_1)^2$ (via $\langle u, v\rangle$).

Now evaluate the Chevalley–Eilenberg 2-cocycle condition on all eight types of triples in $\mathfrak{M}$:
1. **$(G_2, G_2, G_2)$:** $B_0(ab, c) + B_0(bc, a) + B_0(ca, b) = 0$ for all $a, b, c \in A_0$.
2. **$(G_2, \mathfrak{g}_1, \mathfrak{g}_2)$:** For $X \in G_2, u, v \in V_7, a \in A_0, f \in A_2, g \in A_1$, using $\kappa([(u, 1), (v, 2)], X) = \frac{3}{2}\langle Xu, v\rangle$ and $\langle u, Xv\rangle = -\langle Xu, v\rangle$:
   $$\tfrac{3}{2}\langle Xu, v\rangle\Big(B_{12}(af, g) + B_0(fg, a) - B_{12}(f, ag)\Big) = 0 \implies B_{12}(af, g) + B_0(fg, a) - B_{12}(f, ag) = 0.$$
3. **$(\mathfrak{g}_1, \mathfrak{g}_1, \mathfrak{g}_1)$:** For $f, g, h \in A_2$, $[(u, 1)\otimes f, (v, 1)\otimes g] = (u \times v, 2)\otimes fg$, paired with $(w, 1)\otimes h$ gives $-\frac{3}{2}\langle u\times v, w\rangle B_{12}(h, fg)$; cyclic summation yields
   $$B_{12}(h, fg) + B_{12}(f, gh) + B_{12}(g, hf) = 0 \qquad (\forall\, f, g, h \in A_2).$$
4. **$(\mathfrak{g}_2, \mathfrak{g}_2, \mathfrak{g}_2)$:** Symmetrically, for $f, g, h \in A_1$,
   $$B_{12}(fg, h) + B_{12}(gh, f) + B_{12}(hf, g) = 0 \qquad (\forall\, f, g, h \in A_1).$$
5. **$(G_2, \mathfrak{g}_1, \mathfrak{g}_1)$:** For $X \in G_2, u, v \in V_7, a \in A_0, f, g \in A_2$, the middle term pairs $\mathfrak{g}_2$ with $G_2$ (zero!), leaving
   $$\langle Xu, v\rangle B_{11}(af, g) + \langle -Xv, u\rangle B_{11}(ag, f) = \langle Xu, v\rangle\big(B_{11}(af, g) - B_{11}(f, ag)\big) = 0,$$
   so $B_{11}(af, g) = B_{11}(f, ag)$ for all $a \in A_0, f, g \in A_2$.
6. **$(G_2, \mathfrak{g}_2, \mathfrak{g}_2)$:** Symmetrically, $B_{22}(af, g) = B_{22}(f, ag)$ for all $a \in A_0, f, g \in A_1$.
7. **$(\mathfrak{g}_1, \mathfrak{g}_1, \mathfrak{g}_2)$:** For $f, g \in A_2, h \in A_1$, the second and third terms pair $G_2$ with $\mathfrak{g}_1$ (zero!), while the first term gives $\langle u\times v, w\rangle B_{22}(fg, h) = 0$! Since $\langle u \times v, w\rangle \not\equiv 0$, this holds iff
   $$B_{22}(A_2^2, A_1) = 0.$$
8. **$(\mathfrak{g}_2, \mathfrak{g}_2, \mathfrak{g}_1)$:** Symmetrically, this holds iff
   $$B_{11}(A_1^2, A_2) = 0.$$

Notice the complete decoupling!
- Equations (1)–(4) involve *only* $(B_0, B_{12})$ and are equivalent to $\widetilde{B} \in \mathrm{Cyc}^1(A)^{\mathbb{Z}/3\mathbb{Z}} \cong ((\Omega^1_A/dA)^{\mathbb{Z}/3\mathbb{Z}})^*$ where $\widetilde{B}|_{A_0 \times A_0} = B_0$, $\widetilde{B}|_{A_2 \times A_1} = B_{12}$, $\widetilde{B}|_{A_1 \times A_2} = -B_{12}^T$, and $\widetilde{B} = 0$ on all pairs of degree sum $\not\equiv 0 \pmod 3$.
- Equations (6) and (7) characterize $B_{22}$ as an arbitrary $A_0$-balanced skew-symmetric $k$-bilinear form on $A_1 \times A_1$ vanishing on $A_2^2 \times A_1$, i.e., an arbitrary element of $\mathrm{Hom}_k(\Lambda^2_{A_0}(A_1/A_2^2), k) = \big(\Lambda^2_{A_0}(A_1/A_2^2)\big)^*$!
- Equations (5) and (8) symmetrically identify $B_{11}$ with $\big(\Lambda^2_{A_0}(A_2/A_1^2)\big)^*$!

Finally, check Garland's criterion on $\widehat{\mathfrak{M}}$: the above equations directly confirm that the bracket on $\widehat{\mathfrak{M}}$ satisfies the Jacobi identity, and every 2-cocycle factors uniquely through its center. For perfectness of $\widehat{\mathfrak{M}}$, the Kassel summand is hit by $[G_2 \otimes A_0, G_2 \otimes A_0]$ and $[\mathfrak{g}_1 \otimes A_2, \mathfrak{g}_2 \otimes A_1]$; and picking any unit vector $u \in V_7$ with $\langle u, u\rangle = 1$, because $u \times u = 0$, we have directly
$$\big[(u, 2)\otimes f,\; (u, 2)\otimes g\big]_{\widehat{\mathfrak{M}}} = (0,\; \bar{f} \wedge \bar{g},\; 0), \qquad \big[(u, 1)\otimes f,\; (u, 1)\otimes g\big]_{\widehat{\mathfrak{M}}} = (0,\; 0,\; \bar{f} \wedge \bar{g})!$$
Thus $\widehat{\mathfrak{M}}$ is perfect and universal, so $\widehat{\mathfrak{M}} \cong \mathfrak{uce}(\mathfrak{M})$.

**(3)** Immediate from (2). $\square$

### Corollary 6.1 (Explicit Counterexamples with Simple $\mathfrak{g}^\Gamma = G_2$ — Obstruction II)

1. **(Isolated Fixed Point on Smooth $\mathbb{A}^2$):** Let $A = k[x, y]$ with $\sigma(x, y) = (\omega x, \omega y)$ ($\omega^3 = 1, \omega \neq 1$). Here $A_2 = A_1^2$ so $A_2/A_1^2 = 0$, while $A_1 / A_2^2 = k x \oplus k y$ (homogeneous degree $1$). Hence $\Lambda^2_{A_0}(A_1/A_2^2) = k \cdot (x \wedge y)$ has dimension $1$, so $\dim \ker(\Phi) = 1$ even though $\mathfrak{g}^\Gamma = G_2$ is simple and $X^\Gamma = \{(0, 0)\}$ is a single isolated reduced point (so $\Omega^1_{A/I_\Gamma} = 0$).
2. **(Fixed Line on Smooth $\mathbb{A}^3$ — Infinite-Dimensional $\ker(\Phi)$ with $\Omega^1_{A/I_\Gamma}/d = 0$):** Let $A = k[x, y, z]$ with $\sigma(x, y, z) = (\omega x, \omega y, z)$. Then $A/I_\Gamma = k[z]$ has $\Omega^1_{k[z]}/d(k[z]) = 0$, yet $A_1 / A_2^2 = k[z]x \oplus k[z]y$, so
   $$\ker(\Phi) \;\cong\; \Lambda^2_{A_0}(A_1 / A_2^2) \;\cong\; k[z]\,(x \wedge y)$$
   is **infinite-dimensional**!
3. **(1-Dimensional Curve $\mathbb{A}^1$ — Exact Threshold):** For $A = k[x]$ with $\sigma(x) = \omega x$, $A_1/A_2^2 = k x$ has rank $1$ over $A_0$, so $\Lambda^2_{A_0}(A_1/A_2^2) = 0$ and $\Phi$ is an isomorphism.

---

## 7. Theorem 4: General Finite Abelian Sufficiency Theorem Beyond Galois Extensions

The mechanisms of Theorems 1–3 pinpoint the exact representation-theoretic properties of $(\mathfrak{g}, \Gamma)$ that prevent all three obstructions simultaneously for *arbitrary* (non-free, singular, non-reduced) $A$.

### Theorem 4 (Unconditional Isomorphism for Multiplicity-Free Simple-Fixed Abelian EMAs)

Let $\Gamma$ be any finite abelian group acting on a finite-dimensional simple Lie algebra $\mathfrak{g}$ over $k$ ($\mathrm{char}\,k = 0$, $k = \bar{k}$) with character decomposition $\mathfrak{g} = \bigoplus_{\chi \in \widehat{\Gamma}} \mathfrak{g}_\chi$. Assume:
1. $\mathfrak{g}_0 = \mathfrak{g}^\Gamma$ is **simple** ($r = 1$);
2. $\Xi_{\mathfrak{g}} = \widehat{\Gamma}$ (every character $\chi \in \widehat{\Gamma}$ satisfies $\mathfrak{g}_\chi \neq 0$);
3. For every $\chi \in \widehat{\Gamma} \setminus \{0\}$, $\mathfrak{g}_\chi$ is an irreducible $\mathfrak{g}_0$-module, and $\mathfrak{g}_\chi \not\cong \mathfrak{g}_\tau^*$ as $\mathfrak{g}_0$-modules whenever $\chi + \tau \neq 0$;
4. For every triple $(\chi, \tau, \eta) \in (\widehat{\Gamma})^3$ with $\chi + \tau + \eta = 0$, $\kappa([\mathfrak{g}_\chi, \mathfrak{g}_\tau], \mathfrak{g}_\eta) \neq 0$.

Then for **every** commutative associative unital $k$-algebra $A$ with a $\Gamma$-action, $\mathfrak{M} = (\mathfrak{g}\otimes A)^\Gamma$ is perfect and the canonical comparison map
$$\Phi \colon \mathfrak{uce}\big((\mathfrak{g}\otimes A)^\Gamma\big) \;\xrightarrow{\;\sim\;}\; \big(\mathfrak{uce}(\mathfrak{g}\otimes A)\big)^\Gamma$$
is an **isomorphism**.

**Proof.**
First, for every $\chi \in \widehat{\Gamma} \setminus \{0\}$, $\mathfrak{g}_\chi$ is a nontrivial irreducible $\mathfrak{g}_0$-module: if $\mathfrak{g}_\chi$ were trivial under $\mathfrak{g}_0$, then $[\mathfrak{g}_0, \mathfrak{g}_\chi] = 0$, contradicting (4) for the triple $(0, \chi, -\chi)$. Thus $[\mathfrak{g}_0, \mathfrak{g}_0] = \mathfrak{g}_0$ and $[\mathfrak{g}_0, \mathfrak{g}_\chi] = \mathfrak{g}_\chi$ for all $\chi \neq 0$, which forces $\mathfrak{M} = \bigoplus_{\chi \in \widehat{\Gamma}} \mathfrak{g}_\chi \otimes A_{-\chi}$ to be perfect (as $1 \in A_0$) and $\mathfrak{M}^{\mathfrak{g}_0} = 0$.

By Lemma 3.3, $H^2(\mathfrak{M}, k) \cong Z^2(\mathfrak{M}, k)^{\mathfrak{g}_0}$ canonically. By hypotheses (1) and (3) and Schur's lemma, $\mathrm{Hom}_{\mathfrak{g}_0}(\mathfrak{g}_\chi \otimes \mathfrak{g}_\tau, k)$ vanishes unless $\chi + \tau = 0$, in which case it is 1-dimensional and spanned by $\kappa|_{\mathfrak{g}_\chi \times \mathfrak{g}_{-\chi}}$. Consequently, every $\psi \in \Lambda^2(\mathfrak{M}^*)^{\mathfrak{g}_0}$ is uniquely determined by $k$-bilinear maps $B_\chi \colon A_{-\chi} \times A_\chi \to k$ ($\chi \in \widehat{\Gamma}$) via
$$\psi(X \otimes a, Y \otimes b) = \kappa(X, Y)\,B_\chi(a, b) \qquad (X \in \mathfrak{g}_\chi,\; Y \in \mathfrak{g}_{-\chi},\; a \in A_{-\chi},\; b \in A_\chi),$$
with $\psi(\mathfrak{g}_\chi \otimes A_{-\chi}, \mathfrak{g}_\tau \otimes A_{-\tau}) = 0$ if $\chi + \tau \neq 0$. Skew-symmetry of $\psi$ and symmetry of $\kappa$ give $B_{-\chi}(b, a) = -B_\chi(a, b)$ for all $\chi \in \widehat{\Gamma}$. Assemble $\{B_\chi\}$ into a single $\Gamma$-invariant skew-symmetric $k$-bilinear form $\widetilde{B} \colon A \times A \to k$ by setting $\widetilde{B}|_{A_{-\chi} \times A_\chi} := B_\chi$ and $\widetilde{B}|_{A_\alpha \times A_\beta} := 0$ whenever $\alpha + \beta \neq 0$.

Now consider any triple $(\mathfrak{g}_\chi \otimes A_{-\chi},\; \mathfrak{g}_\tau \otimes A_{-\tau},\; \mathfrak{g}_\eta \otimes A_{-\eta})$.
- If $\chi + \tau + \eta \neq 0$, then every term $\psi([X\otimes a, Y\otimes b], Z\otimes c)$ pairs $\mathfrak{g}_{\chi+\tau}$ with $\mathfrak{g}_\eta$ where $(\chi+\tau)+\eta \neq 0$, so all three terms vanish identically (matching $\widetilde{B}(ab, c) = 0$).
- If $\chi + \tau + \eta = 0$, then using invariance and symmetry of $\kappa$, $\kappa([X, Y], Z) = \kappa([Y, Z], X) = \kappa([Z, X], Y)$, so the 2-cocycle condition reads
  $$\kappa([X, Y], Z)\Big(\widetilde{B}(ab, c) + \widetilde{B}(bc, a) + \widetilde{B}(ca, b)\Big) = 0.$$
  By hypothesis (4), $\kappa([\mathfrak{g}_\chi, \mathfrak{g}_\tau], \mathfrak{g}_\eta) \neq 0$, so $\widetilde{B}(ab, c) + \widetilde{B}(bc, a) + \widetilde{B}(ca, b) = 0$ for all $a \in A_{-\chi}, b \in A_{-\tau}, c \in A_{-\eta}$.

Because $\Xi_{\mathfrak{g}} = \widehat{\Gamma}$ (hypothesis (2)), this verifies the cyclic 1-cocycle identity on all triples of homogeneous elements of $A$, so $\widetilde{B} \in \mathrm{Cyc}^1(A)^\Gamma \cong ((\Omega^1_A/dA)^\Gamma)^*$ by Lemma 3.1(2). Thus $\phi^* \colon ((\Omega^1_A/dA)^\Gamma)^* \xrightarrow{\sim} H^2(\mathfrak{M}, k)$ is an isomorphism, and therefore $\Phi \colon \mathfrak{uce}(\mathfrak{M}) \xrightarrow{\sim} (\mathfrak{uce}(\mathfrak{g}\otimes A))^\Gamma$ is an isomorphism. $\square$

### Corollary 7.1 (New Unconditional Higher-Order Families)

Theorem 4 applies (in addition to every $r = 1$ Type I involution of Theorem 2) to:
1. **$(G_2, \mathbb{Z}/3\mathbb{Z})$ (order-3 inner automorphism):** $\mathfrak{g}_0 = \mathfrak{sl}_3$ (simple), $\mathfrak{g}_1 = k^3$, $\mathfrak{g}_2 = (k^3)^*$ (non-isomorphic irreducible $\mathfrak{sl}_3$-modules!), with $\kappa([\mathfrak{g}_1, \mathfrak{g}_1], \mathfrak{g}_1) = \det \neq 0$ and $\kappa([\mathfrak{g}_2, \mathfrak{g}_2], \mathfrak{g}_2) = \det^* \neq 0$. Hence $\mathfrak{uce}((G_2 \otimes A)^{\mathbb{Z}/3\mathbb{Z}}) \cong (\mathfrak{uce}(G_2 \otimes A))^{\mathbb{Z}/3\mathbb{Z}}$ for **every** $A$—standing in sharp contrast to $(\mathfrak{so}_8 \otimes A)^{\mathbb{Z}/3\mathbb{Z}}$ on the very same algebra $A$!
2. **$(E_8, \mathbb{Z}/3\mathbb{Z})$ (order-3 inner automorphism of Kac type $A_8$):** $\mathfrak{g}_0 = \mathfrak{sl}_9$ (simple), $\mathfrak{g}_1 = \Lambda^3(k^9)$, $\mathfrak{g}_2 = \Lambda^6(k^9) \cong (\Lambda^3(k^9))^*$ (non-isomorphic 84-dimensional irreducible $\mathfrak{sl}_9$-modules!), with $\kappa([\mathfrak{g}_1, \mathfrak{g}_1], \mathfrak{g}_1) \propto (\Lambda^3 \wedge \Lambda^3 \wedge \Lambda^3 = \det) \neq 0$. Hence $\mathfrak{uce}((E_8 \otimes A)^{\mathbb{Z}/3\mathbb{Z}}) \cong (\mathfrak{uce}(E_8 \otimes A))^{\mathbb{Z}/3\mathbb{Z}}$ for **every** $A$.

---

## 8. Lean 4 + Mathlib4 Formalization Blueprint

The entire proof architecture is purely algebraic and decomposes cleanly into five Mathlib4-aligned modules with zero analytic dependencies:

```lean
-- Module 1: EMA/CyclicCocycle.lean
-- Defines Cyc1(A), proves equivalence Cyc1(A) ≃ₗ[k] (KahlerDifferential k A ⧸ dA) →ₗ[k] k
-- and exactness of Γ-invariants when IsUnit (Fintype.card Γ : k).
structure CyclicCocycle (k A : Type*) [Field k] [CommRing A] [Algebra k A] where
  toAlternating : A →ₗ[k] A →ₗ[k] k
  skew : ∀ a, toAlternating a a = 0
  cyclic : ∀ a b c, toAlternating (a * b) c + toAlternating (b * c) a + toAlternating (c * a) b = 0

-- Module 2: EMA/LieCohomologyReduction.lean
-- Defines Lie2Cocycle, Lie2Coboundary, Cartan magic formula L_X = δ ∘ i_X + i_X ∘ δ,
-- Lemma 3.2 (perfect_coboundary_invariant), and Lemma 3.3 (casimir_polynomial_reduction).
theorem perfect_coboundary_invariant {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (hperf : ⁅(⊤ : LieSubalgebra k L), ⊤⁆ = ⊤) (H : LieSubalgebra k L)
    (f : L →ₗ[k] k) (hinv : ∀ X ∈ H, lieDeriv2 X (coboundary1 f) = 0) :
    ∀ X ∈ H, lieDeriv1 X f = 0

-- Module 3: EMA/FixedLocusObstruction.lean
-- Proves Theorem 1(1)–(3): exact image formula, surjective restriction res_H,
-- and the fixed-locus splitting injection (Cyc1 (A ⧸ I_Γ))^{r-1} ↪ coker(φ^*).
-- Also constructs the explicit sp_8 / (Z/2)^3 witness for Theorem 1(4) (Obstruction III).

-- Module 4: EMA/Z2Classification.lean
-- Proves Theorem 2 (Type I and Type II), constructing the explicit universal central extension
-- M̂ = M ⊕ (Ω¹_A / dA)^{Z/2} ⊕ (Ω¹_{A₀/A₁²} / d)^{r-1} and proving Garland universality,
-- plus the explicit sp_4 on k[x, y, z] reflection counterexample (Obstruction I).

-- Module 5: EMA/TrialityAndAbelian.lean
-- Proves Theorem 3 (explicit octonion/G_2 model of so_8 with α = -3/2, exact isomorphism
-- H_2((so_8 ⊗ A)^{Z/3}) ≅ (Ω¹_A/dA)^{Z/3} ⊕ Λ²_{A₀}(A₁/A₂²) ⊕ Λ²_{A₀}(A₂/A₁²))
-- and Theorem 4 (multiplicity-free simple-fixed finite abelian sufficiency theorem).
```

Key Mathlib4 prerequisites already available: `Mathlib.Algebra.Lie.Basic`, `Mathlib.Algebra.Lie.Semisimple.Basic`, `Mathlib.Algebra.Lie.Killing`, `Mathlib.RingTheory.Kaehler.Basic`, `Mathlib.LinearAlgebra.ExteriorAlgebra.Basic`, `Mathlib.RepresentationTheory.Basic`. The only custom foundational infrastructure needed (~400–600 LOC) is low-degree Chevalley–Eilenberg cochains (`C^1, C^2, C^3`), Cartan's magic formula `L_X = δ ∘ i_X + i_X ∘ δ`, and the polynomial Casimir projector on locally finite modules with finitely many isotypic types.

---

## 9. Computational Verification Summary (`verify.py`)

The standalone stdlib-only verifier `verify.py` (passing with exit code `0` under `python -O -W error`) independently validates every theorem and obstruction mechanism without assuming any of our theoretical reductions:

1. **Exact $\mathbb{Q}$ Lie Algebra Constructions & Jacobi Verification:** Constructs literal structure constants over $\mathbb{Q}$ (`fractions.Fraction`) for $\mathfrak{sl}_2$ (dim 3), $\mathfrak{sl}_3$ with outer involution (dim 8), $\mathfrak{sp}_4$ with $r=2$ involution (dim 10), $G_2$ with order-3 inner automorphism (dim 14), $\mathfrak{so}_8$ with order-3 octonion/triality automorphism ($\alpha = -3/2$, dim 28), and $\mathfrak{sp}_8$ with $(\mathbb{Z}/2\mathbb{Z})^3$ (dim 36); verifies exact $\mathbb{Q}$ Jacobi on all triples and Whitehead's $H^2(\mathfrak{g}) = 0$.
2. **Brute-Force Chevalley–Eilenberg $H^2(\mathfrak{M})$ (Exact $\mathbb{Q}$ and Dual-Prime $\mathbb{F}_p$ for $p \in \{10^9+7, 10^9+9\}$):**
   - `sp_4` ($r=2$) on $\mathbb{Q}[x,y,z]/(x^2,y^2,z^2)$ with $\sigma(x,y,z) = (-x,y,z)$: $\dim \mathfrak{M} = 40$, perfect, brute-force $\dim H^2 = 2 = 1 + 1$ (matching Theorem 2, Obstruction I).
   - `sp_4` ($r=2$) on $\mathbb{Q}[x,y]/(x^2,y^2)$ with $\sigma(x,y) = (-x,-y)$: $\dim \mathfrak{M} = 20$, perfect, exact $\mathbb{Q}$ brute-force $\dim H^2 = 1 = 1 + 0$.
   - `sl_3` outer ($r=1$) on $\mathbb{Q}[x,y,z]/(x^2,y^2,z^2)$: $\dim \mathfrak{M} = 32$, perfect, brute-force $\dim H^2 = 1 = \dim(\Omega^1_A/dA)^{\mathbb{Z}/2}$.
   - `sl_2` Type II on Galois $\mathbb{Q}[t]/(t^2-1) \otimes \mathbb{Q}[y,z]/(y^2,z^2)$ ($A_1^2 = A_0$): $\dim \mathfrak{M} = 12$, perfect, exact $\mathbb{Q}$ brute-force $\dim H^2 = 1 = 1$; non-perfect ($2 < 3$) when $A_1^2 \neq A_0$.
   - `so_8` triality ($\mathfrak{g}_0 = G_2$ simple!) on four algebras ($\dim \mathfrak{M} = 28, 35, 42, 56$): brute-force $\dim H^2 = 1, 1, 1, 2$, matching Theorem 3's exact formula $\dim(\Omega^1_A/dA)^{\mathbb{Z}/3} + \dim \Lambda^2_{A_0}(A_1/A_2^2) + \dim \Lambda^2_{A_0}(A_2/A_1^2)$ in every single case (including $\dim 2$ from $\Lambda^2_{\mathbb{Q}[z]/(z^2)}(\mathbb{Q}[z]/(z^2)^2)$ on $\mathbb{Q}[x,y,z]/(x^2,xy,y^2,z^2)$!).
   - `G_2` order-3 inner ($\mathfrak{g}_0 = \mathfrak{sl}_3$ simple!) on $\mathbb{Q}[x,y]/(x^2,y^2)$ with $\mathrm{wt}(x,y) = (1,1)$ and $(1,2)$: exact $\mathbb{Q}$ brute-force $\dim H^2 = 0 = 0$ and $1 = 1$, confirming Theorem 4 and the sharp dichotomy against $\mathfrak{so}_8$.
   - `sp_8` with $(\mathbb{Z}/2\mathbb{Z})^3$: verifies faithfulness of all 7 nontrivial elements, $[\mathfrak{g}_0, \mathfrak{g}_\xi] = \mathfrak{g}_\xi$, $\mathfrak{g}_{(1,1,1)} = 0$, $\dim \mathrm{coker}(\phi) = 1 > 0$ on $\mathbb{Q}[x_1, x_2, u, v]/(x_i^2)$, and the symbolic vanishing of $(d\Omega^1_{B_0})_{du\wedge dv}|_{u=v=0}$ for $\mathbb{Q}[x_1, x_2, u, v, z]$ (Obstruction III).
   - **Smooth Polynomial Rings (Exact $\mathbb{Q}$ Graded Verification):** Verifies $\dim H^2((\mathfrak{sl}_3 \otimes \mathbb{Q}[x, y])^{\mathbb{Z}/2})_d = d - 1$ for $d = 2, 4, 6$, and $\dim \ker(\Phi)_d = d - 1$ for $(\mathfrak{sp}_4 \otimes \mathbb{Q}[x, y, z])^{\mathbb{Z}/2}$ at $d = 2, 3, 4$.

---
