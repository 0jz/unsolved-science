# Formal Reduction of Problems 1 & 2 (`IKEA2d`) in `ARXM-30028`

**Primary Source:** Oleg Karpenkov, *Open problems in geometry of continued fractions* (`arXiv:1712.01450v1`, Dec 2017), Section 1.3 (Problems 1 and 2 / `\label{IKEA2d}`).

**Formal Artifact:** [IntegerGeometryReduction.lean](./IntegerGeometryReduction.lean) (Lean 4.36.0 + Mathlib v4.36.0, 100 declarations, zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

## Summary of Formally Proved Results

1. **Lattice Invariants (`il_aff_invariant`, `iS_aff_invariant`):**
   Formalizes the action of $\mathrm{Aff}_2(\mathbb{Z}) = \mathrm{GL}_2(\mathbb{Z}) \ltimes \mathbb{Z}^2$ on $\mathbb{Z}^2$ and proves invariance of integer length $\mathrm{il}(AB) = \gcd(B_x - A_x, B_y - A_y)$ and integer area $\mathrm{iS}(\triangle ABC) = |\det(B-A, C-A)|$.
2. **Karpenkov's Integer Sine Rule (`iS_eq_il_mul_il_mul_isin`, `integer_sine_rule`):**
   Proves $\mathrm{iS}(\triangle ABC) = \mathrm{il}(AB) \cdot \mathrm{il}(AC) \cdot \mathrm{isin}(\angle BAC)$ and $\mathrm{il}(AC)\,\mathrm{isin}(\angle BAC) = \mathrm{il}(BC)\,\mathrm{isin}(\angle CBA)$ for all non-degenerate integer triangles.
3. **Problem 1 (Integer Cosine Rule) — Exact Oriented Formula & Unoriented Barrier:**
   - `oriented_third_side_gcd` & `canonical_triangle_invariants`: In canonical $\mathrm{Aff}_2(\mathbb{Z})$ coordinates $C=(0,0)$, $A=(b,0)$, $B=(au, av)$ with $\gcd(u,v)=1$, $a,b,v>0$, the third side satisfies the exact reduction $\mathrm{il}(AB) = \gcd(au - b, av)$, invariant under every $\mathrm{SL}_2(\mathbb{Z})$ shear $T_k = \begin{pmatrix} 1 & k \\ 0 & 1 \end{pmatrix}$ (`shear_preserves_all_triangle_invariants`).
   - `unoriented_cosine_rule_impossibility`: Exhibits two explicit triangles $T_1 = ((0,0),(2,0),(2,7))$ and $T_2 = ((0,0),(2,0),(4,7))$ with identical side lengths $\mathrm{il}(CA)=2$, $\mathrm{il}(CB)=1$, identical integer sine $\mathrm{isin}(\angle ACB)=7$, and $\mathrm{GL}_2(\mathbb{Z})$-congruent unoriented angles at $C$ (via $M = \begin{pmatrix} 4 & -1 \\ 7 & -2 \end{pmatrix}$ with $\det M = -1$ swapping the two rays of $T_1$ onto $T_2$), yet $\mathrm{il}(A B_1) = 7 \neq 1 = \mathrm{il}(A B_2)$. Thus no unoriented Euclidean-style cosine rule $f(a,b,\angle C)=c$ can exist in $\mathrm{Aff}_2(\mathbb{Z})$-geometry.
4. **Problem 2 (`IKEA2d`, $n \ge 4$) — Polygon Closure Reduction & Half-Plane Obstruction:**
   - `ikea_closure_iff`: Reduces realization of a closed integer $n$-gon with prescribed primitive directions $u : \mathrm{Fin}\,n \to \mathbb{Z}^2$ and positive integer lengths $\ell : \mathrm{Fin}\,n \to \mathbb{N}$ to the homogeneous linear system $\sum_{i=0}^{n-1} \ell_i u_i = (0,0)$.
   - `ikea_half_plane_obstruction`: Proves that whenever all $u_i$ lie in a strict open half-plane $\{v \mid w \cdot v > 0\}$, no positive integer lengths close the $n$-gon.
