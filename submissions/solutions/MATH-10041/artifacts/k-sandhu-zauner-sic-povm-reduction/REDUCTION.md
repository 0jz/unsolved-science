# MATH-10041 Reduction: Gerzon Bound, Welch 2-Design Equivalence, Weyl–Heisenberg Reduction, and Low-Dimensional SIC-POVMs

**Problem:** `MATH-10041` — *Zauner's conjecture* (G. Zauner, 1999; J. M. Renes, R. Blume-Kohout, A. J. Scott, C. M. Caves, *J. Math. Phys.* 45:2171–2180, 2004, `arXiv:quant-ph/0310075`, DOI `10.1063/1.1737053`).  
**Contribution type:** `reduction` (formalized in standalone Lean 4.36.0 + Mathlib `v4.36.0` with zero `sorry`, `admit`, `axiom`, or `native_decide`; standard axioms only).  
**Lean proof artifact:** [`ZaunerSICReduction.lean`](./ZaunerSICReduction.lean)

---

## 1. Formalized Results in Lean 4.36.0 (`namespace ZaunerSIC`)

1. **Gerzon's Upper Bound (`finrank_hermitianSubmodule`, `gerzon_bound`):**
   - Exhibits an explicit $\mathbb{R}$-linear isomorphism $\mathrm{Herm}_d(\mathbb{C}) \simeq_{\mathbb{R}} \mathbb{R}^d \times \mathbb{C}^{d(d-1)/2}$ (`hermitianEquiv`), proving $\dim_{\mathbb{R}} \mathrm{Herm}_d(\mathbb{C}) = d^2$.
   - For any $m$ equiangular unit vectors $\{|v_i\rangle\}$ in $\mathbb{C}^d$ with $|\langle v_i | v_j \rangle|^2 = c \in [0, 1)$, proves linear independence of the rank-1 projectors $\{|v_i\rangle\langle v_i|\}$ via exact Gram quadratic positivity $(1-c)\sum r_i^2 + c(\sum r_i)^2 = 0$, establishing $m \le d^2$.

2. **First and Second Welch Bounds & Exact 2-Design Equivalence (`welch_first_bound`, `welch_second_bound`, `sic_max_overlap_lower_bound`, `sic_iff_welch_second_equality`):**
   - Proves for every $m$ unit vectors in $\mathbb{C}^d$ ($d \ge 1$):
     $$\sum_{i,j=1}^m |\langle v_i | v_j \rangle|^2 \ge \frac{m^2}{d}, \qquad \sum_{i,j=1}^m |\langle v_i | v_j \rangle|^4 \ge \frac{2m^2}{d(d+1)},$$
     using the explicit symmetric subspace projector $\Pi_{\mathrm{sym}}$ (`symProj`) on $\mathbb{C}^d \otimes \mathbb{C}^d$.
   - Deduces for $m = d^2$ ($d \ge 2$) that $\max_{i \neq j} |\langle v_i | v_j \rangle|^2 \ge \frac{1}{d+1}$, and proves the exact characterization:
     $$\operatorname{IsSIC}(v) \iff \sum_{i,j=1}^{d^2} |\langle v_i | v_j \rangle|^4 = \frac{2d^3}{d+1}.$$

3. **Weyl–Heisenberg Covariance Reduction (`overlapSq_whVec`, `wh_orbit_isSIC_iff_fiducial`):**
   - Reduces the $d^4$ pairwise overlap conditions of a Weyl–Heisenberg orbit `whOrbit ψ` ($X^a Z^b |\psi\rangle$) to the $d^2 - 1$ fiducial overlap equations $|\langle \psi | X^a Z^b \psi \rangle|^2 = \frac{1}{d+1}$ for $(a, b) \neq (0, 0)$.

4. **Exact Low-Dimensional Witnesses (`sic_dim1`, `sic_dim2`, `sic_dim3`):**
   - Formally constructs and verifies exact Weyl–Heisenberg fiducial SIC-POVMs in $d = 1$ (`fun _ => 1`), $d = 2$ (tetrahedral fiducial `fiducial2`), and $d = 3$ (Hesse fiducial `fiducial3`).
