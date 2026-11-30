# An integral obstruction for the Dumas–Pernet–Sedoglavic rank-48 orbit

The published 48-term scheme for multiplying two 4×4 matrices has no integral representative in its de Groote isotropy orbit. After any common isotropy, at most 32 of its 48 published summands can occur unchanged in a decomposition whose individual summands have integral coefficients. The same bound holds over the ring of rational numbers with odd denominator and over the 2-adic integers.

## Proof

Write a summand as $U_i\otimes V_i\otimes Z_i$, where $U_i$ and $V_i$ are the input coefficient matrices and $Z_i=W_i^{\mathsf T}$ is the transpose of the output coefficient matrix. The target tensor is then $\sum_{a,b,c} E_{ab}\otimes E_{bc}\otimes E_{ca}$. Set $X_i=U_iV_iZ_i$.

The change of basis determined by invertible $A,B,C$ sends $U_i,V_i,Z_i$ to $A U_i B^{-1}, B V_i C^{-1}, C Z_i A^{-1}$, respectively. This sends every $X_i$ to $A X_i A^{-1}$. For any pair $i,j$, the simultaneous conjugation preserves

$$
F_{ij}=\operatorname{tr}(X_iX_j).
$$

The three scalar rescalings of a term have product one whenever they preserve the rank-one summand, so $F_{ij}$ is independent of the factorization of either summand. Its indexed expansion is

$$
\sum_{a,b,c,d,e,f} (U_i)_{ab}(V_i)_{bc}(Z_i)_{cd}
                   (U_j)_{de}(V_j)_{ef}(Z_j)_{fa}.
$$

Each summand in this expansion is an entry of the $i$-th rank-one tensor times an entry of the $j$-th rank-one tensor. Therefore $F_{ij}$ is integral whenever both tensors have integral entries, even if their factors are presented with rational coefficients.

For square matrix multiplication, cyclic factor permutation and $(U,V,Z)\mapsto(U^{\mathsf T}, Z^{\mathsf T}, V^{\mathsf T})$ generate the discrete symmetries. These are coordinate permutations. The de Groote group writes an isotropy as a common change of basis followed by a discrete symmetry. Undo the discrete symmetry first. Its inverse takes integral tensors to integral tensors and leaves the common change of basis, where $F_{ij}$ is invariant. Term permutations relabel the indices. [Dumas, Pernet and Sedoglavic, §2.2, Theorem 2.1](https://arxiv.org/html/2506.13242v7#S2.SS2)

For the pinned published coefficients, each of the following 16 pairs has $F_{ij}=1/2$. Indices are one-based.

| Pair | Pair | Pair | Pair |
|---|---|---|---|
| (1, 12) | (2, 15) | (3, 4) | (5, 19) |
| (6, 9) | (7, 17) | (8, 25) | (10, 34) |
| (11, 28) | (13, 40) | (14, 38) | (16, 35) |
| (21, 44) | (22, 24) | (26, 32) | (27, 48) |

Because $1/2$ is outside each of the coefficient rings in the statement, at least one term from each disjoint pair must be omitted in any decomposition over one of those rings. At least 16 terms must be discarded or changed after any common isotropy, even if arbitrary replacements are allowed. Integral rank-48 schemes with at most 32 terms in common with the transformed published scheme remain open.

## Sharpness within the orbit

The later canonical representative attains 32 integral terms. One can obtain it from the original coefficients by the cyclic shift $(U,V,Z)\mapsto(V,Z,U)$ followed by the common change of basis given by

$$
A=\begin{pmatrix}0&0&0&2\\0&-2&0&0\\1&1&1&-1\\1&1&-1&1\end{pmatrix},\quad
B=\begin{pmatrix}0&1&1&0\\0&-1&-1&-1\\-1&0&1&1\\-1&0&0&1\end{pmatrix},\quad
C=\begin{pmatrix}1&1&0&0\\0&-1&0&1\\0&0&-1&-1\\1&0&1&0\end{pmatrix}.
$$

The checker tests these matrices for invertibility, compares all 48 transformed summands up to the rescalings of their factors, and checks every entry of each of the 48 canonical summands for integrality. The maximum number of integral summands obtainable by a single isotropy is therefore exactly 32. [Canonical representative, §2.2](https://arxiv.org/html/2609.12027v2#S2.SS2)

## Reproduction

From this artifact directory, run `python check.py`. The checker verifies the 16 disjoint half-integral traces from the included certificate. Each row in `trace-witnesses.json` stores the 16 entries of $4X_i$ in row-major order.

To reproduce the certificate from the original coefficients, run the following from this artifact directory. The checker compares all 32 witness matrices to the pinned source and independently checks all 4,096 coefficients of the rank-48 identity. It uses exact rational arithmetic and the Python standard library.

~~~sh
source_dir="$(mktemp -d)"
revision=a539243938203fd1d2104a820930e8902df4aad7
for mode in L R P; do
  for variant in rational canonical; do
    filename="4x4x4_48_${variant}_$mode.sms"
    curl --fail --silent --show-error --location \
      "https://raw.githubusercontent.com/jgdumas/plinopt/$revision/data/$filename" \
      --output "$source_dir/$filename" || exit 1
  done
done
python check.py --source-dir "$source_dir" --canonical-dir "$source_dir" \
  --payload "$source_dir/decomposition.json"
~~~

Run `python verifiers/cs-0001-matmul-rank/verify.py "$source_dir/decomposition.json"` from the Unsolved Science repository root for the separate verifier. Each row of L and R and each column of P represents one term's input and output coefficients, respectively, flattened in row-major order. [Pinned PLinOpt data](https://github.com/jgdumas/plinopt/tree/a539243938203fd1d2104a820930e8902df4aad7/data) · [Publication, §5 and Appendix A](https://arxiv.org/html/2506.13242v7)

The original AlphaEvolve rank-48 scheme and the later accuracy and operation-count variants are reported in the same de Groote orbit, so the obstruction applies to those variants as well. Agarwal's local-rank result concerns shortening the 48-term Li–Wang–Hu decomposition $D(2)$ over the complex numbers. The trace obstruction concerns integrality and applies even if replacement terms keep or increase the rank. [Numerical-accuracy variant](https://arxiv.org/html/2603.18699v3) · [Operation-count variants](https://arxiv.org/html/2609.12027v2) · [Agarwal](https://arxiv.org/abs/2609.13596)
