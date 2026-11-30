# Interval gaps in the j-primitive degrees of nonnegative tensors

**Problem.** Yuan, He and You (*Further results and some open problems on the primitive
degree of nonnegative tensors*, Linear Algebra Appl. 484 (2015) 1–12; arXiv:1408.3457)
ask in Question 4.2:

> Let A be a nonnegative primitive tensor of order m and dimension n. Does there exist
> two positive integers a < b such that {γ₁(A), …, γₙ(A)} = [a,b]?

Here γⱼ is the *j-primitive degree*: the least k such that Sₖ(A,j) = [n], where
S₁(A,j) = {u : aᵤⱼ…ⱼ > 0} and Sₖ₊₁(A,j) = {u : ∃ i₂,…,i_m ∈ Sₖ(A,j), aᵤᵢ₂…ᵢ_m > 0}.
The paper proves that its model tensors A_k realise full intervals [k+1, k+n] and asks
whether *every* primitive tensor does.

**Answer.** No. The property depends only on the dimension:

* **n ≤ 3:** every primitive tensor has an integer-interval degree set.
* **n ≥ 4:** there are primitive tensors whose degree set is not an interval.

## The witness (order 3, dimension 4)

Take the tensor with exactly seven nonzero entries

```
a[1][2][2] = a[2][1][1] = a[2][4][4] = a[3][3][3]
           = a[3][4][1] = a[4][2][2] = a[4][3][3] = 1
```

(1-based indices; all other entries zero). Its j-primitive degrees are

```
(γ₁, γ₂, γ₃, γ₄) = (6, 5, 3, 6),
```

so the degree set is **{3, 5, 6}**, not an interval, while the tensor is primitive:
the exact integer matrix

```
M(A^6) = [[1681,       1,   25, 1681],
          [   1, 7328645, 1781,    1],
          [ 441, 3761563,  971,  441],
          [2122,  194482,  146, 2122]]
```

is strictly positive. The degrees are computed twice — from the Sₖ recurrence and from
the paper's Definition 2.2 (the recursion M(A^{k+1})ᵤⱼ = Σ aᵤᵢ₂ᵢ₃ M(A^k)ᵢ₂ⱼ M(A^k)ᵢ₃ⱼ,
in exact integer arithmetic) — and agree.

Seven nonzeros is minimal in dimension 4: all 83,278,000 zero patterns with at most six
nonzero entries were enumerated and none has a gap (`min6.c`).

## All dimensions n ≥ 4

Duplicating a coordinate preserves the degree set. If A′ is obtained from A by making
vertex n a twin of vertex c (a′[u][i][j] = a[π(u)][π(i)][π(j)] with π(n) = c and π(k) = k
for k < n), then Sₖ(A′,j) = π⁻¹(Sₖ(A,π(j))) by induction, hence γⱼ(A′) = γ_{π(j)}(A) and
γₙ(A′) = γ_c(A). The degree set is unchanged, so the witness propagates to every n ≥ 4
(checked for n = 5, 6, 7, 8).

## Dimension 3

All 2²⁷ = 134,217,728 order-3 dimension-3 zero patterns were enumerated (`enum3.c`,
2.0 s): 47,792,128 are primitive and **none** has a non-interval degree set. Since γ
and primitivity depend only on the zero pattern, this covers every nonnegative 3×3×3
tensor. (For n ≤ 2 the degree set has at most two elements.)

## Extremal data

The same sweep determines

* **r(3,3) = 4**, where r(m,n) is the largest j-primitive degree attained by a
  non-primitive but j-primitive tensor. The paper's bounds for n = 3 are 3 ≤ r(3,3) ≤ 7,
  so this pins the value. A witness is a[1][1][2] = a[1][3][3] = a[2][3][3] = a[3][1][1] = 1,
  with (γ₁,γ₂,γ₃) = (4, ·, 3) and S₁(A,2) empty.
* **R₁(3,3) = {1,2,3,4}**: no gaps in this case (Question 4.14).

## Scope

This settles Question 4.2 completely. Questions 4.1 (characterisation of
γ = (n−1)²+1), Conjecture 4.5, the general formula for r(m,n) (Question 4.13),
Question 4.14 beyond (m,n) = (3,3), and Question 4.18 on strong primitivity remain open.

One quantifier caveat: the paper writes a < b, but the all-ones tensor has γⱼ = 1 for
every j, so {γ} = {1} = [1,1] and the literal a < b reading fails trivially in every
dimension. The witness above refutes the intended a ≤ b reading too, which is the
substantive statement.

## Reproduction

```
python3 verify.py --exhaustive    # fast sections plus both C sweeps
```
