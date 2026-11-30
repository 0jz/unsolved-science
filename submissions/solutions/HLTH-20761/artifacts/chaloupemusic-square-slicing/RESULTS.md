# HLTH-20761: the slicing conjecture holds for the square (certified)

**Context.** Bressan, "Results and open questions on the boundary control of moving sets" (arXiv 2502.06050, the
source of HLTH-20761), §7, asks for the optimal slicing / minimum-time eradication strategy on domains where Dido's
condition fails, polygons in particular. Its closing remark adds that "it remains an open problem to understand the
optimal slicing" of such sets. The follow-up arXiv 2609.36149 (Thm 1.1) states that its sufficient condition "does
not apply to any polygon". The companion arXiv 2609.36133 states:

> **Conjecture 5.1 (slicing conjecture).** Among all bounded open sets G ⊂ R² with unit area, the disc has the
> maximum slicing cost. More precisely, calling V(G) the minimum slicing cost of the set G and V(D) the minimum
> slicing cost of a disc D with unit area, we conjecture that V(G) ≤ V(D) = (2/(3√π))(1 + log 4),
> where equality is achieved if and only if G is a disc.

V(D) = 0.897548281215… is proved there, in the Appendix, through the Dido-type sufficient condition. The conjecture
itself is proved only for ellipses (Prop. 5.1) and triangles (Prop. 5.2).

**Result.** For the unit square Q, V(Q) ≤ 0.868542787 < V(D) = 0.897548281. So Conjecture 5.1 holds for every
square, because V scales as area^{3/2} on both sides.
- This is one instance of the conjecture, not the conjecture.
- It does not compute V(Q). The slicing below costs about 0.8178, and no lower bound on V(Q) is claimed.

We found no prior proof in arXiv 2502.06050, 2609.36149 or 2609.36133. Say "no prior proof found", not "first".

## Definitions used (2609.36149 eq. 1.1-1.3; 2609.36133 Def. 1.3)
- A slicing of V is a map t ↦ Ω(t) ⊆ V, t ∈ [0, |V|], that is nested and has |Ω(t)| = t.
- Its cost is J(Ω) = ∫ H¹(∂Ω(t) ∩ V) dt. Only the boundary inside V counts.
- V(G) is the infimum of J over slicings of G, so any admissible slicing gives V(G) ≤ J.

## The slicing
`chain3.json` holds 12 exact rational knots g_k(x,y) = a(x²+y²) + b₁x + b₂y + e. These are generalised circles:
a > 0 is a disc, a = 0 a half-plane, a < 0 the complement of a disc.
- On piece k, Ω(τ) = {(1−τ)g_k + τg_{k+1} < 0} ∩ [0,1]², for τ ∈ [0,1].
- The slicing opens with corner arcs at (0,0), passes through large flat arcs centred outside the square, and closes
  with complements of discs centred near (1,1).
- The family was found by simulated annealing on a pixel ordering, followed by circle fits to its level curves.

**Admissibility** (`adm_exact.py`, exact rationals):
- Knot 0 is x² + y², so Ω starts empty.
- For every k, max over the closed square of g_{k+1} − g_k is ≤ 0. This is computed exactly from the separable 1-D
  quadratic maxima. Piece 7 reaches exactly 0 (a tangency), so the slices are still nested.
- Along each piece, g_τ is pointwise non-increasing in τ, so the slicing is nested.
- Knots 9 to 11 are negative on the whole closed square, so the area reaches 1 inside piece 8.
- Area is continuous and non-decreasing, so t = A(τ) gives |Ω(t)| = t. Flat stretches contribute 0.

## Certificate (`cert.py`, `run_all.py`; python-flint ball arithmetic, 200 bits)
- **Bound.** J ≤ Σ over τ-subintervals of sup L · ΔA.
- **L.** L is the length of the zero set inside the open square. It is enclosed by certified case analysis: which
  sides the circle crosses, the order of the arcs, and whether each arc lies inside. Near-coincident breakpoints get a
  rigorous sliver bound. The fallback L ≤ 4 is used only on undecidable sub-intervals; there are a handful of length
  ~1e-9 on most pieces, and 3% of piece 6, which was run coarse.
- **Per-piece upper bounds.**

  | Piece | Bound |
  |---|---|
  | 0 | 0.0014583 |
  | 1 | 0.0058618 |
  | 2 | 0.0431721 |
  | 3 | 0.0565821 |
  | 4 | 0.0797348 |
  | 5 | 0.2171639 |
  | 6 | 0.1650755 (coarse) |
  | 7 | 0.1787479 |
  | 8 | 0.1207465 |
  | 9 | ~9e-57 |
  | 10 | 0 |
  | **Total** | **0.868542787 < 0.897548281** |

- **Reproduce.** `pip install python-flint==0.6.0 mpmath`, then `python3 -B run_all.py chain3.json`, which takes about
  100 s and prints the total and `J < V(D): True`.

## Independent checks (by a separate contradicter, re-run by the orchestrator)
- `adm_exact.py`: the admissibility above, in exact rationals.
- `value_mpmath.py chain3.json 2000`: an independent evaluator written without the certifier's code. It computes
  J = ∫ L(τ)A′(τ) dτ in 40-digit mpmath, with A′ by the coarea formula. Result: J ≈ 0.81777.
  - Each certified piece lies 0.3-0.5% above it. Piece 6 lies further above, because it was run coarse.
  - A separate raster evaluation gives 0.81780.
- **Certifier spot checks.**
  - In 2,700 random exact τ, the ball enclosure of L contains the 40-digit value every time.
  - A non-nested mutant chain is rejected.
  - A nested mutant gives a larger, still sound bound.

## Side results on the square, weaker
- **Corner quarter-disc slicing:** J = (4/3)(√2 − 1 + ∫_0^{π/4} ln(sec φ + tan φ) dφ) = 0.98717766095…
  - Certified by Arb ball integration.
  - Independently checked to 12 digits by the orchestrator, both by the direct integral and by the closed form.
  - It already beats straight strips (J = 1).
- **Discs centred on a side with |c′| ≤ 1:** J ≤ 0.9435160400, certified by the same agent. It was not independently
  replayed, so it is not claimed here.
