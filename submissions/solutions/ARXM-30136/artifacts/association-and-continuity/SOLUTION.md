# ARXM-30136 — Seminormed fuzzy integral homogeneity

Hutník’s Problem 9.3 in §9 of [Mesiar and Stupňanová](https://library.utia.cas.cz/separaty/2019/E/mesiar-0506948.pdf) uses the integral

$$I_S(m,f)=\sup_{t\in[0,1]} S(t,m(\{x:f(x)\ge t\})).$$

A semicopula S is a coordinatewise nondecreasing operation on [0,1] with two-sided unit 1. Consequently, 0 is absorbing. The problem asks which S satisfy

$$I_S(m,S(a,f))=S(a,I_S(m,f))$$

for every nonempty measurable space, every monotone capacity m with m(∅)=0 and m(X)=1, every measurable f from X to [0,1], and every a in [0,1]. Here S(a,f) means pointwise application.

**Answer.** Exactly the associative semicopulas whose sections g(t)=S(a,t) are continuous for every a. Boczek and Kałuszka identify these conditions in [Theorem 2.1 of their preprint](https://arxiv.org/abs/1503.01437) and establish sufficiency under an additional interval condition in Theorem 2.2. Their [journal article](https://doi.org/10.1016/j.ins.2015.08.010) appeared in *Information Sciences* 327 (2016), 327–331. The original problem specifies closed upper cuts, while the preprint prints a strict cut in its opening definition. The proof below uses closed upper cuts throughout.

## Necessity

On a two-point space with the full power set, assign one singleton capacity c, the other capacity 0, and the whole space capacity 1. A function f of height b on the first point and zero on the other has integral S(b,c). At threshold zero the contribution is zero, at positive thresholds at most b it is S(t,c), and beyond b it is zero. This also gives the formula at b=0. Applying the identity to f and its transform, of height S(a,b), gives S(S(a,b),c)=S(a,S(b,c)) for arbitrary a,b,c.

On any nonempty full power-set space, the capacity taking value 1 on every nonempty set gives integral sup f(X). Each nonempty cut contributes its threshold, which is bounded by some value of f, and every value of f is itself such a threshold. The capacity taking value 1 only on X gives integral inf f(X), since the contributing cuts are precisely those at lower bounds of f(X). Applying the identity to these capacities shows that g preserves suprema and infima of all nonempty subsets of [0,1], by choosing X to be the subset and f the inclusion. Use [0,b) for b>0 and (b,1] for b<1. By monotonicity the corresponding image extrema are the one-sided limits at b, so g is continuous, including at both endpoints.

## Sufficiency

Fix arbitrary admissible X, m, f, and a. Let g(t)=S(a,t), Aₜ={f≥t}, and Bᵤ={g∘f≥u}. The transform is measurable by continuity. Also g preserves the supremum of each nonempty E⊆[0,1], by applying continuity to a sequence of elements of E approaching its supremum and using monotonicity.

For u>g(1), the cut Bᵤ is empty and contributes zero. For 0≤u≤g(1), continuity, g(0)=0, and the intermediate value theorem give a nonempty compact preimage of u. Let t be its minimum. Then g(v)≥u precisely when v≥t. Indeed, v<t implies g(v)≤u by monotonicity and excludes equality by minimality. Thus Bᵤ=Aₜ and associativity gives

$$S(u,m(B_u))=S(g(t),m(A_t))=g(S(t,m(A_t)))\le g(I_S(m,f)).$$

Taking the supremum over u proves one inequality. For every t, monotonicity gives Aₜ⊆B at threshold g(t), so

$$g(S(t,m(A_t)))=S(g(t),m(A_t))\le S(g(t),m(B_{g(t)}))\le I_S(m,g\circ f).$$

Taking the supremum over t and using preservation of suprema proves the reverse inequality.

## The conjectured list

The Łukasiewicz operation L(x,y)=max(0,x+y−1) is coordinatewise nondecreasing with unit 1 and continuous sections. Both associations simplify to max(0,x+y+z−2), since x,z≤1. It thus satisfies the identity on every admissible space. At x=y=1/2 its value is 0, compared with 1/2 for minimum and 1/4 for product. This example is already in Boczek and Kałuszka.

## Map from proof to exact verifier

Install `z3-solver==5.4.1.0` and run `python3.12 verify_homogeneity.py`. Each check refutes the negation of a symbolic implication in quantifier-free linear real arithmetic with uninterpreted functions. The free real variables range over all values satisfying the stated hypotheses. The solver uses exact arithmetic.

| Written proof | Symbolic checks |
| --- | --- |
| Least preimage and the two homogeneity bounds | Cut equivalence for arbitrary v, and integrand inequalities for arbitrary thresholds |
| Two-point capacity | Upper bound and attainment at the original and transformed heights, followed by the associativity identity |
| Two extremal capacities | Threshold bounds and inequalities from the cuts at function values and at the infimum |
| Łukasiewicz example | Unit, range, coordinatewise monotonicity, associativity on the whole unit cube, and exact comparison at one half |

The written proof justifies the symbolic hypotheses, supremum and infimum arguments, continuity, and measurable cuts. The verifier checks their scalar order and algebra consequences. It uses no finite sampling.
