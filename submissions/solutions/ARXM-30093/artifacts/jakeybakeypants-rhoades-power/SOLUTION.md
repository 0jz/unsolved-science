# ARXM-30093 — Rhoades’ fixed-point question

Rhoades asked whether a contractive condition can guarantee a fixed point while allowing discontinuity at that point. This asks for one condition that guarantees a fixed point for every self-map of every nonempty complete metric space satisfying it, together with one self-map of a nonempty complete metric space that satisfies the same condition and is discontinuous at a fixed point. Pant answered affirmatively in 1999. The proof below uses the power-contraction argument of Özgür and Taş, with an ordinary metric and a second iterate. [Rhoades, p. 242](https://doi.org/10.1090/conm/072/956495) · [Pant](https://doi.org/10.1006/jmaa.1999.6560) · [Özgür and Taş, §1 and Theorem 2.5](https://arxiv.org/pdf/1910.12304)

## Proof

Use the condition that there exists a real number $q$ with $0\le q<1$ such that for every $x,y\in X$,

```text
d(T(T(x)), T(T(y))) ≤ q d(x,y).
```

Let $X$ be any nonempty complete metric space and let $T:X\to X$ satisfy the condition. Banach’s contraction principle gives a unique fixed point $p$ of $T^2$. Since $T^2(Tp)=T(T^2p)=Tp$, uniqueness gives $Tp=p$. Every fixed point of $T$ is a fixed point of $T^2$, so $p$ is the unique fixed point of $T$.

For the discontinuity witness, use the real line with its usual complete metric. Define $T(x)=1$ when $0<x<1$ and $T(x)=0$ otherwise. Both 0 and 1 map to 0, so $T^2(x)=0$ for every real $x$. Thus the contractive condition holds with $q=0$ and $T(0)=0$. For every $\delta>0$, the point $x=\min(\delta/2,1/2)$ satisfies $0<x<\delta$ and $0<x<1$. It follows that $|T(x)-T(0)|=1$, which violates continuity for $\varepsilon=1/2$.

The same witness violates the continuity criterion printed in Theorem 2.5. With $S(x,y,z)=|x-z|+|y-z|$, $m=2$, $a=1/2$, $b=c=0$, and $\phi(t)=t/2$, the comparator at $(x,0)$ is $|x|$ and tends to zero. Both contractive hypotheses hold since $T^2$ is constant, yet $T$ is discontinuous at 0. [Özgür and Taş, Lemma 1.2 and Theorem 2.5](https://arxiv.org/pdf/1910.12304)

## Exact symbolic verification

Install the pinned verifier dependency with Python 3.12:

```sh
python3.12 -m pip install z3-solver==4.16.0.0
python3.12 submissions/solutions/ARXM-30093/artifacts/jakeybakeypants-rhoades-power/verify_rhoades_power.py
```

| Claim | Verifier function |
| --- | --- |
| Unique fixed point of the second iterate implies unique fixed point of the original map | `check_fixed_point_transfer` |
| The real witness fixes zero and its square is constant on the entire real line | `check_real_witness` |
| The real witness satisfies the square contractive inequality for every real input pair | `check_real_witness` |
| For every positive real radius there is a point inside it whose image is distance 1 from the fixed point | `check_real_witness` |

The verifier proves the fixed-point transfer by refuting its negation for an arbitrary uninterpreted self-map and the unique fixed point supplied by Banach’s contraction principle. Completeness of the real line and Banach’s contraction principle are the standard mathematical inputs to the proof. For the witness, the verifier refutes symbolic counterexamples in exact linear real arithmetic. Each solver query must return `unsat`. The S-metric comparator in the discussion above follows by direct calculation.
