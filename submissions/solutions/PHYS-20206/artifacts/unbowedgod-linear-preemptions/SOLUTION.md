# Linearly many preemptions are necessary for P2 | pmtn, in-tree, r_j, p_j = 1 | ΣC_j

**PHYS-20206.** B. Chen, E. Coffman, D. Dereniowski, W. Kubiak, *Normal-form preemption sequences
for an open problem in scheduling theory*, Journal of Scheduling 19 (2016) 701–728,
[doi:10.1007/s10951-015-0446-9](https://doi.org/10.1007/s10951-015-0446-9) (open access).

**Type: reduction (partial result).** The paper's main open question (the complexity of the
problem), its conjecture that normal optimal schedules can fail for arbitrary precedence
constraints (p. 702), and its A-free question (Sect. 5, p. 712) are **not** answered here.

## What the source says

Abstract: "we show that the number of preemptions necessary for optimality need not exceed 2n − 1;
that the number must be of order Ω(log n) for some instances".

Pages 702–703: "Thus, 2n − 1 is an upper bound on the number of preemptions necessary for
optimality." and "We also prove that there exists a sequence of problem instances indexed by n for
which the number of preemptions in the corresponding optimal schedules is Ω(log n). Thus, a tight
upper bound on the number of preemptions required for optimality must be at least logarithmic in
n."

So the paper leaves a gap between Ω(log n) and 2n − 1 for the number of necessary preemptions.

## Result

For every k there is an in-tree instance with exactly n = 4k jobs that has an optimal schedule, in
which every optimal schedule has at least k = n/4 preemptions, and some optimal schedule has
exactly k. If the paper's upper bound 2n − 1 holds (its proof was not checked or formalized here),
the number of necessary preemptions grows linearly in n. `not_logarithmic` states the separation from the paper's lower
bound: for every constant C some instance with n jobs needs more than C log₂ n preemptions.

```lean
theorem linear_preemptions_necessary (k : ℕ) :
    ∃ I : Instance (Fin k × Fin 4),
      Fintype.card (Fin k × Fin 4) = 4 * k ∧ I.InTree ∧
      (∃ S : Schedule I, S.Optimal ∧ S.preemptions = k) ∧
      ∀ S : Schedule I, S.Optimal → k ≤ S.preemptions
```

## Proof

The instance is k copies of the paper's job set A_0, copy b released at time r = 3b: jobs
x, y, z, w with x, y, z ≺ w. (The paper releases w at r + 1; it cannot start earlier anyway.)

1. In any feasible schedule let c₁ ≤ c₂ ≤ c₃ be the completion times of x, y, z. Two machines do at
   most 2(c₂ − r) units of work by c₂, so the last job has at least 3 − 2(c₂ − r) units left and
   c₂ + c₃ ≥ 2r + 3. With c₁ ≥ r + 1, c₃ ≥ r + 3/2 and C_w ≥ c₃ + 1 the copy costs at least
   4r + 13/2.
2. If x, y, z are all uninterrupted, each occupies a full unit interval. If c₃ < r + 2, all three
   would run throughout (c₃ − 1, c₁), which two machines cannot do. So c₃ ≥ r + 2 and the copy costs
   at least 4r + 7.
3. The wrap-around schedule attains 4r + 13/2 for all copies at once, with one preemption each.
   Hence it is optimal, and every optimal schedule attains 4r + 13/2 on each copy, so by (2) it
   preempts a job of each copy.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Instance`: natural release dates, precedence arcs | Sect. 4.1: UET jobs, integer release dates, a ≺ b |
| `InTree`: acyclic, at most one successor | Sect. 4.1: "for each job a there exists at most one job b such that a ≺ b" |
| `Schedule`: finite list of pieces (machine, start, end), total length 1, no overlap on a machine or within a job, release dates, precedence | feasible preemptive schedule on two processors |
| `completion`: end of the last piece | C(P, a) |
| `cost`, `Optimal`: minimum ΣC_j over all feasible schedules | Sect. 4.1, "optimal" |
| `gaps`, `jobPreemptions`, `preemptions`: pairs of consecutive pieces of a job with a positive idle gap | preemptions |

A change of machine without a gap is not counted as a preemption. This is the smaller count, so the
lower bound also holds if such changes are counted. Piece endpoints are arbitrary reals.

Non-vacuity: the instances are explicit, `witness k` is an explicit feasible schedule,
`witness_optimal` proves it optimal and `witness_preemptions` counts exactly k. The theorem has no
hypotheses. `check_block.py` confirms the constants for one copy by exhaustive search on the 1/K
grid, K = 1, 2, 3, 4 (even K: optimum 13/2 with one preemption, 7 without preemption).

## Prior art and searches (2026-11-30)

- The four-job gadget and its preemption are the paper's own (A_0, Sect. 3). The new step is
  elementary: many separate copies instead of one long chain.
- The paper's Theorem 1 states that a **single** job may need Ω(log n) preemptions. That statement is
  neither improved nor contradicted here.
- Works found that cite the source: Prot and Bellenguez-Morineau (arXiv:1510.04833, a survey) and
  Wang and Bellenguez-Morineau (doi:10.1007/s10951-021-00702-w). The survey's full text was
  searched. For the second paper only extracted passages were available, and those cite the source
  as background.
- Searches: the OpenAlex and Semantic Scholar citation lists of the DOI; OpenAlex queries "number of
  preemptions necessary optimal preemptive schedule lower bound in-tree unit jobs", "minimum number
  of preemptions optimal schedule total completion time two machines" and "preemption redundancy
  unit processing time jobs"; Crossref and web queries on related terms. No earlier linear lower
  bound was found. Because the argument is short, it may well be known informally.

## Check

```text
python tools/lean_check.py submissions/solutions/PHYS-20206/artifacts/unbowedgod-linear-preemptions/LinearPreemptions.lean
python submissions/solutions/PHYS-20206/artifacts/unbowedgod-linear-preemptions/check_block.py
```
