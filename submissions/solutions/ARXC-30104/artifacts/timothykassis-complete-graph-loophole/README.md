# ARXC-30104 §3.B.4: the literal question is answered by complete graphs (spec loophole, Lean-checked)

Survey (arXiv:2202.10663), §3.B.4: "Do there exist infinitely many strongly regular geodetic graphs, or any strongly
regular geodetic graphs that are not Moore graphs?" The survey defines a graph as strongly regular if it is k-regular and
there exist λ, μ such that adjacent pairs have λ common neighbours and non-adjacent pairs μ — with no exclusion of
complete graphs.

`CompleteGraphLoophole.lean` (Lean 4 + Mathlib, `tools/lean_check.py` PASS, 6 declarations, standard axioms only) proves:
* `complete_geodetic`: every complete graph is geodetic (unique shortest path between distinct vertices);
* `strongly_regular_geodetic_family`: K_{n+4} satisfies Mathlib's `IsSRGWith (n+4) (n+3) (n+2) 0` and is geodetic;
* `infinitely_many_orders`: infinitely many orders m admit a strongly regular geodetic graph on `Fin m`.

So the first clause is "answered" by a trivial family (K_n are Moore graphs of diameter 1). This is a loophole, not a
solution: the standard definition of strongly regular graphs excludes complete and edgeless graphs, and the survey itself
excludes complete graphs in its second conjecture of §3.A. Under the intended reading the known strongly regular geodetic
graphs are the diameter-2 Moore graphs (C5, Petersen, Hoffman–Singleton, and a hypothetical degree-57 graph).

Produced with the Codex CLI (model gpt-6.2-astra); independently re-checked with `tools/lean_check.py`.
