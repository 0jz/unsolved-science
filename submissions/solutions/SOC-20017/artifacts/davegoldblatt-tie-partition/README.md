# A smallest Bucklin profile on which tie handling changes control

Three voters rank the candidates ABC, BCA and CBA (best first). The target is A. In the full election B wins uniquely: nobody has a first-place majority, and the top-two scores are A=1, B=3, C=2. Partition off ABC as a singleton. It elects A. The other two voters give B and C two top-two appearances each. Under ties-eliminate (TE), neither advances, so A wins alone.

Under ties-promote (TP), this split sends all three to the final. Isolating BCA instead leaves ABC and CBA, which both rank B among their top two. Isolating CBA leaves ABC and BCA, which also both rank B among their top two. In the first of these alternative splits B is the only finalist; in the second B beats C head-to-head. Thus no nonempty TP partition makes A the unique winner. The final election always reranks the finalists on **all original ballots**.

**Minimality.** Two voters in nonempty parts each choose a unique first choice, so the two tie rules agree. With two candidates the election is simple majority. If the target wins a runoff against both finalists, it already won the full election. To become the sole finalist under either rule it must win at least one part, and it cannot lose the other. Adding the two margins gives a strict full-election majority. Thus two candidates cannot produce this constructive separation at any electorate size.

Run `python3 verify.py`. The exhaustive enumeration uses the six strict rankings, anonymous profiles with repetitions, a fixed named target A, and all bipartitions with nonempty parts up to interchange. Among profiles where A starts without a unique victory, TE-only counts at 2, 3, 4, 5 voters are 0, 2, 6, 14, and TP-only counts are all zero in this range. These counts weight each anonymous profile equally. The underlying paper already proved computational resistance for both constructive control variants. This finite distinction checks what an implementation must compute.

[Erdélyi, Piras and Rothe, AAMAS 2011, definitions and Theorem 3.1](https://aamas.csc.liv.ac.uk/Proceedings/aamas2011/papers/C6_B71.pdf)
