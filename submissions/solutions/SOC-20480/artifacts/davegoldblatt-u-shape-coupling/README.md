# Sharp bounds on individual reversals from three binary developmental margins

The U-shaped development article discusses interpretation of declining and recovering measured skills. For a binary assessment at three ages, distinguish the visible trajectory of a group mean from the unobserved paths of individuals.

For success marginals a,b,c, the U-path is the intersection of events with probabilities a,1−b,c. Fréchet bounds give max(0,a−b+c−1)≤P(U)≤min(a,1−b,c). The upper endpoint follows by nesting the three events. For the lower endpoint place their complements consecutively around a unit circle, so their union has measure min(1,sum of their lengths). Enumeration independently checks all binary paths for up to four equally weighted children, including endpoint witnesses for the displayed U-shape.

The construction assumes the same population and a common binary outcome across ages. It supplies no claim about individual children in a published cohort.

Run `python3 verify.py` in this directory. The reproducible output is

```text
For four children with counts 3,2,3, attainable U-path counts: [0, 1, 2]
```

[Source 1](https://doi.org/10.3389/fpsyg.2013.00301)
