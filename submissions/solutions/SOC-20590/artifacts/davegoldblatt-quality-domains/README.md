# Which quality judgements in the video-feedback review survive one domain recoding?

Table 1 of the mini-review gives six domain scores from 1 (strong) to 3 (weak) and an overall score for each included study. The EPHPP rule assigns strong overall with zero weak domains, moderate with one, and weak with two or more.

Reconstruct every final rating from the six domains. Then change one domain at a time to each other possible score and count the resulting overall classifications per study. This distinguishes a single fragile domain from several weak domains that keep the final rating unchanged.

The perturbations are sensitivity tests of the published coding, with no assumptions about which alternative codes are credible. Study quality and intervention effectiveness are separate outcomes.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Published overall counts: {1: 4, 2: 3, 3: 3}
Studies retaining classification after any one-domain change: Mahoney1988, Phaneuf2007, James2013
```

[Source 1](https://www.frontiersin.org/articles/10.3389/fpsyg.2020.01374/pdf) · [Source 2](https://www.ephpp.ca/quality-assessment-tool-for-quantitative-studies/) · [Source 3](https://doi.org/10.3389/fpsyg.2020.01374)
