# Onset/offset detection: clip-level, frame-level and event-level scoring rank the same outputs differently, and the card is filed under cardiology

Constructed example. One 10 s recording contains two crackles, from 2.0 to 2.5 s and 2.6 to 3.1 s. Use half-open intervals and 0.1 s frames aligned to time zero. Detector R merges both events into one interval from 2.0 to 3.1 s. Detector S reports only the first event, with exact boundaries. Both correctly label the clip as containing a crackle.

Of the 100 frames, 10 contain crackles. R has 10 true positives, one false positive and no false negatives, giving frame F1 = 20/21. S has five true positives, no false positives and five false negatives, giving frame F1 = 2/3. R wins. Now use one-to-one event matching requiring both boundaries to be within 0.2 s. R misses the first offset and the second onset by 0.6 s each, so its one prediction matches neither reference and event F1 = 0. S matches one of the two references with no false positive, giving event F1 = 2/3. S wins on the same recording with the same outputs. All intervals and scoring rules are illustrative. The excerpt reports no official metric or team score.

## Proposed acceptance rule

Classify the entry under respiratory audio signal processing. For a claimed challenge result, identify the track and official test split and cite the organizers' scoring rule. For event detection, record the onset and offset tolerances and how split or merged predictions are matched. For a frame score, record frame length and label assignment. For compression, report the original-to-compressed size ratio together with a declared fidelity or post-decompression detection measure. Verify the dataset-to-track mapping before assigning either listed DOI to a split.

## Exact checks

- `2*10/(2*10+1+0) = 20/21`
- `2*5/(2*5+0+5) = 2/3`
- `2*0/(2*0+1+2) = 0`
- `2*1/(2*1+0+1) = 2/3`

[Publication](https://doi.org/10.1109/ieeedata.2024.3477390)

A separate SPRSound audit examines patient overlap, public test labels and the choice of baseline. The example here holds the recordings fixed and changes how a detector is scored. [Related submission](https://github.com/Okidoki9903/unsolved-science/pull/1802).
