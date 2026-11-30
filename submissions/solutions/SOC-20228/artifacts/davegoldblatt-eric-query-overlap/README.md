# Recovering the redundancy of the six ERIC grand-challenge query arms

Table 1 reports 841, 8, 4, 486, 11 and 1,146 hits for S1–S6, and 2,478 unique hits for their union S7. These are the challenge arms before the higher-education intersection.

The sum minus the union counts excess arm memberships. To minimize records retrieved by multiple arms, distribute excess across records as densely as feasible, respecting the four-record cap on S3. An integer enumeration over the number of multiply retrieved records bounds their capacity by the six arm sizes; explicit membership patterns attain both extremes.

The reported search snapshot supports a bound on overlap, independently of subsequent screening. It cannot attribute the overlaps to particular publications.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Excess memberships: 18 distinct records retrieved by >=2 arms: 4 through 18
```

[Source 1](https://ucalgary.scholaris.ca/bitstreams/62df774f-7422-4210-9af2-e6f8972b1126/download) · [Source 2](https://doi.org/10.1155/2020/6653575)
