# MATH-10382 — odd-greedy artifacts

| File | Role |
|---|---|
| `odd_greedy_fast.c` | Fast C+GMP sweep using the proved monotone rule (the `artifact_file`). |
| `odd_greedy_results.json` | Merged b<10,000 result: 20,263,332 fractions, maximum length 32, histogram, records. |
| `odd_greedy_usedset.c` | Literal used-set C reference, independent of the monotone rule. |
| `odd_greedy_usedset_999.json` | b<=999 output of the literal C. |
| `odd_greedy_fast_999.json` | b<=999 output of the fast C. |
| `odd_greedy_reference.py` | Literal used-set Python reference (count and maximum). |
| `odd_greedy_length32.json` | The four 32-term cases below 10,000, from `--one`. |

The two b<=999 outputs have identical `length_histogram` arrays: 202,660
fractions, maximum 27 at 881/937, peak reduced remainder 34,758,449 bits at
149/829.  (The fast C writes `lo`/`hi`/`records`; the used-set C writes
`B`/`first_record_for_each_new_max`.)

`max_bits` is the maximum over reduced remainders of (numerator bit length +
denominator bit length), after gcd reduction; it excludes the initial
fraction and the terminal zero remainder.

Build and run:

```sh
gcc -O3 -o odd_fast odd_greedy_fast.c -lgmp
./odd_fast 3 999 /tmp/fast999.json
./odd_fast 3 9999 /tmp/all.json
./odd_fast --one 2086 2381
gcc -O3 -o odd_sweep odd_greedy_usedset.c -lgmp
./odd_sweep 999 /tmp/used999.json
python3 odd_greedy_reference.py 999
```

The four 32s are 2086/2381, 7734/7829, 7990/8111 and 8328/8581.  The merged
result has 20,263,332 fractions; histogram 32:4, 31:3, 30:13, 27:107; the
first 32 is 2086/2381; the largest reduced remainder is 1,211,157,181 bits at
373/6893.
