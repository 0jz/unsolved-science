"""Compute degree-weighted contrasts, optionally re-extract from two NCES ZIPs."""
from collections import defaultdict
from csv import DictReader
from fractions import Fraction
from io import TextIOWrapper
from pathlib import Path
from zipfile import ZipFile
import sys

columns = ('env_total', 'env_women', 'other_total', 'other_women')
snapshot = Path(__file__).with_name('institutions.csv')


def extract(compfile, directory):
    # FIPS 1--56 select the states and DC. Row data contain other jurisdictions.
    with ZipFile(directory) as z, z.open('HD2023.csv') as f:
        states = {r['UNITID'] for r in DictReader(TextIOWrapper(f, encoding='utf-8-sig',errors='replace'))
                  if 1 <= int(r['FIPS']) <= 56}
    counts = defaultdict(lambda: [0, 0, 0, 0])
    with ZipFile(compfile) as z, z.open('C2023_a_RV.csv') as f:
        for r in DictReader(TextIOWrapper(f, encoding='utf-8-sig')):
            code = r['CIPCODE']
            if (r['UNITID'] not in states or r['MAJORNUM'] != '1' or r['AWLEVEL'] != '5'
                    or not code.startswith('14.') or len(code) != 7):
                continue
            offset = 0 if code == '14.1401' else 2
            counts[r['UNITID']][offset] += int(r['CTOTALT'])
            counts[r['UNITID']][offset+1] += int(r['CTOTALW'])
    return {k:v for k,v in counts.items() if v[0] > 0 or v[2] > 0}


def compute(data):
    pooled = [sum(r[i] for r in data.values()) for i in range(4)]
    e, ew, o, ow = pooled
    matched = [r for r in data.values() if r[0] > 0 and r[2] > 0]
    me = sum(r[0] for r in matched)
    mew = sum(r[1] for r in matched)
    predicted = sum(Fraction(r[0]*r[3], r[2]) for r in matched)
    within = (mew - predicted) / me
    print(f'Environmental {ew}/{e} = {100*ew/e:.3f}%; other {ow}/{o} = {100*ow/o:.3f}%')
    print(f'Overlap {len(matched)} schools, {mew}/{me} environmental awards to women; '
          f'comparator weighted by environmental award counts {float(100*predicted/me):.3f}%, gap {float(100*within):.3f} pp')
    return pooled, len(matched), me, within


if __name__ == '__main__':
    with snapshot.open() as f:
        rows = {r['unitid']:[int(r[k]) for k in columns] for r in DictReader(f)}
    if len(sys.argv) == 3:
        assert rows == extract(*sys.argv[1:])
    pooled, overlap, me, within = compute(rows)
    assert pooled == [1878, 1066, 117232, 29375]
    assert overlap == 106 and me == 1836 and round(float(100*within),3) == 30.839
