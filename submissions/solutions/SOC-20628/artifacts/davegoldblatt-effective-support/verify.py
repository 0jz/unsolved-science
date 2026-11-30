import csv
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys
from urllib.request import urlopen

codes = ['SP.POP.1564.TO.ZS','SP.POP.65UP.TO.ZS','SL.EMP.TOTL.SP.ZS']
countries = ['CAN','DEU','ITA','JPN']
keys = ['working_age_pct','older_pct','employment_pct_15plus']


def extract(responses):
    out = {}
    for key, (meta, rows) in zip(keys, responses):
        assert meta['pages'] == 1
        for r in rows:
            assert r['value'] is not None
            out.setdefault((r['countryiso3code'],int(r['date'])),{})[key] = str(r['value'])
    return out


def live():
    result = []
    for code in codes:
        url = f'https://api.worldbank.org/v2/country/{";".join(countries)}/indicator/{code}?source=2&date=2000:2023&format=json&per_page=1000'
        with urlopen(url,timeout=50) as response:
            result.append(json.load(response,parse_float=str))
    return extract(result)


def ratios(row):
    w, o, emp = (F(row[k]) for k in keys)
    return w/o, (w/o+1)*emp/100


if __name__ == '__main__':
    with Path(__file__).with_name('panel.csv').open() as f:
        data = {(r['iso'],int(r['year'])):{k:r[k] for k in keys} for r in csv.DictReader(f)}
    assert set(data) == {(c,y) for c in countries for y in range(2000,2024)}
    if '--refresh' in sys.argv:
        fresh = live()
        assert fresh == data, 'Upstream source has revised the extract'
    flips = []
    for y in range(2000,2024):
        for a,b in combinations(countries,2):
            p1,e1 = ratios(data[a,y])
            p2,e2 = ratios(data[b,y])
            if (p1-p2)*(e1-e2) < 0:
                flips.append((y,a,b))
    for c in countries:
        print(c,'2023',*(round(float(x),3) for x in ratios(data[c,2023])))
    print('Discordant pair-years:',len(flips),'of',24*6)
    from collections import Counter
    counts = Counter((a,b) for _,a,b in flips)
    assert counts == {('DEU','ITA'):3,('DEU','JPN'):7,('ITA','JPN'):20}
    assert (2023,'ITA','JPN') in flips
    print(sorted(counts.items()))
