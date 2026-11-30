"""Recompute the fixed-standard comparison, or verify the extract against an ONS workbook."""
import csv
import sys
from fractions import Fraction as F
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

data = Path(__file__).with_name("recent-use.csv")
with data.open() as f:
    obs = {(r['age'], r['sex'], int(r['year'])): F(r['percent']) for r in csv.DictReader(f)}


def replay_workbook(name):
    ns = {'s': 'http://schemas.openxmlformats.org/spreadsheetml/2006/main'}
    with ZipFile(name) as z:
        s = [''.join(e.itertext()) for e in ET.fromstring(z.read('xl/sharedStrings.xml'))]
        cells = {}
        for e in ET.fromstring(z.read('xl/worksheets/sheet5.xml')).findall('.//s:c', ns):
            v = e.find('s:v', ns)
            if v is not None:
                cells[e.get('r')] = s[int(v.text)] if e.get('t') == 's' else v.text
    assert 'TABLE 2B' in cells['A1'] and cells['C3'] == 'Used in the last 3 months'
    for row in (24, 25, 27, 28):
        age = cells[f'A{row if row in (24,27) else row - 1}'].strip()
        sex = cells[f'B{row}']
        for col in 'CDEFGHIJ':
            key = age, sex, int(cells[f'{col}4'])
            assert obs[key] == F(round(float(cells[f'{col}{row}']) * 10), 10)


def gap(sex, year):
    return obs['65-74', sex, year] - obs['75+', sex, year]


if __name__ == '__main__':
    if len(sys.argv) == 2:
        replay_workbook(sys.argv[1])
    delta = {s:gap(s,2020)-gap(s,2013) for s in ('Men','Women')}
    for s in delta:
        print(s, float(gap(s,2013)), float(gap(s,2020)), 'change', float(delta[s]))
    f = delta['Women'] / (delta['Women'] - delta['Men'])
    assert f == F(6,13) and f*delta['Men']+(1-f)*delta['Women'] == 0
    assert max(delta.values()) > F(1,5) and min(delta.values()) < -F(1,5)
    print('Male weight at zero change:', f)
    # Each sex-specific change combines four estimates rounded to the nearest 0.1.
    error = 4 * F(1, 20)
    a, b = delta['Women'], -delta['Men']
    lower = (a-error) / ((a-error) + (b+error))
    upper = (a+error) / ((a+error) + (b-error))
    assert (lower, upper) == (F(4,13), F(8,13))
    print('Crossover range from rounding alone:', lower, 'to', upper)
