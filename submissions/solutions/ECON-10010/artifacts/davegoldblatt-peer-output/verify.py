"""Finite-sample covariance decomposition on the archived WDI panel. Python 3.10+."""
import argparse
import csv
import hashlib
import io
import itertools
import json
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from math import isqrt
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
G7 = ("CAN", "DEU", "FRA", "GBR", "ITA", "JPN", "USA")
EXTERNAL = ("AUS", "CHE", "DNK", "NOR", "NZL", "SWE")
COUNTRIES = tuple(sorted(G7 + EXTERNAL))
GDP = "NY.GDP.PCAP.KD"
CONS = "NE.CON.PRVT.PC.KD"
HEADER = ["country", "year", GDP, CONS]
URL = ("https://api.worldbank.org/v2/country/" + ";".join(COUNTRIES) + "/indicator/"
       + GDP + ";" + CONS + "?source=2&date=1990:2024&format=json&per_page=2000")
DIGEST = "0d19560656e2d6443caec8220061c9543b083c72a00e9482e692b20876480474"
SCALE = 10 ** 24


def ceil_ratio(a, b):
    return -((-a) // b)


@dataclass(frozen=True)
class Interval:
    """Closed interval with integer endpoints measured in units of 1/SCALE."""
    lo: int
    hi: int

    @classmethod
    def integer(cls, n):
        return cls(n * SCALE, n * SCALE)

    @classmethod
    def enclose(cls, lo, hi):
        return cls(lo.numerator * SCALE // lo.denominator,
                   ceil_ratio(hi.numerator * SCALE, hi.denominator))

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        products = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products)//SCALE, ceil_ratio(max(products), SCALE))

    def __truediv__(self, other):
        if other.lo <= 0:
            raise ValueError("The divisor must be provably positive.")
        ratios = [(a*SCALE, b) for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(a//b for a, b in ratios), max(ceil_ratio(a,b) for a,b in ratios))

    def sqrt(self):
        if self.lo < 0:
            raise ValueError("Square root of a negative lower endpoint.")
        upper = isqrt(self.hi * SCALE)
        return Interval(isqrt(self.lo * SCALE), upper + int(upper*upper < self.hi*SCALE))

    def overlaps(self, other):
        return self.lo <= other.hi and other.lo <= self.hi

    def six_places(self):
        unit = SCALE // 10**6
        lo, hi = ((x + unit//2)//unit for x in (self.lo, self.hi))
        if lo != hi:
            raise ArithmeticError("Interval crosses a six-decimal rounding boundary.")
        return f"{'-' if lo < 0 else ''}{abs(lo)//10**6}.{abs(lo)%10**6:06d}"


ZERO = Interval.integer(0)


def log_growth(current, previous):
    # log(current/previous) = 2 atanh(z). Bound the omitted series by a geometric tail.
    z = (current - previous) / (current + previous)
    if abs(z) >= 1:
        raise ValueError("Growth series requires positive levels.")
    order = 20
    power, total = z, Fraction(0)
    for j in range(order):
        total += 2*power/(2*j+1)
        power *= z*z
    bound = 2*abs(power)/((2*order+1)*(1-z*z))
    return Interval.enclose(total-bound, total+bound)


def read_panel(data):
    reader = csv.DictReader(io.StringIO(data.decode("utf-8")))
    if reader.fieldnames != HEADER:
        raise ValueError("Unexpected CSV columns.")
    panel = {}
    for row in reader:
        key = row["country"], int(row["year"])
        if key in panel:
            raise ValueError(f"Duplicate country-year: {key}")
        values = tuple(Fraction(row[i]) for i in (GDP, CONS))
        if min(values) <= 0:
            raise ValueError(f"Nonpositive level: {key}")
        panel[key] = values
    if set(panel) != set(itertools.product(COUNTRIES, range(1990, 2025))):
        raise ValueError("Incomplete or unexpected country-years.")
    return panel


def live_snapshot():
    with urlopen(URL, timeout=45) as response:
        meta, rows = json.load(response, parse_float=Decimal)
    if int(meta["pages"]) != 1 or len(rows) != 910:
        raise ValueError("Incomplete API response.")
    levels = {(r["countryiso3code"], int(r["date"]), r["indicator"]["id"]): r["value"] for r in rows}
    if len(levels) != 910:
        raise ValueError("Duplicate API observation.")
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(HEADER)
    for country, year in itertools.product(COUNTRIES, range(1990, 2025)):
        writer.writerow([country, year, levels[country,year,GDP], levels[country,year,CONS]])
    return out.getvalue().encode(), meta["lastupdated"]


def mean(values):
    return sum(values, ZERO) / Interval.integer(len(values))


def centered(values):
    average = mean(values)
    return [x - average for x in values]


def dot(xs, ys):
    return sum((x*y for x,y in zip(xs,ys,strict=True)), ZERO)


def split_pair(left, right, peer):
    x, y, f = map(centered, (left, right, peer))
    scale = (dot(x,x) * dot(y,y)).sqrt()
    ff = dot(f,f)
    bx, by = dot(x,f)/ff, dot(y,f)/ff
    raw = dot(x,y)/scale
    fitted = bx*by*ff/scale
    ex = [xi-bx*fi for xi,fi in zip(x,f,strict=True)]
    ey = [yi-by*fi for yi,fi in zip(y,f,strict=True)]
    residual = dot(ex,ey)/scale
    if not raw.overlaps(fitted+residual):
        raise ArithmeticError("Independent decomposition sides disagree.")
    return raw, fitted, residual


def summarize(growth, sample, outside, years, proxy):
    gaps = []
    positive = [0, 0, 0]
    for a, b in itertools.combinations(sample, 2):
        donors = set(sample) - {a, b} if proxy == "within_leave_pair_out" else set(outside)
        if {a, b} & donors:
            raise ValueError("Peer-index leakage.")
        factor = [mean([growth[c, y][0] for c in sorted(donors)]) for y in years]
        split = []
        for i in range(2):
            left = [growth[a, y][i] for y in years]
            right = [growth[b, y][i] for y in years]
            split.append(split_pair(left, right, factor))
        gap = [v - w for v, w in zip(*split, strict=True)]
        for i, component in enumerate(gap):
            if component.lo <= 0 <= component.hi:
                raise ArithmeticError("Ambiguous pair sign.")
            positive[i] += component.lo > 0
        gaps.append(gap)
    keys = ("raw", "projected", "residual")
    return {
        "observations_per_pair": len(years),
        "pairs": len(gaps),
        "mean_gap": {k: mean(list(col)).six_places() for k, col in zip(keys, zip(*gaps), strict=True)},
        "positive_pairs": dict(zip(keys, positive, strict=True)),
    }


def analyze(panel):
    growth = {
        (c, y): tuple(log_growth(now, old) for now, old in zip(panel[c, y], panel[c, y-1], strict=True))
        for c, y in itertools.product(COUNTRIES, range(1991, 2025))
    }
    late_years = list(range(2008, 2025))
    periods = {
        "1991_2007": list(range(1991, 2008)),
        "2008_2024": late_years,
        "2008_2024_without_2020_2021": [y for y in late_years if y not in (2020, 2021)],
    }
    proxies = ("within_leave_pair_out", "other_panel")
    cells = {}
    for name, sample, outside in (("g7", G7, EXTERNAL), ("external", EXTERNAL, G7)):
        for period, years in periods.items():
            for proxy in proxies:
                cells[f"{name}/{period}/{proxy}"] = summarize(growth, sample, outside, years, proxy)
    sensitivity = {}
    for proxy in proxies:
        omissions = {}
        for omitted in late_years:
            years = [y for y in late_years if y != omitted]
            result = summarize(growth, G7, EXTERNAL, years, proxy)
            omissions[str(omitted)] = result["mean_gap"]["residual"]
        sensitivity[proxy] = omissions
    return {"cells": cells, "g7_2008_2024_residual_omit_one_year": sensitivity}


def controls():
    f = list(map(Interval.integer, (-1,0,1,0)))
    u = list(map(Interval.integer, (0,-1,0,1)))
    # A pair driven entirely by the factor versus a pair orthogonal to it.
    assert [v.six_places() for v in split_pair(f,f,f)] == ["1.000000","1.000000","0.000000"]
    assert [v.six_places() for v in split_pair(u,u,f)] == ["1.000000","0.000000","1.000000"]
    neg = [ZERO - x for x in f]
    assert [v.six_places() for v in split_pair(f,neg,f)] == ["-1.000000","-1.000000","0.000000"]
    # Four centered, mutually orthogonal sign sequences. H drives every outcome.
    def sign_series(bitmask):
        return [Interval.integer(1 if (i & bitmask).bit_count() % 2 else -1) for i in range(8)]

    h, noise, idio_a, idio_b = map(sign_series, (1, 2, 4, 5))
    proxy = [common + err for common, err in zip(h, noise, strict=True)]
    ca = [common + err for common, err in zip(h, idio_a, strict=True)]
    cb = [common + err for common, err in zip(h, idio_b, strict=True)]
    output = split_pair(h, h, proxy)
    consumption = split_pair(ca, cb, proxy)
    differences = [x-y for x, y in zip(output, consumption, strict=True)]
    assert dot(idio_a, idio_b) == ZERO
    assert [x.six_places() for x in output] == ["1.000000", "0.500000", "0.500000"]
    assert [x.six_places() for x in differences] == ["0.500000", "0.250000", "0.250000"]
    assert log_growth(Fraction(1), Fraction(1)) == ZERO
    try:
        split_pair(f,u,[ZERO]*4)
    except ValueError:
        pass
    else:
        raise AssertionError("Constant peer index must fail.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--refetch",action="store_true",help="Compare today's World Bank API data with the archived release.")
    cli.add_argument("--show",action="store_true",help="Print the computed table instead of checking it against the submission.")
    args = cli.parse_args()
    data = (ROOT/"wdi.csv").read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("Archived snapshot checksum mismatch.")
    if args.refetch:
        live, vintage = live_snapshot()
        if live != data:
            raise ValueError(f"WDI release {vintage} differs from the archived release.")
        print(f"Live WDI matches the snapshot ({vintage}).")
    controls()
    report = analyze(read_panel(data))
    # Independently rounded numbers specify intervals of half a displayed unit.
    half_unit = Fraction(1, 2_000_000)
    model_bound = Fraction("0.09045")
    late = report["cells"]["g7/2008_2024/other_panel"]["mean_gap"]
    if (Fraction(late["projected"]) - half_unit <= model_bound or
            (-Fraction(late["residual"]) - half_unit) / 2 <= model_bound):
        raise ArithmeticError("The stated two-moment calibration error bound is not certified.")
    if args.show:
        print(json.dumps(report, indent=2))
    else:
        submission = ROOT.parent.parent/"davegoldblatt-peer-output-decomposition.json"
        if report != json.loads(submission.read_text())["payload"]["results"]:
            raise ValueError("Computed results differ from the submission.")
        print("PASS: 910 source observations, 12 cells, 34 year-omission checks and all controls.")


if __name__ == "__main__":
    main()
