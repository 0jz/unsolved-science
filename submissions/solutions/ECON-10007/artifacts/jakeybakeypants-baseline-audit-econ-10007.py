"""Quantify a held-strike pricing error hidden by same-quote IV inversion."""
import csv
import hashlib
import io
import json
import math
from datetime import date
from pathlib import Path
from statistics import mean, median
from urllib.request import Request, urlopen
from zipfile import ZipFile

SOURCE = "https://datashop.cboe.com/download/sample/217"
MEMBER = "UnderlyingOptionsEODCalcs_2023-08-25_cgi_or_historical.csv"
AS_OF = date(2023, 8, 25)
MATURITIES = (21, 56, 112, 159)
RATE = 0.05
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10007.json")


def load_quotes():
    request = Request(SOURCE, headers={
        "User-Agent": "UnsolvedScience/1.0 (public research replication)",
        "Accept": "application/zip, */*",
    })
    with urlopen(request, timeout=60) as response:
        archive = response.read()
    calls, puts = {}, {}
    with ZipFile(io.BytesIO(archive)) as zipped, zipped.open(MEMBER) as member:
        for row in csv.DictReader(io.TextIOWrapper(member, encoding="ascii", newline="")):
            if row["quote_date"] != AS_OF.isoformat() or row["root"] != "SPXW":
                continue
            days = (date.fromisoformat(row["expiration"]) - AS_OF).days
            if days not in MATURITIES:
                continue
            bid, ask = float(row["bid_1545"]), float(row["ask_1545"])
            spot = (float(row["underlying_bid_1545"]) + float(row["underlying_ask_1545"])) / 2
            strike = float(row["strike"])
            if not all(map(math.isfinite, (bid, ask, spot, strike))) or spot <= 0:
                raise ValueError("Invalid quote")
            if not (0 < bid <= ask and 0.9 <= strike / spot <= 1.1):
                continue
            midpoint = (bid + ask) / 2
            if (ask - bid) / midpoint > 0.30:
                continue
            destination = {"C": calls, "P": puts}[row["option_type"]]
            key = (days, strike)
            if key in destination:
                raise ValueError(f"Duplicate Cboe contract: {key}")
            destination[key] = (bid, ask, midpoint, spot)
    return hashlib.sha256(archive).hexdigest(), calls, puts


def normal_cdf(value):
    return 0.5 * math.erfc(-value / math.sqrt(2))


def black_call(forward, strike, discount, years, volatility):
    stdev = volatility * math.sqrt(years)
    d1 = math.log(forward / strike) / stdev + stdev / 2
    d2 = d1 - stdev
    return discount * (forward * normal_cdf(d1) - strike * normal_cdf(d2))


def implied_vol(forward, strike, discount, years, midpoint):
    low, high = 0.0001, 4.0
    args = (forward, strike, discount, years)
    if not black_call(*args, low) < midpoint < black_call(*args, high):
        raise ValueError("Contract midpoint lies outside the inversion bracket")
    for _ in range(55):
        vol = (low + high) / 2
        if black_call(*args, vol) < midpoint:
            low = vol
        else:
            high = vol
    return (low + high) / 2


def score_maturity(calls, puts, days):
    years = days / 365
    discount = math.exp(-RATE * years)
    calibration = [
        strike for d, strike in calls
        if d == days and (d, strike) in puts and abs(strike / calls[d, strike][3] - 1) <= 0.01
    ]
    if len(calibration) < 3:
        raise ValueError(f"Too few near-the-money calibration pairs: {days}")
    forward = median(strike + (calls[days, strike][2] - puts[days, strike][2]) / discount
                     for strike in calibration)
    fit = median(implied_vol(forward, strike, discount, years, calls[days, strike][2])
                 for strike in calibration)
    rows = []
    for (d, strike), (bid, ask, midpoint, spot) in sorted(calls.items()):
        if d != days or not 0.02 <= strike / spot - 1 <= 0.10:
            continue
        # This control reads the same midpoint used as the score target.
        leaky = implied_vol(forward, strike, discount, years, midpoint)
        args = (forward, strike, discount, years)
        rows.append([strike, bid, ask, midpoint, black_call(*args, fit), black_call(*args, leaky)])
    if not rows:
        raise ValueError(f"No held-out calls for {days} days")
    key_numbers = {
        "calibration_call_put_pairs": len(calibration),
        "held_strike_calls": len(rows),
        "near_atm_calibrated_volatility": round(fit, 8),
        "held_strike_flat_iv_midpoint_mae_index_points": round(mean(abs(r[4]-r[3]) for r in rows), 8),
        "held_strike_own_midpoint_iv_mae_index_points": round(mean(abs(r[5]-r[3]) for r in rows), 8),
        "held_strike_flat_iv_within_nbbo": sum(r[1] <= r[4] <= r[2] for r in rows),
        "held_strike_own_midpoint_iv_within_nbbo": sum(r[1] <= r[5] <= r[2] for r in rows),
    }
    return key_numbers, {"parity_forward": forward, "discount_factor": discount}


def main():
    digest, calls, puts = load_quotes()
    metrics, details = {}, {}
    for days in MATURITIES:
        metrics[days], details[days] = score_maturity(calls, puts, days)
    report = {
        "problem_id": "ECON-10007",
        "source_url": SOURCE,
        "archive_sha256": digest,
        "csv_member": MEMBER,
        "snapshot": "2023-08-25 15:45 US Eastern",
        "annual_continuous_rate_assumption": RATE,
        "key_numbers": metrics,
        "details": details,
    }
    OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
