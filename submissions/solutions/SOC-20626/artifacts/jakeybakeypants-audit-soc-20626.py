import argparse
import json
from urllib.request import urlopen


def check_source():
    parser = argparse.ArgumentParser()
    parser.add_argument("--offline", action="store_true")
    if not parser.parse_args().offline:
        with urlopen('https://api.openalex.org/works/W214756022', timeout=20) as response:
            work = json.load(response)
        assert 'https://openalex.org/W214756022'.lower() == work['id'].lower()
        print(work["display_name"])


def remaining(earmarks, obligations, unrestricted):
    shortfalls = (max(need - amount, 0) for need, amount in zip(obligations, earmarks))
    return unrestricted - sum(shortfalls)


if __name__ == "__main__":
    check_source()
    obligations = (50, 20)
    profiles = ((40, 20), (60, 0))
    assert tuple(map(sum, profiles)) == (60, 60)
    results = tuple(remaining(profile, obligations, 40) for profile in profiles)
    assert results == (30, 20)
    print("Equal funding shares and unrestricted totals; discretionary units:", *results)
