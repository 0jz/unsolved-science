"""Recheck Rashid's Table 1 from a SHA-256-pinned, public KU ScholarWorks PDF."""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.request import Request, urlopen


SOURCE_URL = "https://kuscholarworks.ku.edu/server/api/core/bitstreams/52f18dc3-591f-4876-bcc4-eb1801b3666f/content"
SOURCE_HASH = "08cbab89b356a52b830f2eb7387a253f882ce156719895b62600117748145d0f"
REPORT_NAME = "jakeybakeypants-baseline-results-hum-20014.json"
PRINTED_INTEGERS = (
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28,
    30, 32, 35, 36, 40, 42, 45, 48, 49, 50, 54, 56, 60, 63, 64, 70, 72, 75,
    77, 80, 81, 84, 90, 91, 96, 98, 100
)
# One record per printed row: PDF page, row, plate number ONLY when printed
# on that line, dimensions, exact ratio, col. 3, col. 4 (blank if exact), col. 5.
FIXTURE = """7|1|1|x1:y1|2:5|C, H||C, H
7|2||x2:y3|3:5|C, H||C, H
7|3||x3:y1|8:5|C, H||C, H
7|4||x4:y2|√2:1|I, Ht|7:5|C, Ha
7|5|3|x1:x2|4:5|C, H||C, H
7|6|5|x1:y1|8:3|C, H||C, H
7|7||x2:y2|1:√5|I, AH|4:5|C, H
7|8||x3:y1|16:9|C, H||C, H
7|9||x4:y3|√2:1|I, Ht|7:5|C, Ha
7|10|6|x1:y1|1:√2|I, Ht|5:7|C, Ha
7|11|8|x1:x6|1:2/(√2-1)|I, AH|5:24|C, H
7|12||x2:x6|1:2/(√3-√2+1)|I, AH|2:3|C, H
7|13||x5:x6|1:2/(√5-√2+1)|I, AH|1:1|C, H
7|14||x3:x6|1:2/(√5-1)|I, AH|5:8|C, H
7|15|9|x1:y1|2:1|C, H||C, H
7|16||x2:y3|1:√3|I, AH|4:7|C, Ha
7|17||x1:y2|2:5|C, H||C, H
7|18|10|x1:x2|1:(√2+1)/(√2-1)|I, AH|6:35|C, Ha
7|19||x1:x3|1:3|C, H||C, H
7|20|12|x1:x2|1:3|C, H||C, H
7|21||x1:x3|2:9|C, H||C, H
7|22|15|x1:x2|1:(3-√2)|I, AH|5:8|C, H
7|23||x1:x3|1:2(√2-1)|I, AH|6:5|C, H
7|24||x1:x4|1:(√2-1)|I, AH|5:2|C, H
7|25|17|x1:y1|7:8|C, Ha||C, Ha
7|26||x2:y1|5:8|C, H||C, H
7|27||x3:y1|3:2|C, H||C, H
7|28|20|x1:x2|3:4|C, H||C, H
7|29||x1:y1|1:2|C, H||C, H
7|30||x1:y2|3:7|C, Ha||C, Ha
7|31|21|x1:x2|4:7|C, Ha||C, Ha
7|32||x1:x3|1:4|C, H||C, H
7|33|22|x1:x3|3:8|C, H||C, H
7|34||x2:x3|5:8|C, H||C, H
8|1||x3:x5|8:13|C, AH||C, AH
8|2|23|x1:y3|1:4|C, H||C, H
8|3||x5:y3|√3:1|I, AH|7:4|C, Ha
8|4||x4:y2|1:(4+√3)/(4√3-1)|I, AH|1:1|C, H
8|5||x3:y1|1:(4-√3)/4(√3-1)|I, AH|9:7|C, Ha
8|6||x3:y3|1:1/(√3-1)|I, AH|3:4|C, H
8|7|24|x1:x2|1:√2|I, Ht|5:7|C, Ha
8|8||x4:x3|1:(1+2√2)|I, AH|6:23|C, AH
8|9||x4:x2|1:(2+2√2)|I, AH|6:29|C, AH
8|10|26|x1:x2|1:(1+2√2)/√2|I, AH|1:2|C, H
8|11||x1:x3|√2:1|I, Ht|7:5|C, Ha
8|12||x3:x2|1:(1+2√2)|I, AH|6:23|C, AH
8|13|28|x3:y2|1:√(10-4√2)/√2|I, AH|2:3|C, H
8|14||x1:y2|1:√(10-4√2)|I, AH|1:2|C, H
8|15||x2:y1|1:√(10-4√2)/(2+√2)|I, AH|8:5|C, H
8|16|30|x1:x3|4:9|C, H||C, H
8|17||x1:x2|8:5|C, H||C, H
8|18|32|x1:x2|1:√(6√2-2)/2|I, AH|11:14|C, AH
8|19||x1:x3|1:√(6√2+2)/2|I, AH|5:8|C, H
8|20|33|x1:x2|2:3|C, H||C, H
8|21||x1:x4|1:√5|I, AH|4:5|C, H
8|22||x1:x3|1:√14/2|I, AH|15:28|C, Ha
8|23|34|x1:y1|5:18|C, H||C, H
8|24||x2:y1|4:9|C, H||C, H
8|25|35|x1:x2|2:3|C, H||C, H
8|26||x1:x3|1:4|C, H||C, H
8|27|36|x1:y1|1:1|C, H||C, H
8|28||x1:y2|1:(4-√3)/2|I, AH|7:8|C, Ha"""


def parse_pages(text):
    """Optionally compare the fixture with Poppler's layout extraction of the PDF."""
    pages = text.split("\f")
    records = []
    for page in (7, 8):
        row_number = 0
        for line in pages[page - 1].splitlines():
            if not re.search(r"x\d:[xy]\d\s*=", line):
                continue
            row_number += 1
            cells = re.split(r"\s{2,}", line.strip())
            printed_plate = cells.pop(0).split()[-1] if cells[0].startswith("Ledoux ") else ""
            dimension, exact = cells.pop(0).split(" = ")
            initial = cells.pop(0)
            converted = cells.pop(0) if re.fullmatch(r"\d+:\d+", cells[0]) else ""
            final = cells.pop(0)
            records.append("|".join((str(page), str(row_number), printed_plate, dimension,
                                     exact, initial, converted, final)))
    return "\n".join(records)


def seven_smooth(n):
    for prime in (2, 3, 5, 7):
        while n % prime == 0:
            n //= prime
    return n == 1


def rational(ratio):
    top, bottom = ratio.split(":")
    return Fraction(int(top), int(bottom))


def audit():
    rows = [line.split("|") for line in FIXTURE.splitlines()]
    listed = set(PRINTED_INTEGERS)
    smooth = {n for n in range(1, 101) if seven_smooth(n)}
    literal_ratios = {Fraction(a, b) for a in listed for b in listed}
    smooth_ratios = {Fraction(a, b) for a in smooth for b in smooth}
    disagreements = []
    printed_count = prime_count = list_count = 0
    for page, row, plate, dimensions, exact, initial, converted, final in rows:
        value = rational(converted or exact)
        printed = final in ("C, H", "C, Ha")
        generated = value in smooth_ratios
        literal = value in literal_ratios
        printed_count += printed
        prime_count += generated
        list_count += literal
        if literal != generated or printed != generated:
            disagreements.append({"pdf_page": int(page), "data_row_on_page": int(row),
                                  "plate_label_on_line": plate or None, "dimensions": dimensions,
                                  "rational": str(value), "printed_type": final,
                                  "literal_list_harmonic": literal, "generator_harmonic": generated,
                                  "literal_list_witness": next([a, b] for a in sorted(listed)
                                                               for b in sorted(listed)
                                                               if Fraction(a, b) == value)})
    # Check the two printed denominators in Q(sqrt(2)) by cross multiplication:
    # (2 + 2sqrt(2)) * (-1 + sqrt(2)) = 2 + 0sqrt(2).
    by_address = {(int(r[0]), int(r[1])): r for r in rows}
    plate8 = by_address[7, 11]
    plate24 = by_address[8, 9]
    assert plate8[2:] == ["8", "x1:x6", "1:2/(√2-1)", "I, AH", "5:24", "C, H"]
    assert plate24[3:] == ["x4:x2", "1:(2+2√2)", "I, AH", "6:29", "C, AH"]
    assert (2*(-1) + 2*2*1, 2*1 + 2*(-1)) == (2, 0)
    with localcontext() as ctx:
        ctx.prec = 50
        target = (Decimal(2).sqrt() - 1)/2
        errors = {}
        for entry in (plate8, plate24):
            f = rational(entry[6])
            errors[str(f)] = str(abs(Decimal(f.numerator)/Decimal(f.denominator) - target))
    return {
        "source": {"doi": "https://doi.org/10.1080/13602360701470042", "url": SOURCE_URL,
                   "sha256": SOURCE_HASH, "pages_one_based": [5, 7, 8],
                   "data_scope": "Page 5 declares the integer set. All 62 Table 1 data rows on pages 7–8 are transcribed, preserving original ratios, approximations and both classification columns. Row numbers restart on each page. Blank plate cells stay blank."},
        "key_numbers": {
            "table_rows": len(rows), "root_rows_with_conversions": sum(bool(r[6]) for r in rows),
            "printed_harmonic_rows_after_conversion": printed_count,
            "generator_rule_harmonic_rows_after_conversion": prime_count,
            "literal_list_harmonic_rows_after_conversion": list_count,
            "rows_with_list_generator_disagreement": len(disagreements),
            "printed_list_integers_outside_generator_set": sorted(listed - smooth),
            "generator_integers_missing_from_printed_list": sorted(smooth - listed),
            "distinct_published_approximations_for_same_witness_value": len({plate8[6], plate24[6]}),
            "distinct_published_revised_types_for_same_witness_value": len({plate8[7], plate24[7]}),
        },
        "definition_disagreements": disagreements,
        "equal_exact_ratio_witness": {
            "pdf_locators": ["p.7 data row 11, Ledoux 8 x1:x6", "p.8 data row 9, Ledoux 24 x4:x2"],
            "exact_value": "(sqrt(2)-1)/2", "approximation_absolute_errors": errors,
            "interpretation": "Both rows have the same oriented input under the ratio convention a:b = a/b. Any deterministic conversion from that value alone necessarily gives one output for both."},
        "scope": "The two sensitivity calculations hold all printed rational substitutions fixed. The additional 1:sqrt(2) tempered-scale provision concerns the original irrational column. No inverse fit to the floor plans is performed.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", type=Path, help="use a cached, identical copy of the KU PDF")
    parser.add_argument("--pdftotext", help="optional Poppler executable for independent fixture extraction")
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name(REPORT_NAME))
    args = parser.parse_args()
    if args.pdf is None:
        request = Request(SOURCE_URL, headers={"User-Agent": "Unsolved-Science/1.0 HUM-20014 research audit",
                                              "Accept": "application/pdf"})
        with urlopen(request, timeout=60) as response:
            pdf = response.read()
    else:
        pdf = args.pdf.read_bytes()
    if hashlib.sha256(pdf).hexdigest() != SOURCE_HASH:
        raise SystemExit("PDF SHA-256 mismatch; use --pdf for the pinned version.")
    if args.pdftotext:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "source.pdf"
            path.write_bytes(pdf)
            text = subprocess.check_output([args.pdftotext, "-layout", str(path), "-"]).decode("utf-8")
            if parse_pages(text) != FIXTURE:
                raise SystemExit("Extracted rows differ from the embedded transcription.")
            para = " ".join(text.split("\f")[4].split())
            start = para.index("for the purpose of this study:") + len("for the purpose of this study:")
            integers = tuple(map(int, re.findall(r"\d+", para[start:para.index(". The ratios", start)])))
            if integers != PRINTED_INTEGERS:
                raise SystemExit("Extracted integer list differs from the embedded transcription.")
    result = json.dumps(audit(), indent=2, ensure_ascii=False, sort_keys=True) + "\n"
    args.output.write_text(result, encoding="utf-8")
    print(result, end="")


if __name__ == "__main__":
    main()
