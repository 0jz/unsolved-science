"""Artin's conjecture on primitive roots that if an integer is neither a perfect square nor -1, then...

Claimed: unconditional infinitude for each admissible base, with constants depending on the base. Claimed as an auxiliary result: Theorem 1.2, a uniform zero-free region for Hecke L-functions over cyclotomic fields containing µ_12. Untreated: the asymptotic density with Artin's constant.

Record the card as 'infinitude claimed proved (preprint Theorem 1.1, Oct 4, 2026, unrefereed)'. Input: a fixed integer a ∉ {−1} ∪ {squares}. Claimed conclusion: a lower bound of order x/(log x)^2 in every sufficiently large dyadic interval, with c_a and x_a depending on a. A separate open item is the quantitative conjecture: an asymptotic of positive density, at the x/log x scale, for the primes having a as a primitive root.

A result proving only the bound ≫ x/(log x)^2 does not resolve the density version, since this bound is o(x/log x). Hooley's asymptotic is conditional on the Riemann hypothesis for the Kummer fields Q(µ_n, a^{1/n}), so it does not answer the unconditional card.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf'
PDF_SHA256 = '671ac4b3ece879f614ed8f4b782e61a07805e533f385a694fe4d7afbda3c9365'
EVIDENCE = [(2, 'it proves the infinitude assertion for each fixed admissible integer'), (2, 'The predicted counting scale is x/ log x')]

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import unicodedata
from urllib.request import Request, urlopen


def normalized(text):
    return "".join(ch.lower() for ch in unicodedata.normalize("NFKC", text) if ch.isalnum())


def verify(path):
    actual = sha256(path.read_bytes()).hexdigest()
    if actual != PDF_SHA256:
        raise ValueError("The PDF differs from the edition cited in the submission.")
    result = subprocess.run(["pdftotext", "-layout", str(path), "-"], capture_output=True, check=True)
    pages = result.stdout.decode("utf-8").split("\f")
    for page, anchor in EVIDENCE:
        if not 1 <= page <= len(pages) or normalized(anchor) not in normalized(pages[page-1]):
            raise ValueError(f"Source passage missing from PDF page {page}")
    print("Verified the PDF fingerprint and both page-specific source passages.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Check the cited passages using Poppler pdftotext.")
    parser.add_argument("pdf", nargs="?", type=Path, help="local copy of the cited PDF")
    args = parser.parse_args()
    if args.pdf:
        verify(args.pdf)
    else:
        request = Request(PDF_URL, headers={"User-Agent": "Scientific catalog source check/1.0"})
        with urlopen(request, timeout=45) as response, tempfile.TemporaryDirectory() as tmp:
            local = Path(tmp) / "source.pdf"
            local.write_bytes(response.read())
            verify(local)
