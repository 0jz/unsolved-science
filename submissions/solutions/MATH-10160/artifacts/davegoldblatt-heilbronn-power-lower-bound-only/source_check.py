"""Improving lower and upper bounds for the Heilbronn triangle problem.

The preprint claims a power-gain lower bound with an explicit but extremely small exponent (Section 8). The upper bound is only surveyed. The source shows no peer review.

Lower-bound part, attributed to the preprint (Theorem 1.1, dated Sept 25, 2026): show there are absolute constants η, c1 > 0 and n0 such that for every n ≥ n0 some n points in the unit square have every triangle of area at least c1·n^(−2+η). Success means the gain over n^−2 is a fixed power of n, enough to contradict (1.1) at ε = η/2. The upper-bound part stays open as a separate item: improve on the cited Δ(n) ≪_ε n^(−7/6+ε) bound, which this preprint does not address.

A construction with minimum triangle area n^−2 times a polylogarithmic factor fails as a solution. Such a bound is still consistent with (1.1) for every ε > 0, so it does not give the power improvement that Theorem 1.1 claims.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-improvement-in-the-Heilbronn-triangle-lower-bound-September-25-2026/main.pdf'
PDF_SHA256 = 'e43687a84b82e23fd73f8025d8d8c91e7fee91c8ceead9bc41502b0595f09f0a'
EVIDENCE = [(1, 'every triangle they determine has area at least'), (2, 'Cohen, Pohoata and Zakharov developed new incidence-geometric approaches')]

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
