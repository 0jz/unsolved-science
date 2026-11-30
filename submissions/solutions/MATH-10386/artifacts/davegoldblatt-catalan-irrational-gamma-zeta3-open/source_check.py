"""Are Euler's constant \gamma and Catalan's constant G irrational?

The preprint asserts only the irrationality of G (Theorem 1.1). It says nothing about γ, ζ(3), or any transcendence statement, and its result is unrefereed.

Split the card into separate parts. Part (a): irrationality of G = L(2, χ_{−4}). Its status is 'claimed proved' in the preprint's Theorem 1.1 (Sept 24, 2026, not peer reviewed). The claimed method is determinants Δ_N of size 48N built from moments that are rational combinations of 1, G and ζ(2), with the ζ(2) term cancelled. The other parts stay open and are untreated by this source: irrationality of Euler's γ, transcendence of γ, transcendence of G, and transcendence of ζ(3). Success on any remaining part means a proof about that specific constant.

Rivoal–Zudilin show that at least one of β(2), β(4), …, β(14) is irrational, later narrowed to β(2), …, β(10). That family result does not settle part (a), because it does not single out β(2). Likewise, Calegari's irrationality of the 2-adic analogue G₂ does not settle the real G.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Catalans-constant-is-irrational-September-24-2026/paper.pdf'
PDF_SHA256 = '4023d0344abceb79dc46a16380dac3a662193f9d4f23e6c340b2162068b04c0e'
EVIDENCE = [(1, 'Theorem 1.1. Catalan’s constant is irrational'), (1, 'family results guarantee irrational members without identifying the particular value')]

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
