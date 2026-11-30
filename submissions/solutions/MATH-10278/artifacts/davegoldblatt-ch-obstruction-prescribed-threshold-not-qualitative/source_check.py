"""Shelah's eventual categoricity conjecture

Unrefereed preprint. It proves a CH counterexample to the prescribed-threshold transfer and conditional ZFC-nonprovability of that form (Corollary 6.1). It is explicitly compatible with the card's qualitative conjecture. The excerpt does not establish whether the card is open or settled.

Record the status per the preprint's Theorem 1.1, assuming CH. There is an abstract elementary class K in a countable finitary relational language with LS(K) = ℵ0. K has at least two nonisomorphic models of size ℶ_{ω2} = H(K), and K is categorical in every μ ≥ Λ = ℶ_{(2^{ℵ1})^+}. Corollary 6.1 gives conditional nonprovability in ZFC of the prescribed-threshold form, assuming ZFC is consistent. Form (1.2) assumes no amalgamation, joint embedding, tameness, or absence of maximal models. For the card, the theorem yields only one constraint, under CH: any valid μ(ℵ0) must be at least ℶ_{ω2}, since otherwise K is a counterexample. This source does not establish the card's overall status.

Assume CH and use the card's strict 'above' wording. Any μ(ℵ0) < ℶ_{ω2} is refuted by K: K is categorical in Λ^+, which is above μ(ℵ0), but not in ℶ_{ω2}, which is also above μ(ℵ0). Any μ(ℵ0) ≥ Λ is not refuted by K, since K is categorical in every cardinal ≥ Λ. For μ(ℵ0) in [ℶ_{ω2}, Λ), Theorem 1.1 as stated does not decide the matter. Its failure sits exactly at H(K), and the excerpt says nothing about K's categoricity strictly between H(K) and Λ.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-CH-Obstruction-to-a-Prescribed-Categoricity-Threshold-September-24-2026/paper.pdf'
PDF_SHA256 = '328d494bf2f1938f3a6c61fd892863f95b04e5e182666d5ef708edae49cf1ecb'
EVIDENCE = [(1, 'The exact formulation, with both endpoints included'), (2, 'the obstruction is compatible with qualitative eventual categoricity')]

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
