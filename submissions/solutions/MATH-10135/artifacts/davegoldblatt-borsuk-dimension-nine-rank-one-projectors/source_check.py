"""Borsuk's problem on upper and lower bounds for the number of smaller-diameter subsets needed to...

The preprint claims Borsuk's assertion fails in dimension nine, and by corollary in all d ≥ 9, via one compact infinite set. It does not give the least failing dimension, the exact value of b(X), or general bounds on the Borsuk number. The packet shows no peer review or independent confirmation.

Scope the task to Theorem 1.1: take X to be the set of matrices uu^T for unit vectors u in R^4, inside the nine-dimensional trace-one affine hyperplane of real symmetric 4×4 matrices with the Frobenius metric. Show X has diameter √2 and that no ten subsets of diameter strictly less than √2 cover it. Success is the non-existence of a ten-piece cover of the full compact set, hence failure of the d+1 bound for d = 9, which Corollary 7.1 extends to every d ≥ 9.

A cover of X by eleven sets of diameter below √2 would not contradict Theorem 1.1. The theorem excludes only ten-piece covers, and the paper states it does not determine b(X). Likewise, a proof that Borsuk's assertion fails in some dimension below nine would not contradict it, since the paper states it does not determine the smallest dimension in which the assertion fails.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026/paper.pdf'
PDF_SHA256 = 'e7ffa6f812d97395aa7794f4dc0f394ea36f24b00ced0acad29157c4c3bcca87'
EVIDENCE = [(2, 'cannot be covered by ten subsets of diameter'), (2, 'The theorem does not determine the smallest')]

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
