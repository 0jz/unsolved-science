"""Erdős conjecture on arithmetic progressions that if the sum of the reciprocals of the members of a...

The preprint claims a full proof via an all-length summable density bound, plus a Ramsey corollary W_r(k) <= exp(A_k(2+log r)^{A_k}). Its correctness awaits independent verification.

Status audit: the claimed proof covers every set A of positive integers with sum_{a in A} 1/a = infinity, and claims nonconstant k-term progressions for every finite k. The route is Theorem 1.1: for each fixed k >= 3, r_k(N) <= C_k N exp(-c_k (log N)^{eps_k}) for N >= 2. The reciprocal sum over each dyadic block [2^m, 2^{m+1}) is at most 2^{-m} r_k(2^m), and the sum of these bounds over m is finite. Success for reviewers means verifying Theorem 1.1 for each fixed k. The constants may depend on k, the exponent eps_k is not optimized, and no improvement of the three-term exponent is claimed.

Suppose the input bound were only of the form N/(log log N)^{c_k}, a saving in log log N. Then the dyadic terms behave like (log m)^{-c_k}, whose sum diverges. Such a bound does not prove the card; the preprint says this explicitly about the inverse-theorem savings.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf'
PDF_SHA256 = '481eaf7730dc4d581e5270cc4d514c6ee2ec386d5af643cf914e20b4d00c59be'
EVIDENCE = [(4, 'summing the density bound over dyadic intervals'), (6, 'saving in log log N does not give the dyadic summability')]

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
