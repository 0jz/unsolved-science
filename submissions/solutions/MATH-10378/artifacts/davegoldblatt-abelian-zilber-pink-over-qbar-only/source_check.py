"""Zilber–Pink conjecture that if X is a mixed Shimura variety or semiabelian variety defined over...

The preprint (unrefereed) claims the abelian-over-Q-bar case of Zilber–Pink, the non-density Theorem 1.2, and the finite-rank Corollary 1.3. The semiabelian, mixed Shimura, and over-C cases and effective bounds remain open.

Scope the claimed result to Theorem 1.1. Inputs: a number field K, an abelian variety A/K, and an irreducible X contained in A over K-bar. Conclusion: X has only finitely many maximal atypical subvarieties in S = <X>_sp, with no simplicity, endomorphism, or CM hypothesis on A. Record as still open relative to the card: the semiabelian case, the mixed Shimura case, and abelian varieties over C not defined over a number field. Also record that no effective or uniform bound on the number of maximal atypical subvarieties is given.

A subvariety of an algebraic torus G_m^n is semiabelian, so it falls under the card's statement. It is not covered by Theorem 1.1, which concerns only torsion cosets in abelian varieties. The same holds for a subvariety of an elliptic curve power E^n where E has transcendental j-invariant, since E is not defined over a number field.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/paper.pdf'
PDF_SHA256 = '53e8f20495ac61681db3f19f43358f621c90f53ca6c18cc4d6f83f32e9959014'
EVIDENCE = [(2, 'every abelian variety A/K, and every irreducible subvariety'), (2, 'it gives no effective or uniform bound for the number')]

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
