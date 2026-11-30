"""Virasoro conjecture

The preprint claims a conditional transfer V(B) ⟹ V(P_B(E)) for rank ≥ 2, concerning the ordinary theory of each total space. It does not claim V(B) for any new base or the general conjecture. The packet shows no peer review or independent confirmation.

Scope the task to Theorem 1.1: let B be a smooth connected projective variety over C, E an algebraic vector bundle of rank r ≥ 2 on B, and X = P_B(E) the variety parametrizing one-dimensional subspaces of the fibers. Show that the full ordinary descendant Virasoro constraints on B imply the same constraints on X. These constraints cover every genus, each individual integral curve class, and all cohomology insertions including primitive and odd classes. No splitting, filtration or positivity assumption is placed on E. Success is the implication itself, which applies successively to towers of projective bundles once the constraints hold on the initial base. Constraints on varieties not obtained this way from a base already satisfying them are not addressed by this theorem.

If B has generically semisimple quantum cohomology, Section 1.1 says the conclusion already follows from Iritani–Koto combined with Givental–Teleman, so a verification restricted to such bases does not test the new claim. The distinguishing case is a base with nonsemisimple quantum cohomology, and even there the output is conditional on V(B).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Virasoro-Constraints-under-Projectivization-October-5-2026/virasoro-constraints-under-projectivization.pdf'
PDF_SHA256 = '573917aea43c708a8cbef22a209158e5d6ea0e9d71f7786967608483be4709e6'
EVIDENCE = [(2, 'need not split or admit a filtration by line bundles'), (3, 'also covers bases whose quantum cohomology is not semisimple')]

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
