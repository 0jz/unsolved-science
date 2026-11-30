"""Zariski multiplicity conjecture on the topological equisingularity and equimultiplicity of...

The preprint claims one unequal-multiplicity pair (2 versus 3) in a single unminimized dimension divisible by eight, plus negative answers to the right-equivalence and Arnold corank variants. The excerpt does not show the family version resolved or any low-dimensional counterexample. The packet shows no peer review or independent confirmation.

Scope the task to the pair version in Theorem 1.1. Exhibit an integer N > 3 divisible by eight and reduced polynomials f1, f2 with real coefficients, weighted homogeneous for positive rational weights, each with an isolated critical point at the origin, whose multiplicities at 0 are two and three. Also exhibit a homeomorphism of neighborhoods of 0 in C^N that fixes the origin and carries V(f1) to V(f2). Success is a verified pair with unequal multiplicities together with this ambient homeomorphism. The ambient dimension need not be minimal.

A proposed pair in which one germ is smooth is rejected, because by the A'Campo–Lê theorem cited on page 1 a reduced germ ambiently homeomorphic to a smooth one is smooth. A pair of reduced plane curves is likewise rejected, since embedded topology determines their multiplicity; a valid witness needs both multiplicities at least two in higher ambient dimension.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ambiently-homeomorphic-isolated-hypersurfaces-of-multiplicities-two-and-three-September-24-2026/paper.pdf'
PDF_SHA256 = 'ce7e450c32aa20ca778333f1b7fc2ec0df51041f8fc6dd78e4d48d1f5de1b73d'
EVIDENCE = [(1, 'We give a negative answer to the embedded Zariski multiplicity conjecture'), (2, 'must be distinguished from multiplicity in a family')]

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
