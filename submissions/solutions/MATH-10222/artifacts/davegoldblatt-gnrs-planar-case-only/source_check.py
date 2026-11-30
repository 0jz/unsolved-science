"""The GNRS conjecture on whether minor-closed graph families have \ell_1 embeddings with bounded...

The preprint claims the planar case of GNRS with a universal constant. All non-planar proper minor-closed families are left open. The source shows no peer review.

Attributed to the preprint (Theorem 1.1): there is a universal constant C ≥ 1 such that for every finite connected planar graph with strictly positive real edge lengths, there is a map f into L1 of some measure space with d_G(x,y) ≤ ‖f(x) − f(y)‖_1 ≤ C·d_G(x,y). C must not depend on the number of vertices, the edge lengths, or the number of distance scales. The full GNRS item stays open: a uniform constant for each proper minor-closed family beyond the planar graphs.

The K5-minor-free graphs form a proper minor-closed family that contains K_{3,3}, which is not planar, so Theorem 1.1 does not cover it. A claim that this family is settled goes beyond the source.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Planar-Graph-Metrics-Embed-into-L1-with-Constant-Distortion-September-23-2026/paper.pdf'
PDF_SHA256 = '11b3a102e7333bf836a1317d774647394e580a5078027d1b9153a0b7fbc9e0e5'
EVIDENCE = [(2, 'This proves the planar case of the conjecture of Gupta'), (1, 'embeds into real L1 with a universal distortion bound')]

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
