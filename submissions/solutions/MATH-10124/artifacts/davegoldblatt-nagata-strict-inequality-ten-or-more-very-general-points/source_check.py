"""Nagata's conjecture on curves, specifically the minimal degree required for a plane algebraic curve...

The excerpt credits Nagata with the square cases r ≥ 16. The preprint claims the strict nonhomogeneous inequality for all r ≥ 10 over C. The excerpt gives only this inequality, not the exact least degree for a given multiplicity vector, and shows no peer review.

Record the claim of Theorem 1.1 (PDF page 1): for each integer r ≥ 10 there is a countable union E_r of proper Zariski-closed subsets of the space of r distinct points of the complex projective plane, with nonempty complement, such that for every tuple outside E_r the following holds. Every nonzero effective plane curve C of degree d ≥ 1, possibly reducible or nonreduced, with multiplicity at least m_i ≥ 0 at p_i satisfies d·sqrt(r) > m_1+...+m_r. Success means the strict inequality with one exceptional set E_r serving all degrees and all multiplicity vectors at once. Attribute it to the dated preprint as a reported, not independently certified, result.

At r = 9 a nonzero cubic passes through any nine points. With d = 3 and all m_i = 1 this gives d·sqrt(r) = 9 = m_1+...+m_9, so the strict inequality fails and the range must start at r = 10. The excerpt credits Nagata with the cases where r is a perfect square at least 16. A check confined to those r therefore does not test the preprint's new claim; the distinguishing cases include r = 10 through 15 and every nonsquare r.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nagatas-Conjecture-for-Plane-Curves-September-23-2026/main.pdf'
PDF_SHA256 = '42a8897d121e2fc0bff7fe5582ea60b4b2304d706658293fb380166f46c56879'
EVIDENCE = [(1, 'at nine points a nonzero cubic always exists'), (1, 'chosen simultaneously for all degrees and multiplicity vectors')]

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
