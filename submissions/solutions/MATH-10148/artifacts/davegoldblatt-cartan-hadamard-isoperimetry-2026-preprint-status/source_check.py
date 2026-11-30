"""Cartan–Hadamard conjecture

The preprint claims the full inequality (all n ≥ 2, all κ ≤ 0, finite-volume sets) and Euclidean equality rigidity for bounded sets. It also claims Faber–Krahn and Saint-Venant corollaries. It cites prior proofs by Kleiner (n = 3, with equality) and Croke (n = 4, Euclidean). Not addressed in the excerpt: the κ < 0 equality case and unbounded equality sets. No peer review or independent verification is established; this is a status record, not certification.

Record the preprint's Theorem 1.1 as a claimed, unrefereed result. Hypotheses: n ≥ 2, κ ≤ 0, (M^n, g) complete, simply connected and smooth with sec_g ≤ κ, and E measurable with finite volume and finite perimeter. Conclusion: P_g(E) ≥ I_{√−κ}(Vol_g(E)), i.e. at least the perimeter of the equal-volume ball in the curvature-κ space form; for κ = 0 this is n ω_n^{1/n} Vol^{(n−1)/n}. Theorem 1.2 adds Euclidean equality rigidity, which applies only when sec_g ≤ 0, E is bounded, and 0 < Vol_g(E).

An unbounded finite-volume set attaining equality in the Euclidean bound falls under Theorem 1.1 but outside Theorem 1.2, so its rigidity is not covered. Likewise, equality in the hyperbolic-model comparison (κ < 0) is not characterized in the excerpt. The stated rigidity also does not force the ambient manifold outside the equality region to be flat.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Generalized-Cartan-Hadamard-isoperimetry-and-Euclidean-equality-rigidity-September-23-2026/paper.pdf'
PDF_SHA256 = 'a7310d708fef81eaa14c96d4a420e39098858ee98e23201381ff5e86b584b29f'
EVIDENCE = [(2, 'applies to unbounded sets of finite volume'), (3, 'Boundedness and positive volume belong to the equality theorem')]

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
