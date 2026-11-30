"""Are infinite sequences of flips possible in dimensions greater than 3?

The preprint claims termination of existing sequences in dimension four only, for rational boundaries and one fixed nef b-divisor on globally Weil Q-factorial compact Kähler fourfolds. Higher dimensions and the existence of flips are not treated. The packet shows no peer review or independent confirmation.

Scope the task to Theorem 1.1 of the preprint. X0 is a normal irreducible globally Weil Q-factorial compact Kähler fourfold. B0 is an effective rational Weil divisor of finite support with coefficients in [0,1]. M is a fixed b-divisor represented by an analytically nef Q-Cartier divisor on a projective bimeromorphic normal compact Kähler model of X0. Assume K_{X0} + B0 + M_{X0} is Q-Cartier and (X0, B0 + M) is generalized log canonical. Consider a sequence X0 ⇢ X1 ⇢ X2 ⇢ ⋯ in which every X_i is again a normal irreducible globally Weil Q-factorial compact Kähler fourfold, B_i is the strict transform of B0, M_i is the trace of the same b-divisor, D_i = K_{X_i} + B_i + M_i is Q-Cartier, and every step is a projective small diagram (1.2) with the stated opposite ample signs. Success is showing every such sequence terminates, with no scaling rule or pseudo-effectivity assumption. Existence of the contractions and flips is not part of the claim.

An infinite sequence of flips in dimension five lies outside Theorem 1.1, whose hypotheses require every X_i to be a fourfold, so it would not contradict the theorem; this source does not address the card's question for dimensions above four. Inside dimension four, the theorem does not say whether a given flip exists; it says only that an existing sequence of the stated kind is finite.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Termination-of-generalized-log-canonical-flips-on-compact-Kahler-fourfolds-October-7-2026/termination-generalized-lc-kahler-fourfolds.pdf'
PDF_SHA256 = 'e0e35c0328f2caef0bdbfcdc30347da8c78e209515ff5bd112114ceed51a9e97'
EVIDENCE = [(1, 'does not assert the existence of all contractions or flips'), (2, 'effective rational Weil divisor of finite support with coefficients')]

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
