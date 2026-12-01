#!/usr/bin/env python3
"""Offline unit tests for Wikipedia and OpenAlex importer quality guards (audit item 13)."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import ingest_massive as im  # noqa: E402


SAMPLE_WIKITEXT = """
== Number theory ==
* [[Goldbach's conjecture]]: Every even integer greater than 2 is the sum of two prime numbers.
* [[Twin prime conjecture]]: Are there infinitely many twin primes (pairs of primes differing by 2)?

== Problems solved since 1995 ==
=== 2020s ===
* Bunkbed conjecture (Gladkov, Pak, Zimin, 2025) — disproved via explicit counterexample graph.
* Kahn–Kalai conjecture (Park–Pham, 2022) — proved using the spread lemma and thresholds.
=== 2010s ===
* Disproof of the Connes embedding problem (Ji, Natarajan, Vidick, Wright, Yuen, 2020) via MIP* = RE.

== Geometry ==
* [[Inscribed square problem]]: Does every Jordan curve in the plane contain all four vertices of a square?
* Disproof of some old geometric conjecture: already disproved in 2019 in a published paper.
"""


class ImporterQualityGuardTests(unittest.TestCase):
    def test_wikipedia_skips_nested_subsections_under_solved_heading(self) -> None:
        parsed = im.parse_wikipedia_wikitext(SAMPLE_WIKITEXT)
        titles = [t for _, t, _ in parsed]
        self.assertIn("Goldbach's conjecture", titles)
        self.assertIn("Twin prime conjecture", titles)
        self.assertIn("Inscribed square problem", titles)
        # Nested === 2020s === and === 2010s === under == Problems solved since 1995 == must be skipped
        for t in titles:
            self.assertNotIn("Bunkbed", t)
            self.assertNotIn("Kahn", t)
            self.assertNotIn("Connes", t)
            self.assertNotIn("Disproof of", t)

    def test_solution_announcing_title_filter(self) -> None:
        for bad in (
            "A proof of Onsager's conjecture",
            "A Proof of CSP Dichotomy Conjecture",
            "A counterexample to the Hirsch Conjecture",
            "Disproof of the Jacobian conjecture for more than 2 dimensions",
            "Solution to an unsolved problem in diodes",
            "Resolution of Open Problem 8.1: Spectral Rigidity",
            "Refutation of the generalized conjecture on lattices",
        ):
            self.assertTrue(im.is_solution_announcing_title(bad), bad)

        for ok in (
            "Open problems in computational historical linguistics",
            "Grand challenges in organismal biology",
            "Resolution of the Expert Council: Open questions in therapy",
            "Is there a proof of the generalized conjecture?",
        ):
            self.assertFalse(im.is_solution_announcing_title(ok), ok)

    def test_reconstruct_openalex_abstract(self) -> None:
        inv = {
            "We": [0],
            "pose": [1],
            "an": [2],
            "open": [3],
            "problem": [4],
            "on": [5],
            "chromatic": [6],
            "thresholds.": [7],
        }
        self.assertEqual(
            im.reconstruct_openalex_abstract(inv),
            "We pose an open problem on chromatic thresholds.",
        )
        self.assertEqual(im.reconstruct_openalex_abstract(None), "")
        self.assertEqual(im.reconstruct_openalex_abstract({}), "")

    def test_ingest_massive_no_longer_emits_fake_template_sentence(self) -> None:
        src = (ROOT / "scripts" / "ingest_massive.py").read_text(encoding="utf-8")
        self.assertNotIn("Peer-reviewed open frontier", src)
        self.assertNotIn("Ready for anti-loophole formalization", src)


if __name__ == "__main__":
    unittest.main()
