#!/usr/bin/env python3
"""Regression tests for honest site copy (audit item 10)."""
from __future__ import annotations

import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEB = ROOT / "web"

FORBIDDEN_PHRASES = (
    "Verified breakthroughs",
    "Verified Breakthroughs",
    "Percées vérifiées",
    "anti-loophole audited",
    "each one ships with a verifier",
    "chacun a son vérificateur",
    "Machine-verified breakthroughs only",
)

CHECKED_FILES = (
    WEB / "index.html",
    WEB / "verified" / "index.html",
    WEB / "assets" / "app.js",
    WEB / "agent.txt",
    WEB / "llms.txt",
    ROOT / "scripts" / "build_community.py",
)


class HonestCopyTests(unittest.TestCase):
    def test_no_overstated_copy_phrases_remain(self) -> None:
        for path in CHECKED_FILES:
            text = path.read_text(encoding="utf-8")
            for phrase in FORBIDDEN_PHRASES:
                self.assertNotIn(phrase, text, f"Forbidden overstated copy {phrase!r} found in {path}")

    def test_verified_page_uses_machine_checked_and_review_chip(self) -> None:
        verified_html = (WEB / "verified" / "index.html").read_text(encoding="utf-8")
        self.assertIn("Machine-Checked Results", verified_html)

        app = (WEB / "assets" / "app.js").read_text(encoding="utf-8")
        styles = (WEB / "assets" / "styles.css").read_text(encoding="utf-8")
        self.assertIn('vf_title: "Machine-checked results."', app)
        self.assertIn('vf_solution: "Claim"', app)
        self.assertIn('vf_statement_unreviewed: "Statement not reviewed"', app)
        self.assertIn("function vfReviewChip(", app)
        self.assertIn(".vf-review-unreviewed", styles)


if __name__ == "__main__":
    unittest.main()
