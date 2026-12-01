#!/usr/bin/env python3
"""Tests for governance files, licenses, citation metadata, and /methodology/ page (Phase 4.1)."""
from __future__ import annotations

import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent


class GovernanceTests(unittest.TestCase):
    def test_required_governance_files_exist_and_are_nonempty(self) -> None:
        required = (
            "LICENSE",
            "LICENSE-DATA",
            "SECURITY.md",
            "CORRECTIONS.md",
            "RETRACTIONS.md",
            "CHANGELOG.md",
            "CITATION.cff",
            "web/methodology/index.html",
        )
        for rel in required:
            p = ROOT / rel
            self.assertTrue(p.is_file(), f"Missing governance file: {rel}")
            self.assertGreater(len(p.read_text(encoding="utf-8").strip()), 100, rel)

    def test_licenses_match_mit_and_cc_by_4(self) -> None:
        self.assertIn("MIT License", (ROOT / "LICENSE").read_text(encoding="utf-8"))
        self.assertIn("CC BY 4.0", (ROOT / "LICENSE-DATA").read_text(encoding="utf-8"))

    def test_citation_cff_has_required_fields(self) -> None:
        cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
        for key in ("cff-version:", "title:", "message:", "authors:", "repository-code:", "license: MIT"):
            self.assertIn(key, cff)

    def test_methodology_page_documents_evidence_ladder_and_policies(self) -> None:
        page = (ROOT / "web" / "methodology" / "index.html").read_text(encoding="utf-8")
        self.assertIn('data-page="methodology"', page)
        for token in (
            "machine_checked_solution",
            "machine_checked_partial",
            "formalized_known_result",
            "claimed_unverified",
            "resolved_elsewhere",
            "CORRECTIONS.md",
            "RETRACTIONS.md",
            "SECURITY.md",
        ):
            self.assertIn(token, page)


if __name__ == "__main__":
    unittest.main()
