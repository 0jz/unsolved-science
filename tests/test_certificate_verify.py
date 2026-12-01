#!/usr/bin/env python3
"""Tests for offline certificate verification and data-drift documentation (Phase 4.3)."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import verify_certificate as vc  # noqa: E402


class CertificateVerifyTests(unittest.TestCase):
    def test_unsigned_certificate_passes_hash_and_reports_unsigned(self) -> None:
        signer = bc.Signer()
        cert = signer.certificate({"handle": "alice", "problem_id": "CS-0001", "role": "milestone"})
        ok, signed, msg = vc.verify_certificate(cert)
        self.assertTrue(ok, msg)
        self.assertFalse(signed)
        self.assertIn("unsigned", msg)

    def test_tampered_certificate_fails_hash_check(self) -> None:
        signer = bc.Signer()
        cert = signer.certificate({"handle": "alice", "problem_id": "CS-0001", "role": "milestone"})
        cert["handle"] = "mallory"
        ok, signed, msg = vc.verify_certificate(cert)
        self.assertFalse(ok)
        self.assertFalse(signed)
        self.assertIn("mismatch", msg)

    def test_committed_leaderboard_certificates_verify_cleanly(self) -> None:
        total, signed, errors = vc.verify_leaderboard_file(ROOT / "web" / "data" / "leaderboard.json")
        self.assertEqual(errors, [])
        self.assertGreaterEqual(total, 0)

    def test_web_data_readme_documents_live_rebuild_vs_snapshots(self) -> None:
        readme = (ROOT / "web" / "data" / "README.md").read_text(encoding="utf-8")
        self.assertIn("deploy.yml", readme)
        self.assertIn("build_community.py", readme)
        self.assertIn("verify_certificate.py", readme)


if __name__ == "__main__":
    unittest.main()
