#!/usr/bin/env python3
"""Offline verifier for Unsolved Science content-addressed / Ed25519 certificates.

Verifies:
  1. `payload_sha256` matches SHA-256 of canonical JSON of the certificate body.
  2. If `signature` is present (Ed25519), verifies the cryptographic signature against
     `public_key_ed25519` (or an explicitly supplied `--public-key` hex string).
  3. If unsigned (`signature_scheme` starts with 'none'), reports content-hash validity
     distinctly from cryptographic signing so unsigned hashes are never mistaken for
     signed attestations.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import submission_lib as sl  # noqa: E402

ENVELOPE_KEYS = frozenset({"payload_sha256", "signature_scheme", "public_key_ed25519", "signature"})


def verify_certificate(cert: dict[str, Any], expected_public_key_hex: str | None = None) -> tuple[bool, bool, str]:
    """Return (valid, cryptographically_signed, message) for one certificate dict."""
    if not isinstance(cert, dict):
        return False, False, "certificate is not a JSON object"
    if cert.get("schema") != "unsolved.science/certificate/v2":
        return False, False, f"unexpected schema: {cert.get('schema')!r}"
    claimed = str(cert.get("payload_sha256") or "")
    if not claimed:
        return False, False, "missing payload_sha256"

    body = {k: v for k, v in cert.items() if k not in ENVELOPE_KEYS}
    actual = sl.sha256_hex(sl.canonical_json(body))
    if actual != claimed:
        return False, False, f"payload_sha256 mismatch (expected {actual}, got {claimed})"

    scheme = str(cert.get("signature_scheme") or "")
    if scheme.startswith("none") or not cert.get("signature"):
        return True, False, "valid SHA-256 content hash (unsigned)"

    pub_hex = (expected_public_key_hex or str(cert.get("public_key_ed25519") or "")).strip()
    if not pub_hex:
        return False, False, "signed certificate missing public_key_ed25519"
    if expected_public_key_hex and cert.get("public_key_ed25519") and cert["public_key_ed25519"] != expected_public_key_hex:
        return False, False, "certificate public_key_ed25519 does not match expected public key"

    try:
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
    except ImportError:
        return False, False, "Ed25519 verification requires the 'cryptography' package"

    try:
        pub = Ed25519PublicKey.from_public_bytes(bytes.fromhex(pub_hex))
        pub.verify(bytes.fromhex(str(cert["signature"])), claimed.encode("utf-8"))
    except Exception as exc:
        return False, False, f"Ed25519 signature verification failed: {exc}"

    return True, True, "valid SHA-256 content hash + Ed25519 signature"


def verify_leaderboard_file(path: pathlib.Path, expected_public_key_hex: str | None = None) -> tuple[int, int, list[str]]:
    """Verify every certificate in a leaderboard.json file. Returns (total, signed, errors)."""
    data = json.loads(path.read_text(encoding="utf-8"))
    pub = expected_public_key_hex or (data.get("certificates") or {}).get("public_key_ed25519")
    total = 0
    signed = 0
    errors: list[str] = []
    for contributor in data.get("contributors", []):
        handle = contributor.get("handle", "?")
        for idx, rec in enumerate(contributor.get("verified_baselines", [])):
            cert = rec.get("certificate")
            if not isinstance(cert, dict):
                continue
            total += 1
            ok, is_signed, msg = verify_certificate(cert, expected_public_key_hex=pub)
            if is_signed:
                signed += 1
            if not ok:
                errors.append(f"{handle}[{idx}] ({rec.get('problem_id', '?')}): {msg}")
    return total, signed, errors


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify Unsolved Science certificate hashes and Ed25519 signatures.")
    ap.add_argument("path", type=pathlib.Path, help="Path to leaderboard.json or a single certificate JSON file")
    ap.add_argument("--public-key", default=None, help="Optional expected Ed25519 public key (hex)")
    args = ap.parse_args()

    raw = json.loads(args.path.read_text(encoding="utf-8"))
    if isinstance(raw, dict) and "contributors" in raw:
        total, signed, errors = verify_leaderboard_file(args.path, expected_public_key_hex=args.public_key)
        if errors:
            for e in errors[:20]:
                print(f"[FAIL] {e}", file=sys.stderr)
            print(f"Verified {total} certificate(s): {len(errors)} FAILED", file=sys.stderr)
            return 1
        print(f"OK: {total} certificate(s) verified ({signed} Ed25519-signed, {total - signed} unsigned SHA-256 only).")
        return 0

    ok, is_signed, msg = verify_certificate(raw, expected_public_key_hex=args.public_key)
    print(f"{'OK' if ok else 'FAIL'}: {msg} (signed={is_signed})")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
