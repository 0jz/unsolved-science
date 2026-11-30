#!/usr/bin/env python3
"""Unit tests for scripts/zenodo_publish.py (bundle, metadata, dry-run, mocked API)."""
from __future__ import annotations

import io
import json
import os
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import zenodo_publish as zp  # noqa: E402

PHYS = "PHYS-0005"
FIXED_SHA = "df56b644b007938e6fcf9e2e231ba90e5e23239c"


class FakeHTTP:
    """Minimal Zenodo API stand-in used by the mocked deposit tests."""

    def __init__(self, deposition_id: int = 99, doi: str = "10.5072/zenodo.99") -> None:
        self.deposition_id = deposition_id
        self.doi = doi
        self.calls: list[dict[str, object]] = []
        self.published = False

    def __call__(
        self,
        method: str,
        url: str,
        *,
        headers: dict[str, str] | None = None,
        body: bytes | None = None,
        content_type: str | None = None,
        token: str | None = None,
        timeout: int = 60,
    ) -> tuple[int, object]:
        assert token, "token must be sent as a Bearer credential, not omitted"
        assert "access_token=" not in url, "token must not appear in the URL"
        if token and token in url:
            raise AssertionError("token leaked into the request URL")
        self.calls.append(
            {
                "method": method.upper(),
                "url": url,
                "content_type": content_type,
                "body_len": len(body) if body is not None else 0,
                "has_token": bool(token),
            }
        )
        method_u = method.upper()
        if method_u == "POST" and url.rstrip("/").endswith("depositions"):
            host = "https://sandbox.zenodo.org" if "sandbox.zenodo.org" in url else "https://zenodo.org"
            return 201, {
                "id": self.deposition_id,
                "links": {
                    "html": f"{host}/uploads/{self.deposition_id}",
                    "bucket": f"{host}/api/files/bucket{self.deposition_id}",
                },
                "metadata": {"prereserve_doi": {"doi": self.doi}},
            }
        if method_u == "PUT" and "/api/files/" in url:
            return 201, {"id": "file-1", "filename": url.rsplit("/", 1)[-1]}
        if method_u == "PUT" and f"/deposit/depositions/{self.deposition_id}" in url:
            return 200, {
                "id": self.deposition_id,
                "links": {"html": f"https://sandbox.zenodo.org/uploads/{self.deposition_id}"},
                "metadata": {"prereserve_doi": {"doi": self.doi}},
            }
        if method_u == "POST" and url.endswith(f"/{self.deposition_id}/actions/publish"):
            self.published = True
            return 202, {
                "id": self.deposition_id,
                "doi": self.doi,
                "links": {
                    "html": f"https://sandbox.zenodo.org/records/{self.deposition_id}",
                    "latest_html": f"https://sandbox.zenodo.org/records/{self.deposition_id}",
                },
            }
        raise AssertionError(f"unexpected {method_u} {url}")


def _build_phys(output_dir: Path, sha: str = FIXED_SHA) -> dict:
    payload = zp.load_verified(ROOT)
    entries = zp.select_entries(payload, PHYS, False)
    return zp.build_bundle(
        ROOT,
        entries,
        sha=sha,
        all_verified=False,
        release_tag=None,
        output_dir=output_dir,
    )


class BundleTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.out = Path(self._tmp.name)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_phys_0005_bundle_contains_record_and_artifacts(self) -> None:
        bundle = _build_phys(self.out)
        zip_path = Path(bundle["zip_path"])
        self.assertTrue(zip_path.is_file())
        self.assertTrue(Path(bundle["metadata_path"]).is_file())
        self.assertTrue((self.out / "README.md").is_file())
        prefix = bundle["slug"]
        self.assertTrue(prefix.startswith("PHYS-0005-"))
        with zipfile.ZipFile(zip_path) as zf:
            names = zf.namelist()
        joined = "\n".join(names)
        self.assertIn(f"{prefix}/nathanielshorb-sharp-spherical-wall-bound.json", names)
        self.assertIn(f"{prefix}/PHYS0005SharpWall.lean", names)
        self.assertIn(f"{prefix}/phys0005_sharp_wall_bound.py", names)
        self.assertIn(f"{prefix}/README.md", names)
        self.assertIn(f"{prefix}/metadata.json", names)
        self.assertIn(f"{prefix}/verified-entry.json", names)
        self.assertNotIn("jakeybakeypants", joined)
        self.assertNotIn("ihatesas", joined)
        self.assertEqual(names, sorted(names))

    def test_zip_is_deterministic(self) -> None:
        first = _build_phys(self.out / "a")
        second = _build_phys(self.out / "b")
        self.assertEqual(first["sha256"], second["sha256"])
        self.assertEqual(
            Path(first["zip_path"]).read_bytes(),
            Path(second["zip_path"]).read_bytes(),
        )

    def test_unknown_problem_id_fails_cleanly(self) -> None:
        payload = zp.load_verified(ROOT)
        with self.assertRaises(zp.ZenodoPublishError) as ctx:
            zp.select_entries(payload, "PHYS-DOES-NOT-EXIST", False)
        self.assertIn("PHYS-DOES-NOT-EXIST", str(ctx.exception))
        self.assertIn("verified.json", str(ctx.exception))

    def test_all_verified_release_bundle(self) -> None:
        payload = zp.load_verified(ROOT)
        entries = zp.select_entries(payload, None, True)
        self.assertGreaterEqual(len(entries), 2)
        bundle = zp.build_bundle(
            ROOT,
            entries,
            sha=FIXED_SHA,
            all_verified=True,
            release_tag="v1.0.0-test",
            output_dir=self.out,
        )
        self.assertTrue(bundle["slug"].startswith("unsolved-science-verified-"))
        self.assertEqual(bundle["metadata"]["upload_type"], "dataset")
        self.assertIn("v1.0.0-test", bundle["title"])
        with zipfile.ZipFile(bundle["zip_path"]) as zf:
            names = zf.namelist()
        self.assertTrue(any(name.endswith("/verified.json") or name.endswith("verified.json") for name in names))
        self.assertTrue(any("PHYS-0005/" in name for name in names))
        problem_ids = {e["problem_id"] for e in entries}
        for pid in ("PHYS-0005", "CS-0001", "HLTH-0001"):
            if pid in problem_ids:
                self.assertTrue(any(f"/{pid}/" in f"/{n}" or n.startswith(f"{bundle['slug']}/{pid}/") for n in names), pid)


class MetadataTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.bundle = _build_phys(Path(self._tmp.name))
        self.metadata = self.bundle["metadata"]

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_required_fields_and_license(self) -> None:
        zp.validate_metadata(self.metadata)
        self.assertEqual(self.metadata["license"], "cc-by-4.0")
        self.assertEqual(self.metadata["access_right"], "open")
        self.assertEqual(self.metadata["upload_type"], "publication")
        self.assertEqual(self.metadata["publication_type"], "technicalnote")
        self.assertIn("PHYS-0005", self.metadata["title"])
        self.assertIn("PHYS-0005", self.metadata["description"])

    def test_creators_credit_contributor_and_collective(self) -> None:
        names = [c["name"] for c in self.metadata["creators"]]
        self.assertIn("NathanielShorb", names)
        self.assertIn(zp.COLLECTIVE_NAME, names)
        self.assertEqual(names[-1], zp.COLLECTIVE_NAME)
        self.assertGreaterEqual(len(names), 2)

    def test_related_identifiers_include_verified_page_and_commit(self) -> None:
        identifiers = {item["identifier"] for item in self.metadata["related_identifiers"]}
        self.assertIn("https://unsolvedscience.org/verified/", identifiers)
        self.assertIn(f"https://github.com/Okidoki9903/unsolved-science/commit/{FIXED_SHA}", identifiers)
        self.assertIn("https://unsolvedscience.org/problems/#PHYS-0005", identifiers)
        self.assertIn("10.1088/0264-9381/11/5/001", identifiers)
        schemes = {item["identifier"]: item["scheme"] for item in self.metadata["related_identifiers"]}
        self.assertEqual(schemes["10.1088/0264-9381/11/5/001"], "doi")

    def test_no_personal_maintainer_attribution(self) -> None:
        blob = json.dumps(self.metadata, ensure_ascii=False).lower()
        for needle in zp.FORBIDDEN_ATTRIBUTION:
            self.assertNotIn(needle, blob)
        self.assertNotIn("maintainers@unsolved.science", blob)
        self.assertNotIn("Unsolved Maintainer", json.dumps(self.metadata))


class DryRunAndTokenTests(unittest.TestCase):
    def test_dry_run_phys_0005_makes_no_network_calls(self) -> None:
        def boom(*_args, **_kwargs):
            raise AssertionError("dry-run must not perform any HTTP requests")

        with tempfile.TemporaryDirectory() as tmp:
            env = {k: v for k, v in os.environ.items() if k != "ZENODO_TOKEN"}
            with mock.patch.dict(os.environ, env, clear=True):
                code = zp.main(
                    [
                        "--problem-id",
                        PHYS,
                        "--dry-run",
                        "--commit",
                        FIXED_SHA,
                        "--root",
                        str(ROOT),
                        "--output-dir",
                        tmp,
                    ],
                    http_request=boom,
                )
            self.assertEqual(code, 0)
            result = json.loads((Path(tmp) / "zenodo-result.json").read_text(encoding="utf-8"))
            self.assertTrue(result["dry_run"])
            self.assertTrue(Path(result["zip_path"]).is_file())
            self.assertIsNone(result["doi"])

    def test_missing_token_errors_when_not_dry_run(self) -> None:
        env = {k: v for k, v in os.environ.items() if k != "ZENODO_TOKEN"}
        with tempfile.TemporaryDirectory() as tmp:
            buf = io.StringIO()
            with mock.patch.dict(os.environ, env, clear=True):
                with mock.patch("sys.stderr", buf):
                    code = zp.main(
                        [
                            "--problem-id",
                            PHYS,
                            "--sandbox",
                            "--draft-only",
                            "--commit",
                            FIXED_SHA,
                            "--root",
                            str(ROOT),
                            "--output-dir",
                            tmp,
                        ]
                    )
            self.assertEqual(code, 1)
            err = buf.getvalue()
            self.assertIn("ZENODO_TOKEN", err)
            self.assertIn("--dry-run", err)

    def test_dry_run_succeeds_without_token(self) -> None:
        env = {k: v for k, v in os.environ.items() if k != "ZENODO_TOKEN"}
        with tempfile.TemporaryDirectory() as tmp:
            with mock.patch.dict(os.environ, env, clear=True):
                code = zp.main(
                    [
                        "--problem-id",
                        PHYS,
                        "--dry-run",
                        "--commit",
                        FIXED_SHA,
                        "--root",
                        str(ROOT),
                        "--output-dir",
                        tmp,
                    ]
                )
            self.assertEqual(code, 0)


class MockedApiTests(unittest.TestCase):
    def test_draft_flow_create_upload_metadata_no_publish(self) -> None:
        fake = FakeHTTP()
        with tempfile.TemporaryDirectory() as tmp:
            with mock.patch.dict(os.environ, {"ZENODO_TOKEN": "test-token-sandbox"}):
                code = zp.main(
                    [
                        "--problem-id",
                        PHYS,
                        "--sandbox",
                        "--draft-only",
                        "--commit",
                        FIXED_SHA,
                        "--root",
                        str(ROOT),
                        "--output-dir",
                        tmp,
                    ],
                    http_request=fake,
                )
            self.assertEqual(code, 0)
            result = json.loads((Path(tmp) / "zenodo-result.json").read_text(encoding="utf-8"))
        methods = [c["method"] for c in fake.calls]
        self.assertEqual(methods, ["POST", "PUT", "PUT"])
        self.assertTrue(fake.calls[0]["url"].startswith(zp.ZENODO_SANDBOX))
        self.assertIn("/api/files/bucket", fake.calls[1]["url"])
        self.assertTrue(fake.calls[1]["body_len"] > 0)
        self.assertIn(f"/deposit/depositions/{fake.deposition_id}", fake.calls[2]["url"])
        self.assertFalse(fake.published)
        self.assertFalse(result["published"])
        self.assertEqual(result["environment"], "sandbox")
        self.assertEqual(result["doi"], fake.doi)
        self.assertIn("sandbox.zenodo.org", result["url"])

    def test_publish_flow_mints_doi(self) -> None:
        fake = FakeHTTP()
        with tempfile.TemporaryDirectory() as tmp:
            with mock.patch.dict(os.environ, {"ZENODO_TOKEN": "test-token-prod"}):
                code = zp.main(
                    [
                        "--problem-id",
                        PHYS,
                        "--publish",
                        "--commit",
                        FIXED_SHA,
                        "--root",
                        str(ROOT),
                        "--output-dir",
                        tmp,
                    ],
                    http_request=fake,
                )
            self.assertEqual(code, 0)
            result = json.loads((Path(tmp) / "zenodo-result.json").read_text(encoding="utf-8"))
        methods_urls = [(c["method"], c["url"]) for c in fake.calls]
        self.assertEqual(methods_urls[0][0], "POST")
        self.assertTrue(methods_urls[0][1].startswith(zp.ZENODO_PROD))
        self.assertEqual(methods_urls[-1][0], "POST")
        self.assertTrue(str(methods_urls[-1][1]).endswith("/actions/publish"))
        self.assertTrue(fake.published)
        self.assertTrue(result["published"])
        self.assertEqual(result["environment"], "production")
        self.assertEqual(result["doi"], fake.doi)
        self.assertIn("records/", result["url"])


class ReferenceParsingTests(unittest.TestCase):
    def test_doi_and_arxiv_parsing(self) -> None:
        doi = zp.related_identifier_from_reference("https://doi.org/10.1088/0264-9381/11/5/001")
        self.assertEqual(doi["scheme"], "doi")
        self.assertEqual(doi["identifier"], "10.1088/0264-9381/11/5/001")
        arxiv = zp.related_identifier_from_reference("https://arxiv.org/abs/gr-qc/0009013")
        self.assertEqual(arxiv["scheme"], "arxiv")
        self.assertIn("gr-qc/0009013", arxiv["identifier"])


if __name__ == "__main__":
    unittest.main()
