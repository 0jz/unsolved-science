#!/usr/bin/env python3
"""DOI registry, /verified attach, and --sync-missing deduplication."""
from __future__ import annotations

import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import doi_registry as dois  # noqa: E402
import zenodo_publish as zp  # noqa: E402

PHYS = "PHYS-0005"
PHYS_DOI = "10.5281/zenodo.24686487"
PHYS_URL = "https://zenodo.org/record/24686487"
FIXED_SHA = "df56b644b007938e6fcf9e2e231ba90e5e23239c"


class RegistryUnitTests(unittest.TestCase):
    def test_default_registry_contains_official_phys_0005_doi(self) -> None:
        registry = dois.load_doi_registry(ROOT)
        rec = dois.lookup_doi(registry, PHYS)
        self.assertIsNotNone(rec)
        self.assertEqual(rec["doi"], PHYS_DOI)
        self.assertEqual(rec["doi_url"], PHYS_URL)
        self.assertEqual(rec["published"], "2026-11-30")
        self.assertEqual(rec["record_id"], 24686487)

    def test_missing_problem_ids_skip_registered_and_dedupe(self) -> None:
        registry = dois.default_registry()
        entries = [
            {"problem_id": "PHYS-0005"},
            {"problem_id": "CS-0001"},
            {"problem_id": "CS-0001"},
            {"problem_id": "HLTH-0001"},
            {"problem_id": ""},
        ]
        self.assertEqual(dois.missing_problem_ids(entries, registry), ["CS-0001", "HLTH-0001"])

    def test_attach_dois_only_when_present(self) -> None:
        registry = dois.default_registry()
        entries = [
            {"problem_id": "PHYS-0005", "title": "Warp bound"},
            {"problem_id": "CS-0001", "title": "Tensor"},
        ]
        dois.attach_dois_to_entries(entries, registry)
        self.assertEqual(entries[0]["doi"], PHYS_DOI)
        self.assertEqual(entries[0]["doi_url"], PHYS_URL)
        self.assertNotIn("doi", entries[1])
        self.assertNotIn("doi_url", entries[1])

    def test_record_and_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            registry = dois.empty_registry()
            dois.record_doi(
                registry,
                "CS-0001",
                doi="10.5281/zenodo.999",
                published="2026-11-30",
            )
            path = dois.save_doi_registry(root, registry)
            loaded = dois.load_doi_registry(root)
            self.assertEqual(loaded["entries"]["CS-0001"]["doi"], "10.5281/zenodo.999")
            self.assertEqual(loaded["entries"]["CS-0001"]["doi_url"], "https://zenodo.org/record/999")
            self.assertTrue(path.read_text(encoding="utf-8").endswith("\n"))

    def test_patch_verified_feed_is_idempotent(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            feed_dir = root / "web" / "data"
            feed_dir.mkdir(parents=True)
            payload = {
                "updated_at": "2026-11-30",
                "note": "test",
                "counts": {"total": 2, "lean4": 2, "machine": 0, "problems": 2},
                "entries": [
                    {"problem_id": "PHYS-0005", "submission_path": "a.json"},
                    {"problem_id": "CS-0001", "submission_path": "b.json"},
                ],
            }
            (feed_dir / "verified.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
            registry = dois.default_registry()
            self.assertTrue(dois.patch_verified_feed_dois(root, registry))
            self.assertFalse(dois.patch_verified_feed_dois(root, registry))
            patched = json.loads((feed_dir / "verified.json").read_text(encoding="utf-8"))
            self.assertEqual(patched["entries"][0]["doi"], PHYS_DOI)
            self.assertNotIn("doi", patched["entries"][1])


class SyncFakeHTTP:
    """Zenodo records + deposit stand-in for --sync-missing tests."""

    def __init__(
        self,
        *,
        existing: dict[str, dict] | None = None,
        doi_prefix: str = "10.5281/zenodo.",
        start_id: int = 1000,
    ) -> None:
        self.existing = existing or {}
        self.doi_prefix = doi_prefix
        self.next_id = start_id
        self.calls: list[dict[str, object]] = []
        self.published_ids: list[int] = []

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
        if token and token in url:
            raise AssertionError("token leaked into the request URL")
        self.calls.append({"method": method.upper(), "url": url, "body_len": len(body) if body else 0})
        method_u = method.upper()
        if method_u == "GET" and "/api/records" in url:
            hits = []
            for pid, rec in self.existing.items():
                if pid in url or (rec.get("doi") and rec["doi"] in url):
                    hits.append(
                        {
                            "id": rec.get("id", 1),
                            "doi": rec["doi"],
                            "metadata": {
                                "related_identifiers": [
                                    {"identifier": f"https://unsolvedscience.org/problems/#{pid}", "scheme": "url"}
                                ]
                            },
                            "links": {"html": rec.get("url") or f"https://zenodo.org/records/{rec.get('id', 1)}"},
                        }
                    )
            return 200, {"hits": {"hits": hits, "total": len(hits)}}
        if method_u == "GET" and "deposit/depositions" in url and "actions" not in url:
            # List (no trailing id) or a single deposition GET.
            return 200, []
        if method_u == "POST" and url.rstrip("/").endswith("depositions"):
            dep_id = self.next_id
            self.next_id += 1
            doi = f"{self.doi_prefix}{dep_id}"
            host = "https://sandbox.zenodo.org" if "sandbox.zenodo.org" in url else "https://zenodo.org"
            return 201, {
                "id": dep_id,
                "links": {"html": f"{host}/uploads/{dep_id}", "bucket": f"{host}/api/files/bucket{dep_id}"},
                "metadata": {"prereserve_doi": {"doi": doi}},
            }
        if method_u == "PUT" and "/api/files/" in url:
            return 201, {"id": "file-1"}
        if method_u == "PUT" and "/deposit/depositions/" in url:
            dep_id = int(url.rstrip("/").split("/")[-1])
            doi = f"{self.doi_prefix}{dep_id}"
            return 200, {"id": dep_id, "metadata": {"prereserve_doi": {"doi": doi}}}
        if method_u == "POST" and "/actions/publish" in url:
            dep_id = int(url.split("/")[-3])
            self.published_ids.append(dep_id)
            doi = f"{self.doi_prefix}{dep_id}"
            host = "https://sandbox.zenodo.org" if "sandbox.zenodo.org" in url else "https://zenodo.org"
            return 202, {
                "id": dep_id,
                "doi": doi,
                "links": {"html": f"{host}/records/{dep_id}", "latest_html": f"{host}/records/{dep_id}"},
            }
        raise AssertionError(f"unexpected {method_u} {url}")


def _copy_phys_tree(root: Path, problem_id: str = PHYS) -> dict:
    """Copy the real PHYS-0005 submission into a temp root and return its verified entry."""
    src_entry = next(e for e in zp.load_verified(ROOT)["entries"] if e["problem_id"] == PHYS)
    for key in ("submission_path", "proof_path"):
        src = ROOT / src_entry[key]
        dest = root / src_entry[key]
        dest.parent.mkdir(parents=True, exist_ok=True)
        if src.is_file():
            shutil.copy2(src, dest)
    # Also copy any sibling artifacts referenced by the submission.
    sub = json.loads((root / src_entry["submission_path"]).read_text(encoding="utf-8"))
    sub_dir = (root / src_entry["submission_path"]).parent
    src_sub_dir = (ROOT / src_entry["submission_path"]).parent
    for key in ("artifact_file", "proof_file"):
        rel = sub.get(key)
        if not rel:
            continue
        src = src_sub_dir / rel
        dest = sub_dir / rel
        if src.is_file():
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dest)
        elif src.is_dir():
            shutil.copytree(src, dest, dirs_exist_ok=True)
    entry = dict(src_entry)
    entry["problem_id"] = problem_id
    entry.pop("doi", None)
    entry.pop("doi_url", None)
    if problem_id != PHYS:
        # Keep using the PHYS-0005 files; only the showcase problem_id changes.
        pass
    feed = {
        "updated_at": "2026-11-30",
        "note": "test feed",
        "counts": {"lean4": 1, "machine": 0, "total": 1, "problems": 1},
        "entries": [entry],
    }
    feed_path = root / "web" / "data" / "verified.json"
    feed_path.parent.mkdir(parents=True, exist_ok=True)
    feed_path.write_text(json.dumps(feed, indent=2) + "\n", encoding="utf-8")
    return entry


def _write_feed(root: Path, entries: list[dict]) -> None:
    payload = {
        "updated_at": "2026-11-30",
        "note": "test feed",
        "counts": {
            "lean4": len(entries),
            "machine": 0,
            "total": len(entries),
            "problems": len({e["problem_id"] for e in entries}),
        },
        "entries": entries,
    }
    path = root / "web" / "data" / "verified.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


class SyncMissingTests(unittest.TestCase):
    def test_dry_run_on_real_repo_skips_phys_0005_and_writes_nothing(self) -> None:
        before = (ROOT / "web" / "data" / "dois.json").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            env = {k: v for k, v in os.environ.items() if k != "ZENODO_TOKEN"}
            with mock.patch.dict(os.environ, env, clear=True):
                code = zp.main(
                    [
                        "--sync-missing",
                        "--dry-run",
                        "--commit",
                        FIXED_SHA,
                        "--root",
                        str(ROOT),
                        "--output-dir",
                        tmp,
                        "--max-per-run",
                        "5",
                    ],
                    http_request=lambda *a, **k: (_ for _ in ()).throw(AssertionError("dry-run must not use the network")),
                )
            self.assertEqual(code, 0)
            result = json.loads((Path(tmp) / "zenodo-result.json").read_text(encoding="utf-8"))
        self.assertTrue(result["dry_run"])
        self.assertTrue(result["sync_missing"])
        self.assertNotIn(PHYS, result["missing"])
        self.assertNotIn(PHYS, result["planned"])
        self.assertGreaterEqual(len(result["missing"]), 1)
        self.assertLessEqual(len(result["planned"]), 5)
        self.assertLessEqual(len(result["planned"]), len(result["missing"]))
        self.assertEqual((ROOT / "web" / "data" / "dois.json").read_text(encoding="utf-8"), before)

    def test_missing_token_skips_sync_with_exit_zero(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            env = {k: v for k, v in os.environ.items() if k != "ZENODO_TOKEN"}
            buf = io.StringIO()
            with mock.patch.dict(os.environ, env, clear=True):
                with mock.patch("sys.stdout", buf):
                    code = zp.main(
                        [
                            "--sync-missing",
                            "--publish",
                            "--commit",
                            FIXED_SHA,
                            "--root",
                            str(ROOT),
                            "--output-dir",
                            tmp,
                        ]
                    )
            self.assertEqual(code, 0)
            result = json.loads((Path(tmp) / "zenodo-result.json").read_text(encoding="utf-8"))
        self.assertEqual(result["skipped"], "missing ZENODO_TOKEN")
        self.assertIn("ZENODO_TOKEN", buf.getvalue())

    def test_registry_dedup_does_not_remint(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            entry = _copy_phys_tree(root)
            dois.save_doi_registry(root, dois.default_registry())
            fake = SyncFakeHTTP()
            with mock.patch.dict(os.environ, {"ZENODO_TOKEN": "test-token"}):
                code = zp.main(
                    [
                        "--sync-missing",
                        "--publish",
                        "--commit",
                        FIXED_SHA,
                        "--root",
                        str(root),
                        "--output-dir",
                        str(Path(tmp) / "out"),
                        "--max-per-run",
                        "5",
                    ],
                    http_request=fake,
                )
            self.assertEqual(code, 0)
            result = json.loads((Path(tmp) / "out" / "zenodo-result.json").read_text(encoding="utf-8"))
            self.assertEqual(result["minted"], 0)
            self.assertEqual(result["planned"], [])
            self.assertFalse(any(c["method"] == "POST" and str(c["url"]).rstrip("/").endswith("depositions") for c in fake.calls))
            self.assertEqual(dois.lookup_doi(dois.load_doi_registry(root), PHYS)["doi"], PHYS_DOI)

    def test_existing_zenodo_record_is_reused_not_minted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            _copy_phys_tree(root, "CS-0001")
            # Feed problem_id is CS-0001, files are the PHYS-0005 bundle.
            dois.save_doi_registry(root, dois.empty_registry())
            known = "10.5281/zenodo.4242"
            fake = SyncFakeHTTP(existing={"CS-0001": {"doi": known, "id": 4242, "url": "https://zenodo.org/record/4242"}})
            with mock.patch.dict(os.environ, {"ZENODO_TOKEN": "test-token"}):
                code = zp.main(
                    [
                        "--sync-missing",
                        "--publish",
                        "--commit",
                        FIXED_SHA,
                        "--root",
                        str(root),
                        "--output-dir",
                        str(Path(tmp) / "out"),
                    ],
                    http_request=fake,
                )
            self.assertEqual(code, 0)
            result = json.loads((Path(tmp) / "out" / "zenodo-result.json").read_text(encoding="utf-8"))
            registry = dois.load_doi_registry(root)
        self.assertEqual(result["reused"], 1)
        self.assertEqual(result["minted"], 0)
        self.assertEqual(registry["entries"]["CS-0001"]["doi"], known)
        self.assertFalse(fake.published_ids)
        self.assertTrue(any(c["method"] == "GET" for c in fake.calls))
        self.assertFalse(any(str(c["url"]).endswith("/actions/publish") for c in fake.calls))

    def test_publish_mints_and_records_with_max_per_run_cap(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            first = _copy_phys_tree(root, "CS-0001")
            second = dict(first)
            second["problem_id"] = "HLTH-0001"
            third = dict(first)
            third["problem_id"] = "PHYS-0001"
            _write_feed(root, [first, second, third])
            dois.save_doi_registry(root, dois.empty_registry())
            fake = SyncFakeHTTP(start_id=5000)
            with mock.patch.dict(os.environ, {"ZENODO_TOKEN": "test-token-prod"}):
                code = zp.main(
                    [
                        "--sync-missing",
                        "--publish",
                        "--commit",
                        FIXED_SHA,
                        "--root",
                        str(root),
                        "--output-dir",
                        str(Path(tmp) / "out"),
                        "--max-per-run",
                        "2",
                    ],
                    http_request=fake,
                )
            self.assertEqual(code, 0)
            result = json.loads((Path(tmp) / "out" / "zenodo-result.json").read_text(encoding="utf-8"))
            registry = dois.load_doi_registry(root)
        self.assertEqual(result["minted"], 2)
        self.assertEqual(result["planned"], ["CS-0001", "HLTH-0001"])
        self.assertEqual(result["deferred"], ["PHYS-0001"])
        self.assertIn("CS-0001", registry["entries"])
        self.assertIn("HLTH-0001", registry["entries"])
        self.assertNotIn("PHYS-0001", registry["entries"])
        self.assertEqual(len(fake.published_ids), 2)
        self.assertTrue(registry["entries"]["CS-0001"]["doi"].startswith("10.5281/zenodo."))

    def test_draft_sync_does_not_write_the_registry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            _copy_phys_tree(root, "CS-0001")
            dois.save_doi_registry(root, dois.empty_registry())
            fake = SyncFakeHTTP(start_id=7)
            with mock.patch.dict(os.environ, {"ZENODO_TOKEN": "test-token"}):
                code = zp.main(
                    [
                        "--sync-missing",
                        "--draft-only",
                        "--sandbox",
                        "--commit",
                        FIXED_SHA,
                        "--root",
                        str(root),
                        "--output-dir",
                        str(Path(tmp) / "out"),
                    ],
                    http_request=fake,
                )
            self.assertEqual(code, 0)
            result = json.loads((Path(tmp) / "out" / "zenodo-result.json").read_text(encoding="utf-8"))
            registry = dois.load_doi_registry(root)
        self.assertEqual(result["minted"], 0)
        self.assertEqual(result["actions"][0]["action"], "drafted")
        self.assertEqual(registry.get("entries"), {})
        self.assertFalse(fake.published_ids)


class _GitResult:
    def __init__(self, code: int = 0, stderr: str = "", stdout: str = "") -> None:
        self.returncode = code
        self.stderr = stderr
        self.stdout = stdout


class FakeGit:
    """Scripted git runner for commit_registry_update retry tests."""

    def __init__(self, root: Path, push_failures: int = 0) -> None:
        self.root = Path(root)
        self.calls: list[list[str]] = []
        self.push_failures = push_failures
        self.pushes = 0
        path = self.root / "web" / "data" / "dois.json"
        self._main_registry = path.read_text(encoding="utf-8") if path.is_file() else ""

    def __call__(self, args, **_kwargs):
        self.calls.append(list(args))
        cmd = args[1] if len(args) > 1 else args[0]
        if cmd == "checkout":
            # Simulate `git checkout origin/main` restoring the registry file.
            path = self.root / "web" / "data" / "dois.json"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(self._main_registry, encoding="utf-8")
            return _GitResult(0)
        if cmd == "diff" and "--cached" in args:
            return _GitResult(1)  # dirty, proceed to commit
        if cmd == "push":
            self.pushes += 1
            if self.pushes <= self.push_failures:
                return _GitResult(1, stderr="! [rejected] HEAD -> main (fetch first)")
            # A successful push updates what origin/main would now contain.
            path = self.root / "web" / "data" / "dois.json"
            if path.is_file():
                self._main_registry = path.read_text(encoding="utf-8")
            return _GitResult(0)
        return _GitResult(0)


class RegistryPushRetryTests(unittest.TestCase):
    def test_retry_after_rejected_push_then_succeeds(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dois.save_doi_registry(root, dois.empty_registry())
            fake = FakeGit(root, push_failures=1)
            sleeps: list[float] = []
            ok = zp.commit_registry_update(
                root,
                {"CS-0001": {"doi": "10.5281/zenodo.4242", "doi_url": "https://zenodo.org/record/4242"}},
                "Record Zenodo DOIs for newly verified results.",
                git_run=fake,
                sleep=sleeps.append,
            )
            self.assertTrue(ok)
            self.assertEqual(fake.pushes, 2)
            self.assertTrue(any(c[:2] == ["git", "fetch"] for c in fake.calls))
            self.assertTrue(any("checkout" in c and "origin/main" in c for c in fake.calls))
            self.assertTrue(any(c[:2] == ["git", "push"] and "HEAD:main" in c for c in fake.calls))
            self.assertEqual(dois.lookup_doi(dois.load_doi_registry(root), "CS-0001")["doi"], "10.5281/zenodo.4242")
            self.assertTrue(sleeps)  # at least one backoff after the rejected push

    def test_already_on_main_is_a_noop(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            registry = dois.empty_registry()
            dois.record_doi(registry, "CS-0001", doi="10.5281/zenodo.4242")
            dois.save_doi_registry(root, registry)
            fake = FakeGit(root)
            ok = zp.commit_registry_update(
                root,
                {"CS-0001": {"doi": "10.5281/zenodo.4242"}},
                "Record Zenodo DOIs for newly verified results.",
                git_run=fake,
                sleep=lambda _s: None,
            )
            self.assertFalse(ok)
            self.assertEqual(fake.pushes, 0)

    def test_exhausted_retries_raise(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dois.save_doi_registry(root, dois.empty_registry())
            fake = FakeGit(root, push_failures=99)
            with self.assertRaises(zp.ZenodoPublishError) as ctx:
                zp.commit_registry_update(
                    root,
                    {"CS-0001": {"doi": "10.5281/zenodo.4242"}},
                    "Record Zenodo DOIs for newly verified results.",
                    retries=2,
                    git_run=fake,
                    sleep=lambda _s: None,
                )
            self.assertIn("failed to push", str(ctx.exception))
            self.assertIn("2 attempts", str(ctx.exception))
            self.assertEqual(fake.pushes, 2)



if __name__ == "__main__":
    unittest.main()
