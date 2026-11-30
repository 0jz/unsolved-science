#!/usr/bin/env python3
"""Optional self-reported `model` field: validation, aggregated benchmark, and privacy guarantees.

The model a contributor declares must only ever surface as per-model totals in
web/data/benchmark.json (/benchmark/). It must never appear next to a proof, on
/verified entries, in the graveyard feed, or on solver profiles / the leaderboard.
"""
from __future__ import annotations

import copy
import json
import os
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "tools"))
os.environ.pop("UNSOLVED_ED25519_PRIVATE_KEY", None)
import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402

WEB = ROOT / "web"
SECRET = "zz-secret-model-7f3a"
SECRET_PROVIDER = "zz-secret-provider-7f3a"

BASE = {
    "schema_version": "1.0",
    "problem_id": "ARXC-30003",
    "contribution_type": "spec_audit",
    "github_handle": "ci-model-bench",
    "models_or_engines": ["human"],
    "summary": "Temporary fixture for the model benchmark tests.",
    "date": "2026-11-30",
    "spec_issue": {"loophole": "Temporary loophole text for tests only.", "proposed_fix": "Temporary fix text for tests only, ignore."},
}


def errors(data: dict) -> list[str]:
    return sl.validate_schema(data, sl.load_schema("submission.schema.json")) + sl.model_field_errors(data)


class ModelFieldValidationTests(unittest.TestCase):
    def test_field_is_optional(self) -> None:
        self.assertEqual(errors(BASE), [])

    def test_valid_model_and_provider(self) -> None:
        self.assertEqual(errors({**BASE, "model": "claude-opus-4.6", "model_provider": "anthropic"}), [])
        self.assertEqual(errors({**BASE, "model": "Gemini 3 Pro (deep think)"}), [])

    def test_graveyard_schema_accepts_model(self) -> None:
        schema = sl.load_schema("graveyard-entry.schema.json")
        self.assertIn("model", schema["properties"])
        self.assertIn("model_provider", schema["properties"])

    def test_rejects_bad_values(self) -> None:
        bad = {
            "html tag": {"model": "<b>gpt</b>"},
            "script": {"model": "<script>alert(1)</script>"},
            "entity": {"model": "gpt&lt;5"},
            "numeric entity": {"model": "gpt&#60;5"},
            "js scheme": {"model": "javascript:alert(1)"},
            "too long": {"model": "m" * 81},
            "provider too long": {"model": "ok", "model_provider": "p" * 61},
            "blank": {"model": "   "},
            "empty": {"model": ""},
            "not a string": {"model": ["gpt-5"]},
            "number": {"model": 5},
            "newline": {"model": "gpt\n5"},
            "provider without model": {"model_provider": "openai"},
            "provider html": {"model": "ok", "model_provider": "<i>x</i>"},
        }
        for name, extra in bad.items():
            with self.subTest(name):
                self.assertTrue(errors({**BASE, **extra}), f"{name} should be rejected")

    def test_check_submission_end_to_end(self) -> None:
        folder = ROOT / "submissions" / "solutions" / "ARXC-30003"
        path = folder / "ci-model-bench-temporary-model-field.json"
        self.assertFalse(path.exists())
        try:
            path.write_text(json.dumps({**BASE, "model": "gpt-5", "model_provider": "openai"}), encoding="utf-8")
            res = sl.check_submission(path, bc.verifier_for, run_verifiers=False)
            self.assertTrue(res.ok, res.errors)
            path.write_text(json.dumps({**BASE, "model": "<img src=x onerror=alert(1)>"}), encoding="utf-8")
            res = sl.check_submission(path, bc.verifier_for, run_verifiers=False)
            self.assertFalse(res.ok)
        finally:
            if path.exists():
                path.unlink()


def result(path: str, data: dict, report: dict | None = None) -> sl.Result:
    return sl.Result(path=path, data=data, verifier_report=report,
                     submission_sha256=sl.sha256_hex(sl.canonical_json(data)))


class BenchmarkAggregationTests(unittest.TestCase):
    def _fake(self, model: str | None, ctype: str = "spec_audit", i: int = 0, provider: str = "") -> sl.Result:
        d = {**BASE, "contribution_type": ctype, "github_handle": f"user{i}", "problem_id": f"FAKE-{1000 + i}"}
        if model is not None:
            d["model"] = model
        if provider:
            d["model_provider"] = provider
        return result(f"submissions/solutions/FAKE-{1000 + i}/user{i}-x.json", d)

    def test_grouping_threshold_and_normalisation(self) -> None:
        rs = [self._fake("GPT-5", i=0, provider="OpenAI"), self._fake("gpt-5", i=1), self._fake(" gpt-5 ", "dead_end", i=2),
              self._fake("rare-a", i=3), self._fake("rare-b", i=4), self._fake(None, i=5)]
        bm = bc.model_benchmark(rs, min_submissions=3)
        self.assertEqual(bm["counts"]["declared_submissions"], 5)
        self.assertEqual(bm["counts"]["undeclared_submissions"], 1)
        self.assertEqual(bm["counts"]["models"], 3)
        self.assertEqual(bm["counts"]["models_listed"], 1)
        gpt = bm["models"][0]
        self.assertEqual(gpt["model"].casefold(), "gpt-5")
        self.assertEqual(gpt["provider"], "openai")
        self.assertEqual((gpt["submissions"], gpt["graveyard"], gpt["verified"]), (3, 1, 0))
        self.assertEqual(gpt["success_rate"], 0.0)
        other = bm["models"][-1]
        self.assertTrue(other["grouped"])
        self.assertEqual(other["model"], "other")
        self.assertEqual((other["submissions"], other["models_grouped"]), (2, 2))
        dumped = json.dumps(bm)
        self.assertNotIn("rare-a", dumped)
        self.assertNotIn("rare-b", dumped)

    def test_rows_never_carry_identifying_fields(self) -> None:
        rs = [self._fake("m", i=i) for i in range(4)]
        bm = bc.model_benchmark(rs, min_submissions=3)
        dumped = json.dumps(bm)
        for i in range(4):
            self.assertNotIn(f"user{i}", dumped)
            self.assertNotIn(f"FAKE-{1000 + i}", dumped)
        allowed = {"model", "provider", "submissions", "verified", "solutions", "milestones", "graveyard", "success_rate", "grouped", "models_grouped"}
        for row in bm["models"]:
            self.assertLessEqual(set(row), allowed)

    def test_empty_benchmark(self) -> None:
        bm = bc.model_benchmark([])
        self.assertEqual(bm["models"], [])
        self.assertEqual(bm["counts"]["declared_submissions"], 0)


class PrivacyTests(unittest.TestCase):
    """A declared model must not leak into any per-submission or per-person output."""

    @classmethod
    def setUpClass(cls) -> None:
        showcase = bc.verified_showcase()
        lean = next(e for e in showcase["entries"] if e["kind"] == "lean4")
        data = json.loads((ROOT / lean["submission_path"]).read_text(encoding="utf-8"))
        data = {**copy.deepcopy(data), "model": SECRET, "model_provider": SECRET_PROVIDER}
        cls.verified_result = result(lean["submission_path"], data)
        gy = next(p for p in sl.all_submission_files() if p.parent.parent.name == "graveyard")
        gdata = json.loads(gy.read_text(encoding="utf-8"))
        gdata = {**gdata, "model": SECRET, "model_provider": SECRET_PROVIDER}
        cls.dead_result = result(sl.rel(gy), gdata)
        cls.valid = [cls.verified_result, cls.dead_result]

    def assert_no_secret(self, obj: object) -> None:
        text = json.dumps(obj, ensure_ascii=False)
        self.assertNotIn(SECRET, text)
        self.assertNotIn(SECRET_PROVIDER, text)

    def test_not_on_verified_entries(self) -> None:
        feed = bc.verified_showcase(self.valid)
        self.assertGreaterEqual(feed["counts"]["lean4"], 1)
        self.assert_no_secret(feed)

    def test_not_on_profiles_or_leaderboard(self) -> None:
        self.assert_no_secret(bc.contributor_entries(self.valid, bc.Signer()))

    def test_not_in_graveyard(self) -> None:
        self.assert_no_secret(bc.graveyard_entries(self.valid))

    def test_counted_in_benchmark(self) -> None:
        bm = bc.model_benchmark(self.valid, min_submissions=1)
        row = bm["models"][0]
        self.assertEqual(row["model"], SECRET)
        self.assertEqual((row["submissions"], row["verified"], row["graveyard"]), (2, 1, 1))
        self.assertEqual(row["success_rate"], 0.5)

    def test_frontend_only_reads_model_on_benchmark_page(self) -> None:
        js = (WEB / "assets" / "app.js").read_text(encoding="utf-8")
        start = js.index("function renderBenchmark()")
        end = js.index("\nfunction ", start + 10)
        outside = js[:start] + js[end:]
        self.assertNotIn("model_provider", outside)
        self.assertNotIn("r.model", outside)
        self.assertNotIn("e.model", outside)
        self.assertNotIn("c.model", outside)


class BenchmarkPageTests(unittest.TestCase):
    def test_page_and_data_hooks(self) -> None:
        html = (WEB / "benchmark" / "index.html").read_text(encoding="utf-8")
        self.assertIn('data-page="benchmark"', html)
        self.assertIn('id="view-benchmark"', html)
        self.assertIn("/assets/app.js", html)
        js = (WEB / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn('benchmark: ["data/benchmark.json", null]', js)
        self.assertIn('benchmark: "/benchmark/"', js)
        self.assertIn('data-nav="benchmark"', js)  # footer link
        self.assertIn("renderBenchmark", js)

    def test_committed_feed_shape(self) -> None:
        feed = json.loads((WEB / "data" / "benchmark.json").read_text(encoding="utf-8"))
        for key in ("updated_at", "note", "min_submissions", "counts", "models"):
            self.assertIn(key, feed)
        self.assertEqual(feed["min_submissions"], bc.BENCHMARK_MIN_SUBMISSIONS)
        for row in feed["models"]:
            if not row.get("grouped"):
                self.assertGreaterEqual(row["submissions"], feed["min_submissions"])

    def test_docs_mention_the_field(self) -> None:
        self.assertIn("--declare-model", (WEB / "agent.txt").read_text(encoding="utf-8"))
        self.assertIn('"model"', (ROOT / "CONTRIBUTING.md").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
