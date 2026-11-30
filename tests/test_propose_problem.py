#!/usr/bin/env python3
"""Unit tests for the community problem-proposal pipeline (no network)."""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / ".github" / "scripts"))
import propose_problem as pp  # noqa: E402

# Auto-merge eligibility: community catalog PRs must never qualify.
sys.path.insert(0, str(ROOT / ".github" / "scripts"))
import auto_merge_submissions as am  # noqa: E402


def _form(**overrides: str) -> str:
    fields = {
        "Problem Title": "A constructive bound for the Tripod packing constant",
        "Domain": "Formal Sciences",
        "Field": "Formal Sciences / Mathematics",
        "Exact Problem Statement": (
            "Determine whether a packing of tripods of order n in a discrete torus "
            "can exceed density 4/9 for some n > 10, and give a constructive "
            "certificate that can be machine-checked."
        ),
        "Verification Tier": "Lean 4 / formal proof",
        "Authoritative Source": "https://arxiv.org/abs/2301.12345",
        "Optional Notes / Known Partial Progress": "Subfield: Discrete Mathematics & Combinatorics",
    }
    fields.update(overrides)
    parts = []
    for label, value in fields.items():
        parts.append(f"### {label}\n\n{value}\n")
    return "\n".join(parts)


def _problem(pid: str, title: str, domain: str = "Formal Sciences") -> dict:
    return {
        "id": pid,
        "title": title,
        "domain": domain,
        "field": "Mathematics",
        "subfield": "Discrete Mathematics & Combinatorics",
        "scinet_subfield_id": "mathematics__discrete-mathematics-combinatorics",
        "status": "open",
        "statement": "Existing catalog statement for " + title,
        "verification": {
            "tier": "tier1_formal",
            "adapter": "lean4",
            "criteria": "A Lean 4 proof.",
        },
        "sources": [{"label": "arXiv", "url": "https://arxiv.org/abs/1200.0001"}],
    }


class ParseIssueFormTests(unittest.TestCase):
    def test_parses_standard_github_form(self) -> None:
        fields = pp.parse_issue_form(_form())
        self.assertEqual(fields["title"], "A constructive bound for the Tripod packing constant")
        self.assertEqual(fields["domain"], "Formal Sciences")
        self.assertEqual(fields["field"], "Formal Sciences / Mathematics")
        self.assertIn("tripods of order n", fields["statement"])
        self.assertEqual(fields["verification_tier"], "Lean 4 / formal proof")
        self.assertEqual(fields["source"], "https://arxiv.org/abs/2301.12345")
        self.assertIn("Discrete Mathematics", fields["notes"])

    def test_strips_placeholders_and_html_comments(self) -> None:
        body = _form(**{
            "Optional Notes / Known Partial Progress": "<!-- leave blank -->\n_No response_\n",
        })
        fields = pp.parse_issue_form(body)
        self.assertEqual(fields.get("notes", ""), "")

    def test_handles_crlf_and_unknown_headings(self) -> None:
        body = "### Problem Title\r\n\r\nHello World Title\r\n\r\n### Not A Field\r\n\r\nignored\r\n"
        fields = pp.parse_issue_form(body)
        self.assertEqual(fields["title"], "Hello World Title")
        self.assertNotIn("not a field", {k.lower() for k in fields})

    def test_empty_body(self) -> None:
        self.assertEqual(pp.parse_issue_form(""), {})
        self.assertEqual(pp.parse_issue_form(None), {})


class SourceExtractionTests(unittest.TestCase):
    def test_arxiv_url(self) -> None:
        sources = pp.extract_sources("See https://arxiv.org/abs/2301.12345 for the statement.")
        self.assertEqual(sources[0]["url"], "https://arxiv.org/abs/2301.12345")

    def test_doi_without_url(self) -> None:
        sources = pp.extract_sources("Documented as 10.1038/s41586-020-2649-2 in Nature.")
        self.assertTrue(sources[0]["url"].endswith("10.1038/s41586-020-2649-2"))
        self.assertTrue(sources[0]["url"].startswith("https://doi.org/"))

    def test_bare_citation_is_accepted(self) -> None:
        sources = pp.extract_sources(
            "Erdős, P. & Graham, R.L., Old and new problems and results in combinatorial number theory (1980)."
        )
        self.assertEqual(len(sources), 1)
        self.assertIn("scholar.google.com", sources[0]["url"])
        self.assertIn("1980", sources[0]["label"])

    def test_rejects_empty_or_noise(self) -> None:
        self.assertEqual(pp.extract_sources(""), [])
        self.assertEqual(pp.extract_sources("asdf"), [])
        self.assertEqual(pp.extract_sources("please google it"), [])


class ValidationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.taxonomy = pp.Taxonomy.load(ROOT)

    def test_valid_proposal_resolves_taxonomy(self) -> None:
        errors, payload = pp.validate_proposal(pp.parse_issue_form(_form()), self.taxonomy)
        self.assertEqual(errors, [])
        self.assertEqual(payload["domain"], "Formal Sciences")
        self.assertEqual(payload["field"], "Mathematics")
        self.assertEqual(payload["subfield"], "Combinatorics & Discrete Mathematics")
        self.assertEqual(payload["scinet_subfield_id"], "mathematics__combinatorics-discrete-mathematics")
        self.assertEqual(payload["tier_key"], "lean4")
        self.assertTrue(payload["sources"])

    def test_rejects_missing_source(self) -> None:
        errors, _ = pp.validate_proposal(
            pp.parse_issue_form(_form(**{"Authoritative Source": "not a real citation"})),
            self.taxonomy,
        )
        self.assertTrue(any("source" in e.lower() for e in errors))

    def test_rejects_one_liner_statement(self) -> None:
        errors, _ = pp.validate_proposal(
            pp.parse_issue_form(_form(**{"Exact Problem Statement": "Solve it."})),
            self.taxonomy,
        )
        self.assertTrue(any("statement" in e.lower() for e in errors))

    def test_rejects_domain_field_mismatch(self) -> None:
        errors, _ = pp.validate_proposal(
            pp.parse_issue_form(_form(**{
                "Domain": "Physical Sciences",
                "Field": "Formal Sciences / Mathematics",
            })),
            self.taxonomy,
        )
        self.assertTrue(any("doesn't match" in e for e in errors))

    def test_code_and_hybrid_tiers(self) -> None:
        for label, key, tier in (
            ("Code / computational verifier", "code", "tier2_simulation"),
            ("Hybrid / wet lab", "hybrid", "tier3_hybrid_lab"),
        ):
            errors, payload = pp.validate_proposal(
                pp.parse_issue_form(_form(**{"Verification Tier": label})),
                self.taxonomy,
            )
            self.assertEqual(errors, [], label)
            self.assertEqual(payload["tier_key"], key)
            problem = pp.build_problem(payload, "FORM-50001")
            self.assertEqual(problem["verification"]["tier"], tier)


class DedupAndIdTests(unittest.TestCase):
    def setUp(self) -> None:
        self.catalog = [
            _problem("MATH-10170", "A constructive bound for the Tripod packing constant"),
            _problem("PHYS-10005", "Theory of everything"),
            _problem("CS-0001", "Constructive tensor-rank breakthroughs for fast small-matrix multiplication"),
        ]

    def test_identical_title_is_duplicate(self) -> None:
        hits = pp.find_duplicates(
            "A constructive bound for the Tripod packing constant",
            "anything",
            self.catalog,
        )
        self.assertTrue(hits)
        self.assertEqual(hits[0].problem_id, "MATH-10170")
        self.assertEqual(hits[0].score, 1.0)

    def test_fuzzy_title_is_duplicate(self) -> None:
        hits = pp.find_duplicates(
            "constructive bounds for the tripod packing constant",
            "x",
            self.catalog,
        )
        self.assertTrue(hits)
        self.assertEqual(hits[0].problem_id, "MATH-10170")

    def test_unrelated_title_is_unique(self) -> None:
        hits = pp.find_duplicates(
            "Room-temperature muon-catalyzed fusion without external confinement",
            "A clearly different open problem in plasma physics with a long distinctive title.",
            self.catalog,
        )
        self.assertEqual(hits, [])

    def test_assign_id_uses_issue_number_in_community_range(self) -> None:
        existing = {"PHYS-0001", "PHYS-21527", "FORM-22108"}
        self.assertEqual(pp.assign_community_id("PHYS", existing, 42), "PHYS-50042")
        self.assertEqual(pp.assign_community_id("FORM", existing, 7), "FORM-50007")

    def test_assign_id_skips_collisions_and_fills_next(self) -> None:
        existing = {"PHYS-50042", "PHYS-50043"}
        self.assertEqual(pp.assign_community_id("PHYS", existing, 42), "PHYS-50044")
        self.assertEqual(pp.assign_community_id("LIFE", existing, None), "LIFE-50001")
        self.assertEqual(pp.assign_community_id("PHYS", existing, None), "PHYS-50044")


class SchemaAndCatalogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.taxonomy = pp.Taxonomy.load(ROOT)
        cls.schema = json.loads((ROOT / "schemas" / "problem.schema.json").read_text(encoding="utf-8"))

    def _valid_payload(self) -> dict:
        errors, payload = pp.validate_proposal(pp.parse_issue_form(_form()), self.taxonomy)
        self.assertEqual(errors, [])
        return payload

    def test_generated_entry_matches_schema_required_fields(self) -> None:
        problem = pp.build_problem(self._valid_payload(), "FORM-50123", issue_number=123)
        self.assertTrue(pp.ID_RE.match(problem["id"]))
        for key in self.schema["required"]:
            self.assertIn(key, problem, key)
        self.assertEqual(problem["status"], "open")
        self.assertEqual(problem["source_type"], "community_proposal")
        self.assertEqual(problem["verification"]["tier"], "tier1_formal")
        self.assertEqual(problem["verification"]["adapter"], "lean4")
        self.assertTrue(problem["verification"]["criteria"])
        self.assertEqual(problem["domain"], "Formal Sciences")
        self.assertEqual(problem["sources"][0]["url"], "https://arxiv.org/abs/2301.12345")
        # Adapter / tier must be values the catalog validator accepts.
        self.assertIn(problem["verification"]["tier"], {"tier1_formal", "tier2_simulation", "tier3_hybrid_lab"})
        self.assertIn(problem["verification"]["adapter"], {
            "lean4", "coq_isabelle", "exact_numeric_verifier",
            "docker_benchmark", "python_simulator", "protocol_peer_review",
        })

    def test_add_problem_appends_to_domain_shard_and_updates_manifest(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            web = tmp_root / "web" / "data" / "shards"
            web.mkdir(parents=True)
            shutil.copy(ROOT / "web" / "data" / "catalog_manifest.json", tmp_root / "web" / "data" / "catalog_manifest.json")
            # Minimal shard files so we don't rewrite multi-megabyte fixtures.
            manifest = json.loads((tmp_root / "web" / "data" / "catalog_manifest.json").read_text(encoding="utf-8"))
            seed = [_problem("FORM-0001", "Placeholder formal problem")]
            for shard in manifest["shards"]:
                path = tmp_root / "web" / str(shard["path"]).lstrip("./")
                path.parent.mkdir(parents=True, exist_ok=True)
                payload = seed if shard["domain"] == "Formal Sciences" else []
                path.write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
                shard["count"] = len(payload)
                shard["bytes"] = path.stat().st_size
            manifest["total_problems"] = 1
            manifest["by_domain"] = {shard["domain"]: shard["count"] for shard in manifest["shards"]}
            (tmp_root / "web" / "data" / "catalog_manifest.json").write_text(
                json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
            )

            problem = pp.build_problem(self._valid_payload(), "FORM-50123", issue_number=123)
            shard_path = pp.add_problem_to_catalog(tmp_root, problem)
            written = json.loads(shard_path.read_text(encoding="utf-8"))
            self.assertEqual(len(written), 2)
            self.assertEqual(written[-1]["id"], "FORM-50123")
            # Compact catalog encoding used by existing shards.
            raw = shard_path.read_bytes()
            self.assertFalse(raw.endswith(b"\n"))
            self.assertNotIn(b'": "', raw)
            self.assertNotIn(b'", "', raw)

            updated = json.loads((tmp_root / "web" / "data" / "catalog_manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(updated["total_problems"], 2)
            self.assertEqual(updated["by_domain"]["Formal Sciences"], 2)
            self.assertEqual(updated["by_source"]["community_proposal"], 1)
            form_shard = next(s for s in updated["shards"] if s["domain"] == "Formal Sciences")
            self.assertEqual(form_shard["count"], 2)
            self.assertEqual(form_shard["bytes"], shard_path.stat().st_size)

    def test_evaluate_issue_opens_propose_for_unique_valid_form(self) -> None:
        catalog = [_problem("PHYS-10005", "Theory of everything", "Physical Sciences")]
        result = pp.evaluate_issue(
            _form(),
            root=ROOT,
            issue_number=99,
            catalog=catalog,
            taxonomy=self.taxonomy,
        )
        self.assertEqual(result.status, "propose")
        self.assertEqual(result.problem_id, "FORM-50099")
        self.assertIsNotNone(result.problem)
        self.assertEqual(result.problem["id"], "FORM-50099")

    def test_evaluate_issue_flags_duplicates_without_building_an_id(self) -> None:
        catalog = [_problem("MATH-10170", "A constructive bound for the Tripod packing constant")]
        result = pp.evaluate_issue(
            _form(),
            root=ROOT,
            issue_number=99,
            catalog=catalog,
            taxonomy=self.taxonomy,
        )
        self.assertEqual(result.status, "duplicate")
        self.assertIsNone(result.problem)
        self.assertEqual(result.duplicates[0].problem_id, "MATH-10170")
        self.assertIn("MATH-10170", result.comment)

    def test_evaluate_issue_rejects_invalid_source(self) -> None:
        result = pp.evaluate_issue(
            _form(**{"Authoritative Source": "hi"}),
            root=ROOT,
            issue_number=99,
            catalog=[],
            taxonomy=self.taxonomy,
        )
        self.assertEqual(result.status, "invalid")
        self.assertTrue(result.errors)


class IssueFormAndSafetyTests(unittest.TestCase):
    def test_issue_form_domains_and_fields_match_taxonomy(self) -> None:
        form = (ROOT / ".github" / "ISSUE_TEMPLATE" / "propose-problem.yml").read_text(encoding="utf-8")
        taxonomy = pp.Taxonomy.load(ROOT)
        for domain in pp.DOMAINS:
            self.assertIn(f"- {domain}", form)
        expected = {f"{domain} / {field}" for domain, fields in taxonomy.fields_by_domain.items() for field in fields}
        for label in expected:
            self.assertIn(f"- {label}", form)
        self.assertEqual(len(expected), 34)

    def test_required_form_labels_are_present(self) -> None:
        form = (ROOT / ".github" / "ISSUE_TEMPLATE" / "propose-problem.yml").read_text(encoding="utf-8")
        for label in (
            "Problem Title",
            "Domain",
            "Exact Problem Statement",
            "Verification Tier",
            "Authoritative Source",
            "Optional Notes / Known Partial Progress",
        ):
            self.assertIn(f"label: {label}", form)
        self.assertIn("new-problem", form)
        self.assertIn("Lean 4 / formal proof", form)
        self.assertIn("Code / computational verifier", form)
        self.assertIn("Hybrid / wet lab", form)

    def test_site_and_docs_point_at_the_form(self) -> None:
        url = "https://github.com/Okidoki9903/unsolved-science/issues/new?template=propose-problem.yml"
        problems = (ROOT / "web" / "problems" / "index.html").read_text(encoding="utf-8")
        self.assertIn(url, problems)
        self.assertIn("data-ui=\"suggest_problem\"", problems)
        contributing = (ROOT / "CONTRIBUTING.md").read_text(encoding="utf-8")
        self.assertIn(url, contributing)
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn("template=propose-problem.yml", app)
        self.assertIn("community_proposal", app)
        self.assertIn("src_community", app)
        css = (ROOT / "web" / "assets" / "styles.css").read_text(encoding="utf-8")
        self.assertIn(".suggest-problem-link", css)
        workflow = (ROOT / ".github" / "workflows" / "verify-pr.yml").read_text(encoding="utf-8")
        self.assertIn("tests/test_propose_problem.py", workflow)

    def test_unique_proposal_against_live_catalog(self) -> None:
        taxonomy = pp.Taxonomy.load(ROOT)
        catalog = pp.load_catalog(ROOT)
        body = _form(**{
            "Problem Title": "Zzyzx-Waldo conjecture on pretzels in six-dimensional soap foam",
            "Exact Problem Statement": (
                "Prove or disprove that every piecewise-smooth pretzel immersion in a "
                "six-dimensional soap foam admits a finite soap-film calibration whose "
                "area is strictly less than the Haefliger–Waldo bound published in 1974."
            ),
        })
        result = pp.evaluate_issue(
            body, root=ROOT, issue_number=88, catalog=catalog, taxonomy=taxonomy,
        )
        self.assertEqual(result.status, "propose", result.comment)
        self.assertEqual(result.problem_id, "FORM-50088")

    def test_new_problem_paths_are_not_auto_merged(self) -> None:
        modified = [
            {"filename": "web/data/shards/formal-sciences.json", "status": "modified", "sha": "abc"},
            {"filename": "web/data/catalog_manifest.json", "status": "modified", "sha": "def"},
        ]
        modified_decision = am.evaluate_files(modified)
        self.assertFalse(modified_decision.eligible)
        self.assertTrue(
            "modified" in modified_decision.reason or "submissions/" in modified_decision.reason,
            modified_decision.reason,
        )
        added = [
            {"filename": "web/data/shards/formal-sciences.json", "status": "added", "sha": "abc"},
        ]
        added_decision = am.evaluate_files(added)
        self.assertFalse(added_decision.eligible)
        self.assertIn("submissions/", added_decision.reason)


if __name__ == "__main__":
    unittest.main()
