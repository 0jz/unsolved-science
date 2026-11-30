#!/usr/bin/env python3
"""Verified breakthroughs showcase: high-signal only, no broken paths."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "tools"))
import build_community as bc  # noqa: E402
from unsolved import VERIFIER_MAP  # noqa: E402

WEB = ROOT / "web"
FEED = WEB / "data" / "verified.json"
BLOB = "https://github.com/Okidoki9903/unsolved-science/blob/main/"


class ShowcaseFeedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.payload = bc.verified_showcase()
        cls.entries = cls.payload["entries"]
        cls.counts = cls.payload["counts"]

    def test_counts_match_entries(self) -> None:
        lean = [e for e in self.entries if e["kind"] == "lean4"]
        machine = [e for e in self.entries if e["kind"] == "machine"]
        self.assertEqual(self.counts["lean4"], len(lean))
        self.assertEqual(self.counts["machine"], len(machine))
        self.assertEqual(self.counts["total"], len(self.entries))
        self.assertEqual(self.counts["problems"], len({e["problem_id"] for e in self.entries}))
        self.assertGreater(self.counts["lean4"], 0)
        self.assertGreater(self.counts["machine"], 0)

    def test_excludes_audits_reductions_and_dead_ends(self) -> None:
        allowed = {"solution", "milestone"}
        kinds = {"lean4", "machine"}
        for e in self.entries:
            self.assertIn(e["contribution_type"], allowed, e)
            self.assertIn(e["kind"], kinds, e)

    def test_lean_proofs_exist_and_end_in_lean(self) -> None:
        for e in self.entries:
            if e["kind"] != "lean4":
                continue
            self.assertTrue(e.get("proof_path"), e)
            path = ROOT / e["proof_path"]
            self.assertTrue(path.is_file(), e["proof_path"])
            self.assertEqual(path.suffix, ".lean")
            self.assertTrue(e["proof_url"].startswith(BLOB))
            self.assertTrue(e["proof_url"].endswith(e["proof_path"]))

    def test_machine_entries_use_a_registered_verifier(self) -> None:
        for e in self.entries:
            if e["kind"] != "machine":
                continue
            self.assertIn(e["problem_id"], VERIFIER_MAP, e["problem_id"])
            self.assertTrue((ROOT / e["submission_path"]).is_file(), e["submission_path"])

    def test_every_entry_has_working_local_and_site_links(self) -> None:
        for e in self.entries:
            self.assertTrue(e["problem_path"].startswith("/problems/#"))
            self.assertEqual(e["problem_path"], f"/problems/#{e['problem_id']}")
            self.assertTrue((ROOT / e["submission_path"]).is_file(), e["submission_path"])
            self.assertTrue(e["submission_url"].endswith(e["submission_path"]))
            self.assertTrue(e["handle_url"].startswith("https://github.com/"))
            self.assertTrue(e["handle"])
            self.assertTrue(e["title"])
            if e.get("proof_path"):
                self.assertTrue((ROOT / e["proof_path"]).is_file(), e["proof_path"])

    def test_committed_feed_matches_generator(self) -> None:
        self.assertTrue(FEED.is_file())
        committed = json.loads(FEED.read_text(encoding="utf-8"))
        self.assertEqual(committed, self.payload)

    def test_newest_first(self) -> None:
        dates = [e["date"] for e in self.entries]
        self.assertEqual(dates, sorted(dates, reverse=True))


class ShowcaseSiteTests(unittest.TestCase):
    def test_page_and_route_exist(self) -> None:
        page = (WEB / "verified" / "index.html").read_text(encoding="utf-8")
        self.assertIn('data-page="verified"', page)
        self.assertIn('href="/data/verified.json"', page)
        index = (WEB / "index.html").read_text(encoding="utf-8")
        self.assertIn('id="verified-home"', index)
        self.assertIn('href="/verified/"', index)
        app = (WEB / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn('verified: "/verified/"', app)
        self.assertIn("nav_verified", app)
        self.assertIn("function renderVerified()", app)
        self.assertIn("data/verified.json", app)

    def test_agent_and_llms_point_at_the_showcase(self) -> None:
        agent = (WEB / "agent.txt").read_text(encoding="utf-8")
        llms = (WEB / "llms.txt").read_text(encoding="utf-8")
        self.assertIn("https://unsolvedscience.org/verified/", agent)
        self.assertIn("https://unsolvedscience.org/data/verified.json", agent)
        self.assertIn("https://unsolvedscience.org/verified/", llms)
        self.assertIn("https://unsolvedscience.org/data/verified.json", llms)

    def test_cite_and_reproduce_hooks(self) -> None:
        app = (WEB / "assets" / "app.js").read_text(encoding="utf-8")
        styles = (WEB / "assets" / "styles.css").read_text(encoding="utf-8")
        self.assertIn("function vfBibtex(", app)
        self.assertIn("function citeVerified(", app)
        self.assertIn("@misc{", app)
        self.assertIn("https://unsolvedscience.org/verified/", app)
        self.assertIn('vf_cite: "Cite (BibTeX)"', app)
        self.assertIn('vf_open_proof: "Open Proof"', app)
        self.assertIn('vf_reproduce: "Reproduce"', app)
        self.assertIn('vf_copied: "Copied!"', app)
        self.assertIn('class="vf-cite"', app)
        self.assertIn('class="vf-reproduce"', app)
        self.assertIn("citeVerified(this,", app)
        self.assertIn("vfProofHref(e)", app)
        self.assertIn(".vf-cite", styles)
        self.assertIn("a.vf-reproduce", styles)

    def test_bibtex_citations_are_valid_for_every_feed_entry(self) -> None:
        """Execute the site's vfBibtex() against the committed feed."""
        import shutil
        import subprocess
        import tempfile

        node = shutil.which("node")
        self.assertIsNotNone(node, "node is required to unit-test vfBibtex")
        app = (WEB / "assets" / "app.js").read_text(encoding="utf-8")
        entries = json.loads(FEED.read_text(encoding="utf-8"))["entries"]
        self.assertGreater(len(entries), 0)
        helpers = _extract_js_functions(app, ["vfBibtexEscape", "vfBibtexKey", "vfBibtex"])
        checks = """
const bad = [];
for (const e of entries) {
  const bib = vfBibtex(e);
  const year = String(e.date || "").slice(0, 4) || "2026";
  if (!bib.startsWith("@misc{unsolvedscience_" + e.problem_id + "_")) bad.push(["prefix", e.problem_id, bib]);
  if (!bib.includes("author       = {{" + e.handle + "}}")) bad.push(["author", e.problem_id, bib]);
  if (!bib.includes("title        = {{" + e.problem_id + ": ")) bad.push(["title", e.problem_id, bib]);
  if (!bib.includes("year         = {" + year + "}")) bad.push(["year", e.problem_id, bib]);
  if (!bib.includes("url          = {https://unsolvedscience.org/verified/}")) bad.push(["url", e.problem_id, bib]);
  if (e.submission_url && !bib.includes(e.submission_url)) bad.push(["submission", e.problem_id, bib]);
  if (!bib.includes("GitHub: ")) bad.push(["github", e.problem_id, bib]);
  if ((bib.match(/@misc\\{/g) || []).length !== 1) bad.push(["count", e.problem_id, bib]);
}
if (bad.length) {
  console.error(JSON.stringify(bad.slice(0, 5), null, 2));
  process.exit(1);
}
process.stdout.write("ok " + String(entries.length) + "\\n");
"""
        script = helpers + "\nconst entries = " + json.dumps(entries) + ";\n" + checks
        with tempfile.NamedTemporaryFile("w", suffix=".mjs", delete=False, encoding="utf-8") as tmp:
            tmp.write(script)
            tmp_path = Path(tmp.name)
        try:
            proc = subprocess.run(
                [node, str(tmp_path)],
                check=False,
                capture_output=True,
                text=True,
                timeout=30,
            )
        finally:
            tmp_path.unlink(missing_ok=True)
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
        self.assertTrue(proc.stdout.strip().startswith("ok "))


def _extract_js_functions(source: str, names: list[str]) -> str:
    chunks = []
    for name in names:
        token = f"function {name}("
        start = source.find(token)
        if start < 0:
            raise AssertionError(f"missing JavaScript function {name}")
        i = source.find("{", start)
        depth = 0
        for j, ch in enumerate(source[i:], i):
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    chunks.append(source[start : j + 1])
                    break
        else:
            raise AssertionError(f"unclosed JavaScript function {name}")
    return "\n".join(chunks) + "\n"


if __name__ == "__main__":
    unittest.main()
