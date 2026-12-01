#!/usr/bin/env python3
"""The live activity feed must show real problem submissions only."""
from __future__ import annotations

import pathlib
import shutil
import subprocess
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIVE_FEED = ROOT / "web" / "assets" / "live-feed.js"


NODE_SCRIPT = r"""
const fs = require("fs");
const vm = require("vm");
const src = fs.readFileSync(process.argv[2], "utf8");
const storage = {
  _d: {},
  getItem(k) { return Object.prototype.hasOwnProperty.call(this._d, k) ? this._d[k] : null; },
  setItem(k, v) { this._d[k] = String(v); }
};
const document = {
  readyState: "loading",
  addEventListener() {},
  getElementById() { return null; },
  querySelector() { return null; }
};
const window = { document };
const context = {
  window,
  document,
  sessionStorage: storage,
  localStorage: storage,
  fetch: () => Promise.resolve({
    ok: false,
    status: 404,
    headers: { get() { return null; } },
    json: async () => ({})
  }),
  Date, Math, String, Number, Object, Array, Promise, JSON,
  setTimeout, clearTimeout, console, encodeURIComponent
};
vm.runInNewContext(src, context, { filename: "live-feed.js" });
const api = window.UnsolvedLiveFeed;
if (!api) {
  console.error("UnsolvedLiveFeed was not exported");
  process.exit(1);
}

function gh(overrides) {
  const base = {
    number: 1,
    title: "misc change",
    state: "open",
    merged_at: null,
    html_url: "https://github.com/Okidoki9903/unsolved-science/pull/1",
    updated_at: "2026-12-01T12:00:00Z",
    created_at: "2026-12-01T12:00:00Z",
    user: { login: "alice", avatar_url: "" },
    head: { ref: "feat/misc", sha: "abc" }
  };
  return Object.assign(base, overrides);
}

const samples = [
  gh({ number: 10, title: "[MATH-10506] Lean proof of the bound", user: { login: "alice" }, head: { ref: "submit/math-10506", sha: "a" } }),
  gh({ number: 11, title: "Solution attempt", user: { login: "bob" }, head: { ref: "submit/PHYS-10034-warp", sha: "b" } }),
  gh({ number: 12, title: "Add UI audit findings", user: { login: "Okidoki9903" }, head: { ref: "audit/ui", sha: "c" } }),
  gh({ number: 13, title: "Add offline certificate verifier docs", user: { login: "okidoki9903" }, head: { ref: "docs/verifier", sha: "d" } }),
  gh({ number: 14, title: "chore: bump actions", user: { login: "github-actions[bot]" }, head: { ref: "dependabot/github_actions", sha: "e" } }),
  gh({ number: 15, title: "Bump lodash", user: { login: "dependabot[bot]" }, head: { ref: "dependabot/npm", sha: "f" } }),
  gh({ number: 16, title: "Rewrite homepage copy", user: { login: "carol" }, head: { ref: "fix/homepage-copy", sha: "g" } }),
  gh({ number: 17, title: "[MATH-10001] maintainer typo fix", user: { login: "Okidoki9903" }, head: { ref: "fix/math-10001-typo", sha: "h" } }),
  gh({ number: 18, title: "spec audit FORM-20305", user: { login: "DaveGoldblatt" }, head: { ref: "audit/form-20305", sha: "i" } }),
  gh({ number: 19, title: "MATH-99999: claimed solution", user: { login: "GITHUB-ACTIONS[BOT]" }, head: { ref: "auto/math-99999", sha: "j" } })
];

const normalized = api.normalizePulls(samples);
const kept = api.filterSubmissionPulls(normalized);
const keptNums = kept.map((p) => p.number).sort((a, b) => a - b);
const expected = [10, 11, 18];
if (JSON.stringify(keptNums) !== JSON.stringify(expected)) {
  console.error("filter kept " + JSON.stringify(keptNums) + " expected " + JSON.stringify(expected));
  process.exit(1);
}
if (!api.isSubmissionPull(normalized.find((p) => p.number === 10))) {
  console.error("expected title-id contributor PR to pass");
  process.exit(1);
}
if (!api.isSubmissionPull(normalized.find((p) => p.number === 11))) {
  console.error("expected branch-id contributor PR to pass");
  process.exit(1);
}
if (api.isSubmissionPull(normalized.find((p) => p.number === 17))) {
  console.error("maintainer PRs must be excluded even when they carry a problem id");
  process.exit(1);
}
if (api.isSubmissionPull(normalized.find((p) => p.number === 16))) {
  console.error("contributor PRs without a problem id must be excluded");
  process.exit(1);
}
if (!api.isMaintainer("Okidoki9903") || !api.isMaintainer("okidoki9903") || !api.isMaintainer("Dependabot[bot]")) {
  console.error("maintainer match must be case-insensitive");
  process.exit(1);
}
if (api.isMaintainer("alice")) {
  console.error("alice is not a maintainer");
  process.exit(1);
}
const listed = (api.MAINTAINERS || []).map((n) => String(n).toLowerCase());
for (const name of ["okidoki9903", "github-actions[bot]", "dependabot[bot]"]) {
  if (!listed.includes(name)) {
    console.error("missing maintainer " + name);
    process.exit(1);
  }
}
process.stdout.write("ok " + kept.length + "/" + samples.length + "\n");
"""


class LiveFeedFilterTests(unittest.TestCase):
    def test_source_filters_after_normalize_and_bumps_cache(self) -> None:
        src = LIVE_FEED.read_text(encoding="utf-8")
        self.assertIn('var MAINTAINERS = ["Okidoki9903", "github-actions[bot]", "dependabot[bot]"]', src)
        self.assertIn(
            "filterSubmissionPulls(normalizePulls(results[1].data))",
            src,
        )
        self.assertEqual(src.count("filterSubmissionPulls(normalizePulls("), 1)
        self.assertIn('unsolved_live_feed_v2', src)
        self.assertNotIn('unsolved_live_feed_v1', src)
        self.assertIn("/pulls?state=all&sort=updated&direction=desc&per_page=", src)
        self.assertEqual(src.count('ghGet("/pulls?'), 1)

    def test_filter_keeps_only_non_maintainer_problem_prs(self) -> None:
        node = shutil.which("node")
        self.assertIsNotNone(node, "node is required to unit-test the live feed filter")
        with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False, encoding="utf-8") as tmp:
            tmp.write(NODE_SCRIPT)
            tmp_path = pathlib.Path(tmp.name)
        try:
            proc = subprocess.run(
                [node, str(tmp_path), str(LIVE_FEED)],
                check=False,
                capture_output=True,
                text=True,
                timeout=30,
            )
        finally:
            tmp_path.unlink(missing_ok=True)
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
        self.assertTrue(proc.stdout.strip().startswith("ok "))


if __name__ == "__main__":
    unittest.main()
