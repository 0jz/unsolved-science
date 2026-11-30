#!/usr/bin/env python3
"""Supply-chain and workflow-injection security tests for .github/workflows/*.yml (audit C-10)."""
from __future__ import annotations

import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
WORKFLOWS_DIR = ROOT / ".github" / "workflows"
USES_RE = re.compile(r"^\s*(?:-\s*)?uses:\s*([^\s#]+)", re.M)
SHA_REF_RE = re.compile(r"^[^@]+@[0-9a-f]{40}$")
DANGEROUS_SHELL_EXPR_RE = re.compile(
    r"\$\{\{\s*(?:github\.(?:event\.|head_ref|base_ref|ref_name|event_name)|inputs\.)",
)
UNPINNED_PIP_RE = re.compile(r"pip\s+install\b[^\n]*(?:>=|~=|--upgrade\s+pip\b)")


def _extract_run_blocks(text: str) -> list[tuple[int, str]]:
    """Extract (start_line, shell_body) for every `run:` block in a workflow file."""
    lines = text.splitlines()
    blocks: list[tuple[int, str]] = []
    i = 0
    while i < len(lines):
        m = re.match(r"^(\s*)(?:-\s*)?run:\s*(.*)$", lines[i])
        if not m:
            i += 1
            continue
        indent = len(m.group(1))
        rest = m.group(2).strip()
        if rest in ("|", ">", "|-", ">-"):
            start = i + 2
            body: list[str] = []
            i += 1
            while i < len(lines):
                ln = lines[i]
                if ln.strip() == "":
                    body.append("")
                    i += 1
                    continue
                cur_indent = len(ln) - len(ln.lstrip(" "))
                if cur_indent <= indent:
                    break
                body.append(ln)
                i += 1
            blocks.append((start, "\n".join(body)))
        else:
            blocks.append((i + 1, rest))
            i += 1
    return blocks


class WorkflowSecurityTests(unittest.TestCase):
    def setUp(self) -> None:
        self.workflows = sorted(WORKFLOWS_DIR.glob("*.yml"))
        self.assertGreater(len(self.workflows), 0)

    def test_every_action_is_pinned_to_commit_sha(self) -> None:
        unpinned: list[str] = []
        for wf in self.workflows:
            text = wf.read_text(encoding="utf-8")
            for m in USES_RE.finditer(text):
                ref = m.group(1)
                if ref.startswith("./"):
                    continue
                if not SHA_REF_RE.match(ref):
                    unpinned.append(f"{wf.name}: {ref}")
        self.assertEqual(unpinned, [], f"GitHub Actions not pinned to 40-char commit SHA: {unpinned}")

    def test_no_pull_request_target_trigger(self) -> None:
        hits = [
            wf.name
            for wf in self.workflows
            if re.search(r"(?m)^\s*pull_request_target\s*:", wf.read_text(encoding="utf-8"))
        ]
        self.assertEqual(hits, [], f"pull_request_target trigger found: {hits}")

    def test_no_untrusted_expression_interpolation_in_run_blocks(self) -> None:
        bad: list[str] = []
        for wf in self.workflows:
            text = wf.read_text(encoding="utf-8")
            for lineno, body in _extract_run_blocks(text):
                for m in DANGEROUS_SHELL_EXPR_RE.finditer(body):
                    bad.append(f"{wf.name}:{lineno}: {m.group(0)}")
        self.assertEqual(bad, [], f"Direct GitHub expression interpolation in shell run block (use env: instead): {bad}")

    def test_no_unpinned_pip_installs_or_master_installers(self) -> None:
        bad: list[str] = []
        for wf in self.workflows:
            text = wf.read_text(encoding="utf-8")
            for lineno, body in _extract_run_blocks(text):
                if UNPINNED_PIP_RE.search(body):
                    bad.append(f"{wf.name}:{lineno}: unpinned pip install")
                if "raw.githubusercontent.com/leanprover/elan/master/" in body:
                    bad.append(f"{wf.name}:{lineno}: unpinned elan master installer")
        self.assertEqual(bad, [], f"Unpinned installer/dependency in workflow: {bad}")

    def test_requirements_files_use_exact_pins(self) -> None:
        for req in sorted((ROOT / "tools").glob("requirements-*.txt")):
            for lineno, line in enumerate(req.read_text(encoding="utf-8").splitlines(), 1):
                s = line.strip()
                if not s or s.startswith("#"):
                    continue
                self.assertIn("==", s, f"{req.name}:{lineno} must use exact == pin: {s!r}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
