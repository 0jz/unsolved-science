#!/usr/bin/env python3
"""Pass/fail checker for Lean 4 proof files (used locally and by .github/workflows/lean-verify.yml).

A file PASSES only if all of these hold:
  1. static scan (comments and string literals stripped): no `sorry`, no `admit`, no `axiom`
     declarations, no `unsafe` / `implemented_by` / `extern` / `debug.skipKernelTC` / `#exit`
     escape hatches, no elaboration-time execution or metaprogramming (`run_cmd`, `#eval`,
     `initialize`, `builtin_initialize`, `macro`, `elab`, `syntax`, `IO.Process`, `IO.FS`,
     `open ... IO`, or check-disabling `set_option`), and imports limited to Lean core,
     Std, Batteries, Mathlib, Aesop, Qq, Plausible;
  2. Lean compiles it with exit code 0 (toolchain from formal/lean-toolchain, Mathlib from formal/);
  3. an audit appended at the end of a temporary copy, run inside Lean, walks every declaration
     the file adds and calls `Lean.collectAxioms` on it: the only axioms allowed are
     propext, Classical.choice and Quot.sound. The audit prints a fresh random nonce, so a file
     cannot fake a pass by printing the success line itself.

Usage
  python tools/lean_check.py Proof.lean [more.lean ...]     check files (full compile when Lean is installed)
  python tools/lean_check.py --static-only Proof.lean        no toolchain needed (what verify-pr.yml runs)
  python tools/lean_check.py --changed origin/main           every .lean added/changed vs a git ref
  python tools/lean_check.py --all                           every .lean under submissions/ and formal/ (except formal/selftest)
  python tools/lean_check.py --expect-fail formal/selftest/should_fail/*.lean
                                                             self-test: each file MUST be rejected

Exit code 0 = every file passed (or, with --expect-fail, every file was rejected).
Install Lean: https://lean-lang.org/install  (elan; the toolchain is pinned in formal/lean-toolchain)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROJECT = ROOT / "formal"
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
ALLOWED_IMPORT_ROOTS = {"Init", "Lean", "Std", "Batteries", "Mathlib", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"}
MATHLIB_ROOTS = {"Mathlib", "Batteries", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"}
SCAN_ROOTS = ("submissions", "formal")
SKIP_PARTS = {"selftest", ".lake"}
COMPILE_TIMEOUT_S = int(os.environ.get("UNSOLVED_LEAN_TIMEOUT", "1500"))
MAX_BYTES = 2 * 1024 * 1024

# Legacy submission predating the `macro` ban: its two local tactic macros (`evalf`, `evalg`)
# only expand `unfold`/`generalize`/`revert`/`split`/`omega`. Keyed by LF-normalized SHA-256
# so any edit immediately removes the exemption; no new file may use `macro`.
GRANDFATHERED_MACRO_SHA256 = frozenset({
    "6d3a82fbd67c89a00a7b7bdc5c07ac8fc56470daa8dd7ee2222c9640507cf43d",
})

FORBIDDEN = [
    (re.compile(r"(?<![\w.'])sorry(?![\w'])"), "`sorry` (unfinished proof)"),
    (re.compile(r"(?<![\w.'])admit(?![\w'])"), "`admit` (unfinished proof)"),
    (re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial|scoped)[ \t]+)*axiom(?![\w'])"),
     "custom `axiom` declaration (only propext, Classical.choice, Quot.sound are allowed)"),
    (re.compile(r"(?<![\w.'])unsafe(?![\w'])"), "`unsafe` code"),
    (re.compile(r"(?<![\w.'])implemented_by(?![\w'])"), "`implemented_by` attribute"),
    (re.compile(r"(?<![\w.'])extern(?![\w'])"), "`extern` attribute"),
    (re.compile(r"debug\.skipKernelTC"), "`debug.skipKernelTC` (skips the kernel check)"),
    (re.compile(r"(?<![\w.'])#exit(?![\w'])"), "`#exit` (stops checking early)"),
    (re.compile(r"(?m)^[ \t]*prelude(?![\w'])"), "`prelude` (files must build on Lean core)"),
    (re.compile(r"(?<![\w.'])native_decide(?![\w'])"), "`native_decide` (trusts compiled code: adds the Lean.ofReduceBool axiom)"),
    (re.compile(r"(?<![\w.'])run_cmd(?![\w'])"), "`run_cmd` (elaboration-time code execution)"),
    (re.compile(r"(?<![\w.'])#eval(?![\w'])"), "`#eval` (elaboration-time code execution)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|unsafe|scoped|local|noncomputable)[ \t]+)*initialize(?![\w'])"),
     "`initialize` (elaboration-time IO hook)"),
    (re.compile(r"(?<![\w.'])builtin_initialize(?![\w'])"), "`builtin_initialize` (elaboration-time IO hook)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|scoped|local)[ \t]+)*(?:macro|macro_rules)(?![\w'])"),
     "`macro` / `macro_rules` (untrusted metaprogramming)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|scoped|local)[ \t]+)*(?:elab|elab_rules|elab_without_expected_type)(?![\w'])"),
     "`elab` (custom elaborator execution)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|scoped|local)[ \t]+)*(?:syntax|declare_syntax_cat)(?![\w'])"),
     "`syntax` (custom syntax extension)"),
    (re.compile(r"(?<![\w.'])IO\.Process(?![\w'])"), "`IO.Process` (subprocess execution)"),
    (re.compile(r"(?<![\w.'])IO\.FS(?![\w'])"), "`IO.FS` (filesystem access)"),
    (re.compile(r"(?<![\w.'])open[ \t]+[^\n;]*(?<![\w.'])(?:_root_\.)?IO(?:\.[\w.]+)?(?![\w'])"),
     "`open ... IO` (IO namespace import)"),
    (re.compile(r"(?<![\w.'])set_option[ \t]+(?:debug\.[\w.]+|warn\.sorry\b|sorryAsError\b|warningAsError[ \t]+false\b|kernel\.[\w.]+|compiler\.[\w.]+|checkBinderAnnotations\b|tactic\.skipAssignedInstances\b|[Ee]lab\.async\b|linter\.all[ \t]+false\b)"),
     "check-disabling `set_option`"),
]

AUDIT = """

/-! Unsolved Science axiom audit, appended by tools/lean_check.py (not part of the submission). -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array String := #[]
  let mut n : Nat := 0
  for (c, _) in env.constants.map₂.toList do
    n := n + 1
    let axs ← _root_.Lean.collectAxioms c
    for a in axs do
      unless allowed.contains a do
        bad := bad.push s!"{c} uses {a}"
  if bad.isEmpty then
    IO.println s!"UNSOLVED_AXIOMS_OK __NONCE__ decls={n}"
  else
    for b in bad do
      IO.println s!"UNSOLVED_BAD_AXIOM __NONCE__ {b}"
"""


@dataclass
class LeanResult:
    path: str
    ok: bool = True
    compiled: bool | None = None
    errors: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    declarations: int | None = None

    def fail(self, msg: str) -> None:
        self.ok = False
        self.errors.append(msg)


def strip_comments_and_strings(src: str) -> str:
    """Remove Lean comments (`--`, nested `/- -/`) and string/char literals, keeping newlines."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        if depth:
            if two == "/-":
                depth += 1; i += 2; continue
            if two == "-/":
                depth -= 1; i += 2; continue
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if two == "/-":
            depth = 1; i += 2; continue
        if two == "--":
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
            out.append('""')
            continue
        if src[i] == "'" and i + 2 < n and (src[i + 2] == "'" or (src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'")):
            # char literal like 'a' or '\n' (identifiers such as h' are untouched)
            prev = src[i - 1] if i else " "
            if not (prev.isalnum() or prev in "_'."):
                i += 4 if src[i + 1] == "\\" else 3
                out.append("' '")
                continue
        out.append(src[i]); i += 1
    return "".join(out)


def imports_of(code: str) -> list[str]:
    mods: list[str] = []
    for m in re.finditer(r"(?m)^[ \t]*import[ \t]+([^\n]+)", code):
        mods += m.group(1).split()
    return mods


def static_scan(path: pathlib.Path, res: LeanResult, audit_only: bool = False) -> str | None:
    if not path.is_file():
        res.fail("file not found")
        return None
    if path.suffix != ".lean":
        res.fail("not a .lean file")
        return None
    if path.stat().st_size > MAX_BYTES:
        res.fail("file larger than 2 MB")
        return None
    try:
        src = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        res.fail("file is not UTF-8 text")
        return None
    code = strip_comments_and_strings(src)
    src_sha256 = hashlib.sha256(src.replace("\r\n", "\n").encode("utf-8")).hexdigest()
    for rx, label in ([] if audit_only else FORBIDDEN):
        if "`macro`" in label and src_sha256 in GRANDFATHERED_MACRO_SHA256:
            continue
        hits = [code.count("\n", 0, m.start()) + 1 for m in rx.finditer(code)]
        if hits:
            res.fail(f"forbidden {label} at line(s) {', '.join(map(str, hits[:8]))}")
    for mod in imports_of(code):
        if mod.split(".")[0] not in ALLOWED_IMPORT_ROOTS:
            res.fail(f"import `{mod}` not allowed (allowed roots: {', '.join(sorted(ALLOWED_IMPORT_ROOTS))})")
    return src


def lean_bin() -> str | None:
    for cand in (shutil.which("lake"), str(pathlib.Path.home() / ".elan" / "bin" / "lake")):
        if cand and pathlib.Path(cand).exists():
            return cand
    return None


def mathlib_ready() -> bool:
    return (PROJECT / ".lake" / "packages" / "mathlib" / ".lake" / "build").is_dir()


def needs_mathlib_src(src: str) -> bool:
    return any(m.split(".")[0] in MATHLIB_ROOTS for m in imports_of(strip_comments_and_strings(src)))


def compile_and_audit(path: pathlib.Path, src: str, res: LeanResult, lake: str, soft_missing_mathlib: bool = False) -> None:
    needs_mathlib = needs_mathlib_src(src)
    if needs_mathlib and not mathlib_ready():
        msg = "this file imports Mathlib: run `cd formal && lake exe cache get` once (downloads prebuilt Mathlib), then re-run"
        if soft_missing_mathlib:
            res.notes.append(msg + "; static scan passed, lean-verify CI will compile it")
        else:
            res.fail(msg)
        return
    nonce = secrets.token_hex(16)
    with tempfile.TemporaryDirectory(prefix="unsolved-lean-") as td:
        tmp = pathlib.Path(td) / "Submission.lean"
        # `import Lean` goes first (header imports may come in any order) so the audit can elaborate
        tmp.write_text("import Lean\n" + src.rstrip() + "\n" + AUDIT.replace("__NONCE__", nonce), encoding="utf-8")
        lean = str(pathlib.Path(lake).with_name("lean"))
        # core-only files skip `lake env` so CI never has to fetch Mathlib for them
        cmd = [lake, "env", "lean", str(tmp)] if needs_mathlib else [lean, str(tmp)]
        try:
            proc = subprocess.run(cmd, cwd=PROJECT, capture_output=True, text=True, timeout=COMPILE_TIMEOUT_S, check=False)
        except subprocess.TimeoutExpired:
            res.compiled = False
            res.fail(f"Lean timed out after {COMPILE_TIMEOUT_S}s")
            return
    out = (proc.stdout or "") + (proc.stderr or "")
    # report line numbers of the original file (the checker prepended one `import Lean` line)
    out_clean = re.sub(re.escape(str(tmp)) + r":(\d+):",
                       lambda m: f"{path.name}:{max(int(m.group(1)) - 1, 1)}:", out)
    res.compiled = proc.returncode == 0
    if proc.returncode != 0:
        errs = [ln for ln in out_clean.splitlines() if "error" in ln.lower()][:12]
        res.fail(f"Lean exited with code {proc.returncode}: " + (" | ".join(errs) or out_clean[-1500:]))
    if re.search(r"declaration uses 'sorry'", out):
        res.fail("Lean reports: declaration uses 'sorry'")
    bad = re.findall(rf"UNSOLVED_BAD_AXIOM {nonce} (.+)", out)
    okm = re.search(rf"UNSOLVED_AXIOMS_OK {nonce} decls=(\d+)", out)
    if bad:
        res.fail("non-standard axioms: " + "; ".join(bad[:10]))
    elif not okm:
        if proc.returncode == 0:
            res.fail("axiom audit did not run to completion (missing signed audit line): the file may stop elaboration early")
    else:
        res.declarations = int(okm.group(1))
        res.notes.append(f"axiom audit passed on {res.declarations} declarations: only {', '.join(ALLOWED_AXIOMS)}")


def check_file(path: pathlib.Path, static_only: bool = False, audit_only: bool = False,
               soft_missing_mathlib: bool = False) -> LeanResult:
    try:
        shown = path.resolve().relative_to(ROOT).as_posix()
    except ValueError:
        shown = str(path)
    res = LeanResult(path=shown)
    src = static_scan(path, res, audit_only)
    if src is None or not res.ok:
        return res
    if static_only:
        res.notes.append("static scan only: full compile + axiom audit runs in lean-verify CI")
        return res
    lake = lean_bin()
    if not lake:
        res.notes.append("Lean toolchain not installed: static scan passed, full compile + axiom audit runs in lean-verify CI "
                         "(install elan: https://lean-lang.org/install)")
        res.compiled = None
        return res
    compile_and_audit(path, src, res, lake, soft_missing_mathlib)
    return res


def changed_lean(base: str) -> list[pathlib.Path]:
    def run(*a: str) -> str:
        return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    try:
        out = run("diff", "--name-only", "--diff-filter=AMR", f"{base}...HEAD")
    except subprocess.CalledProcessError:
        out = run("diff", "--name-only", "--diff-filter=AMR", base, "HEAD")
    return [ROOT / p for p in out.split() if p.endswith(".lean") and p.startswith(SCAN_ROOTS)
            and not SKIP_PARTS.intersection(pathlib.PurePosixPath(p).parts)]


def all_lean() -> list[pathlib.Path]:
    files: list[pathlib.Path] = []
    for r in SCAN_ROOTS:
        files += [p for p in (ROOT / r).rglob("*.lean") if not SKIP_PARTS.intersection(p.relative_to(ROOT).parts)]
    return sorted(files)


def print_result(r: LeanResult, expect_fail: bool = False) -> None:
    tag = ("REJECTED (expected)" if not r.ok else "PASSED (should have failed)") if expect_fail else ("PASS" if r.ok else "FAIL")
    print(f"[{tag}] {r.path}")
    for e in r.errors:
        print(f"   x {e}")
    for nte in r.notes:
        print(f"   - {nte}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--changed", metavar="REF", help="check .lean files added/changed vs REF")
    ap.add_argument("--all", action="store_true", help="check every .lean under submissions/ and formal/")
    ap.add_argument("--static-only", action="store_true")
    ap.add_argument("--expect-fail", action="store_true", help="self-test: every file must be rejected")
    ap.add_argument("--require-compile", action="store_true", help="fail if the Lean toolchain is missing (CI)")
    ap.add_argument("--audit-only", action="store_true",
                    help="self-test the in-Lean audit: skip the keyword scan so only compile + axiom audit can reject")
    ap.add_argument("--plan", metavar="GITHUB_OUTPUT", help="CI: write files=<n> and mathlib=true|false to this file, then exit")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    paths = [pathlib.Path(f).resolve() for f in a.files]
    if a.changed:
        paths += changed_lean(a.changed)
    if a.all:
        paths += all_lean()
    paths = sorted(set(paths))
    if a.plan:
        mathlib = any(needs_mathlib_src(p.read_text(encoding="utf-8", errors="replace")) for p in paths if p.is_file())
        with open(a.plan, "a", encoding="utf-8") as fh:
            fh.write(f"files={len(paths)}\nmathlib={'true' if mathlib else 'false'}\n")
        print(f"plan: {len(paths)} .lean file(s), Mathlib needed: {mathlib}")
        for p in paths:
            print("  " + (p.relative_to(ROOT).as_posix() if p.is_relative_to(ROOT) else str(p)))
        return 0
    if not paths:
        print("No .lean files to check.")
        return 0
    if a.require_compile and not a.static_only and not lean_bin():
        print("Lean toolchain (lake) not found but --require-compile was given", file=sys.stderr)
        return 2
    results = [check_file(p, a.static_only, a.audit_only) for p in paths]
    if a.json:
        print(json.dumps([r.__dict__ for r in results], indent=2))
    else:
        for r in results:
            print_result(r, a.expect_fail)
    if a.expect_fail:
        ok = all(not r.ok for r in results)
        print(f"\nSelf-test: {sum(not r.ok for r in results)}/{len(results)} bad files rejected.")
        return 0 if ok else 1
    if a.require_compile and any(r.ok and r.compiled is not True for r in results):
        print("Some files were not compiled.", file=sys.stderr)
        return 1
    n_ok = sum(r.ok for r in results)
    print(f"\n{n_ok}/{len(results)} Lean file(s) passed.")
    return 0 if n_ok == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
