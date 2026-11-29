# formal/ · Lean 4 verification for Unsolved Science

This folder pins the Lean toolchain and Mathlib used to check every `.lean` proof in the repository.

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
- `lakefile.toml` / `lake-manifest.json`: Mathlib `v4.36.0`
- `examples/`: proofs that must pass (Lean core only, and with Mathlib)
- `selftest/should_fail/`, `selftest/audit_must_fail/`: proofs that must be rejected (CI self-test of the checker)

## The rule (same as Physics in Lean and Left to Solve)

A proof passes only if:

1. Lean compiles it with exit code 0;
2. it contains no `sorry`, `admit` or `axiom` declarations, and no escape hatches
   (`unsafe`, `implemented_by`, `extern`, `native_decide`, `debug.skipKernelTC`, `#exit`, `prelude`);
3. every declaration it adds depends only on `propext`, `Classical.choice` and `Quot.sound`.
   `tools/lean_check.py` appends an audit to a temporary copy that calls `Lean.collectAxioms` on each
   declaration and prints a random nonce, so a file cannot fake the success line;
4. imports stay within Lean core, Std, Batteries, Mathlib, Aesop, Qq and Plausible.

## Check locally

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
python tools/lean_check.py ./Proof.lean                 # core-only proofs: works right away
(cd formal && lake exe cache get)                        # once, if your proof imports Mathlib
python tools/lean_check.py ./Proof.lean
python tools/unsolved.py verify PHYS-0002 ./Proof.lean   # same check + the Lean libraries matched to the problem
```

## Submit

```bash
python tools/unsolved.py submit PHYS-0002 --code ./Proof.lean --summary "What the theorem proves" --author <github-handle> --open-pr
```

The proof lands in `submissions/solutions/<ID>/artifacts/<name>/`. On the pull request,
`.github/workflows/lean-verify.yml` installs Lean with elan, fetches prebuilt Mathlib when needed, runs the
self-tests, then runs `tools/lean_check.py --require-compile` on every added or changed `.lean` file. A maintainer
still confirms that the theorem states the open problem: a clean proof of a weaker statement is not a solution.

## Which library to build on

`python tools/unsolved.py lean-libs <ID>` or the "Formal Verification · Lean 4" box on each problem page.
The full list lives in `web/data/lean-libraries.json` (built by `scripts/build_lean_libraries.py`).

## Credits

Physics libraries: [Physics in Lean](https://github.com/richardsondx/physics-in-lean) by Richardson Dackam (MIT).
Mathlib, Physlib and Batteries by the leanprover-community; CSLib by the Lean FRO and contributors; every other
library by its listed authors. Unsolved Science links to these projects and does not host or relicense them.
