# Security Policy

## Scope

We treat the following areas as security-sensitive:

1. **Formal proof gate & Lean 4 compilation** (`tools/lean_check.py`, `.github/workflows/lean-verify.yml`):
   code execution via metaprogramming (`run_cmd`, `#eval`, `initialize`, `macro`, `elab`, `extern`, `unsafe`, `IO`),
   axiom smuggling, sandbox escapes, or kernel-check bypasses.
2. **Registered verifiers & in-silico pipelines** (`verifiers/**`, `tools/sci_check.py`):
   loopholes that allow trivial/invalid payloads to pass, or arbitrary code execution.
3. **CI / GitHub Actions supply chain** (`.github/workflows/**`, `.github/scripts/**`):
   unpinned actions, shell injection, secret exposure, or auto-merge privilege escalation.
4. **Web application & data integrity** (`web/**`, `scripts/build_community.py`):
   XSS, attribution spoofing, or certificate verification bypasses.

## Reporting a Vulnerability

- **Email:** `maintainers@unsolved.science`
- **GitHub:** Open a private security advisory via the repository's **Security → Advisories** tab if enabled.
- Please include reproduction steps, affected file paths or commit SHA, and potential impact.
- **Do not** open public issues or pull requests containing live exploit payloads against CI runners or production pages before a fix is merged.

## Response & Disclosure

- We aim to acknowledge reports within **72 hours**.
- Once a patch is verified and merged onto `main`, we publish a neutral summary in `CORRECTIONS.md` and `CHANGELOG.md`.
- Reporters who wish to be credited may specify their preferred handle or remain anonymous.
