# Generated vs. Committed Data Files (`web/data/`)

## Why committed snapshots can lag behind `submissions/`

Files under `submissions/` are the **source of truth** for all community contributions.
When `.github/workflows/deploy.yml` runs (on every push to `main` and every 15 minutes),
it executes `python scripts/build_community.py --strict` and deploys the freshly rebuilt
feeds directly to Cloudflare Pages without committing them back to Git:

- `web/data/leaderboard.json`
- `web/data/verified.json`
- `web/data/graveyard.json`
- `web/data/empirical_track.json`
- `web/data/benchmark.json`

Keeping deploy-time rebuilds out of Git prevents merge conflicts across hundreds of
concurrent contributor pull requests. Committed copies in `web/data/` serve as CI baseline
snapshots and local fallback fixtures.

## Regenerating locally

```bash
python scripts/build_community.py
```

To rebuild only `/verified` without re-running verifiers:

```bash
python scripts/build_community.py --verified-only
```

## Verifying certificates

Every leaderboard record includes a content-addressed certificate (`payload_sha256`, and
an Ed25519 signature when `UNSOLVED_ED25519_PRIVATE_KEY` is configured at deploy time).
Verify any certificate or `leaderboard.json` file offline with:

```bash
python scripts/verify_certificate.py web/data/leaderboard.json
```
