# D113 plan item 1-E: end-to-end production-switch evidence for J v2 (Shieldstral-3B T128)

Date: 2026-12-17 (UTC; guard stamps run into 2026-12-18Z). Branch `claude/d113-e2e`, base `claude/seal-batch` @ `3986f14b0`.

**This is external evidence (testing, not proof) for D112's production non-vacuity, completeness direction: an honest receipt under `--w16b6j-v2-production` is accepted by the Rust verifier on the real Shieldstral-3B T128 export; the Lean model cannot evaluate the 3B model.**

## Inputs (hashes only; nothing owner-private is copied)

| input | value |
|---|---|
| binary `zk60_classify` (release, `gpu-metal`, example target, 4,458,704 B) | SHA-256 `4c6bab180e8968e08aa207a72e90998ad621280332b8b841b5cef9e56d576c70` |
| prover export `profile.json` | `9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a` |
| separate verifier export copy `profile.json` | `9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a` (identical, so the two exports are distinct directories with the same profile) |
| owner-private 35-token content file | `ba6e5de65586f7e74913cf95611999e473022af1125e4b83da3691064009b8d1` |
| activation directory (52 files, 40,894,464 B), sorted manifest | `20998d6214a77a02223f65d2004f7848c698d63a9d983ebe2aeaafdd109f7808` |
| its `complete.json` | `512cc3826e8cea10d298a6c3ddeb3b23e5092c8492f7197c6ea67a155f4e103f` |
| policy / label | `shieldstral-1.0-3b-moderate-sexual/1` / `zk60-classify-verdict` |

The content file was located through the recorded request manifest of the uniform A29 activation run, and its hash matches. Models directory: the pinned Shieldstral checkpoint under the Astra flashprove runtime `models/` directory (read-only).

## Commands (paths as placeholders)

Build (guard run `797124d8ba77`, `--class build`, exit 0, child wall 71 s, peak RSS 2.03 GiB; `Cargo.lock` unchanged):

```
CARGO_TARGET_DIR=<outside-repo target> python3 scripts/zk60_resource_guard.py run --class build --label claude-d113-e2e-build --need-gib 12 --cap-gib 32 --max-secs 5400 --wait-secs 3600 --result-json <f> --log <f> -- /opt/homebrew/bin/cargo build --release --offline --locked -j 8 --features gpu-metal --manifest-path <wt>/ops/zkp-mvp/gpu-metal/hashline/Cargo.toml --example zk60_classify
```

Run (guard run `1810208631be`, `--class gpu`, exit 0, child wall 378 s, peak RSS 5.80 GiB, peak VRAM 5,238 MiB):

```
python3 scripts/zk60_resource_guard.py run --class gpu --label claude-d113-e2e-run --need-gib 12 --cap-gib 32 --max-secs 3600 --wait-secs 1800 --result-json <f> --log <f> -- python3 d113_e2e_driver.py --binary <zk60_classify> --prove-export <export> --verify-export <verifier-export-copy> --content-file <content-file> --seq-dir <activation-dir> --models-dir <ZK60_MODELS> --summary-out d113_e2e_summary.json --work-dir <scratch outside repo>
```

The driver sets the same environment as the D109 Step 4 run (prover: Metal GPU, `HL_GPU=1 HL_GPU_REQUIRED=1`, `RAYON_NUM_THREADS=8`; verifier and input-owner in fresh CPU processes, `HL_GPU=0`, `RAYON_NUM_THREADS=4`, `--min-bits 97`, `--expect-statement <pin>`). The per-case command templates are in the summary JSON. Pins are derived by the verifier itself from an intentionally wrong `--expect-statement`. Receipts were hashed and deleted by the driver before exit (the scratch directory no longer exists).

## Results

| case | switch | verdict | prove | verify | input-owner | receipt size |
|---|---|---|---|---|---|---|
| 1 production run | `--w16b6j-v2-production` | accepted, `not-flagged`, floor 97 bits | 53.278 s | 39.739 s | 39.126 s, `content-checked` (35, range [0,35]) | 31,311,493 B (28 segments, 31,305,796 B) |
| 2 dev v2 control | `--dev-w16b6j-v2-public-content-only` | accepted, `not-flagged`, floor 97 bits | 52.077 s | 39.032 s | 39.132 s, `content-checked` | 31,331,352 B (segments 31,325,988 B) |
| 3 production receipt under dev v2 verifier | dev v2 verifier, pin of dev v2 | REFUSED, exit 1 | | 29.413 s | | |
| 4 dev v2 receipt under production verifier | production verifier, pin of production | REFUSED, exit 1 | | 29.481 s | | |

Pinned statement identities: production `18522b33a09a3d24ce6b065791d1c7a1b9cff03d267dc60ed8ad7e92d2feb6b8`; dev v2 `8df5458e787f58e47f36ec372dbf4a357a8be2e177df9e1aa37d818e3382915b` (equal to the D109 Step 4 dev v2 identity, so dev v2 is byte-for-byte unchanged by the production registration). Both accepted receipts report run profile string, `T = 128`, `blocks = 26`, `content_length_n = 35`; production: `hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-prod-jv2/1`. Receipt hashes (frame inventory, manifest, `statement.json`) and per-segment sizes are in `d113_e2e_summary.json`.

Both refusals carry the same message: `statement.json: not byte for byte the canonical statement of this run under the verifier's own inputs (B-3: the margin vector, ids, threshold, template and model are re-derived, never taken from the statement)`. The refusal is at the B-3 re-render check, as in Step 4 for v1/v2, not a transcript mismatch deeper in. The refusal is therefore partly a statement-text difference (run profile and scope strings) and not independent evidence that the two proofs differ cryptographically; the transcripts differ through the run profile constructor, which the unit tests of the profile lane cover.

## Notes

- Receipt size difference (about 20 kB between cases 1 and 2) is within the fresh-randomness variance seen in Step 4.
- Peak VRAM here (5,238 MiB) is higher than Step 4's 4,436 MiB (cause not investigated; no other guarded job was live).
- No Rust, Lean or lock file was changed. Nothing owner-private (token ids, activation values, paths) is in this directory.
