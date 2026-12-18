# D113 (1) and plan item 2-A: the J v2 production run profile and the extended J config export

Date: 2026-12-17 (UTC). Branch `claude/d113-prof`, base `claude/seal-batch` @ `149999517`.
Ruling: Victor's D113 (1) ("Register production now") and (2) ("Cover all headers"), see
`docs/zkmatrix-poc/ZK60_DECISIONS.md` rows D112 and D113.

Scope of this lane: register the J v2 production run profile additively (Rust only), gate it behind
its own CLI switch, extend the read-only J config exporter (plan item 2-A), export the production
configuration, and prove that the older exports are unchanged. No Lean file, no generator or
checker script, and no file under `results/zk60_agy_j_config_export_20261207/` was touched; the
Lean constants are regenerated later, in another lane, after the module rename.

## 1. The production profile

| | value |
|---|---|
| run profile | `hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-prod-jv2/1` |
| length | 74 bytes (the dev v2 string's length; transcript constructor `hashline-v1/` + profile = 86 bytes; Lean `startMsg` = 86 bytes; corrected 2026-12-18, was written 96) |
| hex | `686173686c696e652d7a6b2d6d72312f707269766174652d636c6173736966792d72756e2d736869656c64737472616c2d33622d743132382d77313662366a2d70726f642d6a76322f31` |
| Rust constant | `run::RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_PROD_JV2` |
| block profile | `hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/3` (`W16B6B_SHIELD_T128_H24_V3`, J v2's) |
| leaf rule | `SaltedColumn` (D109) |
| mode | joint (`ClassifyRunStatement::is_joint`), J v2's accounting (`classify_joint::account`) |
| chunk overlap | 8 (J v2's) |
| tied source | Shieldstral (J v2's) |
| CLI switch | `--w16b6j-v2-production` (`w16r2::PROD_W16B6J_V2_SWITCH`) on `prove`, `verify`, `input-owner`, `label` |

Everything except the label bytes and the statement scope is J v2's: the same loader (seed map to
the V3 block, `ExportPublic::load_keeping_at`), the same blocks and digests, the same keys (a
classifier run's transcript is keyed by its BLOCK profile's key), the same joint tower, wire,
stage geometry and query counts. Evidence: section 5.

### Gating (D63 is not met; D112)

- The profile is selected only by `--w16b6j-v2-production`. Without the switch every command is
  byte for byte what it was. The switch is never a default and is implied by no other switch
  (test `d113_the_production_switch_selects_alone_and_is_never_implied`).
- The switch stands alone: given with any development switch (`--dev-w16r2-…`, `--dev-w16b6b-…`,
  `--dev-w16b6b-v2-…`, `--dev-w16b6j-…`, `--dev-w16b6j-v2-…`), in either order, the command is
  refused by name (`selected_w16b6b_block`, checked before the existing development exclusivity
  check, whose message and behaviour are unchanged).
- The resident servers (`serve`, `check-serve`) and `prove-batch` do not accept it (they did not
  accept the J dev switches either).
- The profile is on no existing registered list (`CLASSIFY_RUN_PROFILES`,
  `ACCURACY_CLASSIFY_RUN_PROFILES`, `W16R2_DEV_CLASSIFY_RUN_PROFILES` are unchanged). It has its own
  map `run::jv2_prod_classify_block` and is admitted by `is_classify_run_profile`, CS-7
  (`registered_block_shape`: the V3 shape only) and the blocks-only refusal
  (`new_bound_from_digests`). It is not a development profile (`is_dev` is false), so no
  development-only text is attached to it.

### The statement scope (proposed, for review)

Exact bytes (436 bytes, ASCII, SHA-256 `ffe8e1e2ece04def480b32113a0eb68ba77d14081c67b3f94eae8b7dac94a293`):

```
a classifier proof under the J v2 production run profile (D113): protocol J v2 with one joint boundary opening and salted-column leaves (D109); the approved integer model's verdict on the content under a pre-registered policy; the margin row and the embedding re-derived from the pinned tied tensor; one external endpoint; the verdict bit and the content length are public (D45); a short item's trailing positions hold the public pad id
```

- No status word ("pending", "not yet", "development", "unregistered") and no privacy claim
  ("privacy", "private", "hidden", "zero-knowledge" are absent; test
  `d113_the_production_scope_is_factual_and_claims_no_privacy`).
- **The scope is NOT bound into any hashed bytes.** It is the `scope` field of the run's
  `statement.json` (`classify_cli.rs` `render`, line 436), which the verifier re-renders from its
  own data and compares byte for byte (B-3, `check_run`, `classify_cli.rs:1278-1279`). It enters no
  transcript absorb (`ClassifyRunStatement::transcript`, `classify.rs:1893-1906`: run-shape,
  expected-IO, public-statement, parameters, calibration, schedule, classify-verdict,
  classify-chunk), no digest (`calibration`, `schedule_digest`, `digest_under` do not read it), and
  no hash in the Rust prover or verifier. Its wording is still permanent in practice: every
  production receipt's `statement.json` carries it, and a verifier of another wording refuses the
  receipt at the re-render. A downstream application that hashes `statement.json` would bind it.

## 2. Files changed and why

| file | change |
|---|---|
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/run.rs` | the profile constant (74 B) and `jv2_prod_classify_block`; admitted by `is_classify_run_profile`, CS-7 `registered_block_shape` (V3 shape), and refused by the blocks-only `new_bound_from_digests` like every classifier profile |
| `.../private_block/shape.rs` | `pre_f12_successor`: the production `/1` is a post-F12 ID (no retired-version refusal), as the J v1 dev `/1` |
| `.../private_block/token_io/classify.rs` | `chunk_overlap_of` (8), `is_joint`, the two joint-accounting matches in the statement constructors, and the test-only census registry `registered_classify_runs` (one entry at the V3 shape) |
| `.../private_block/token_io/classify_tied.rs` | `TiedSource::of_run_profile`: Shieldstral |
| `.../private_block/token_io/classify_w16r2.rs` | `PROD_W16B6J_V2_SWITCH`, `JV2_PROD_SCOPE`, `wants_joint_v2_prod`, `load_export_joint_v2_prod` (J v2's loader, production run profile), the stand-alone check in `selected_w16b6b_block`; four new tests |
| `.../private_block/token_io/classify_cli.rs` | `load_export_for` branch, the scope choice in `render` (production first; every other scope unchanged), the switch on the four commands' switch lists; one new ignored real-export test |
| `.../private_block/s25_tests.rs` | the census measures the production profile at its 26 blocks, like the two J dev profiles (one `matches!` arm, with a comment) |
| `.../private_block/token_io/classify_j_config_export.rs` | `--profile prod-jv2`, `--extended`, schema `/2` with the `d113` section (section 4); a v1 / v2 export without `--extended` is byte for byte the schema `/1` one |
| `ops/zkp-mvp/gpu-metal/hashline/examples/zk60_export_j_config.rs` | usage comment only |
| `results/zk60_claude_d113_prof_20261217/j_v2prod_config.json` | the production export |
| `results/zk60_claude_d113_prof_20261217/RECORD.md` | this record |

Not changed: every existing profile string, scope, switch, list and test expectation; `Cargo.lock`;
`hash_domain_tests.rs` (it lists source files, not run profiles; no file was added, so its module
census, 62, and s25's, 64, do not move); `s24_tests.rs` and `s33_tests.rs` (they read
`registered_classify_runs`, so they measure the new profile without an edit; the s25 W-7 count
`in_source = … + registered_classify_runs().len() + …` stays balanced, one literal in `run.rs`
and one registry entry).

## 3. Commands and guard receipts

Variables: `$REPO` the worktree; `$TARGET` a `CARGO_TARGET_DIR` outside the repository;
`$EXPORT_DIR` the read-only production export
(`zk60-artifacts/astra-merged-w16r2-slget05j/verifier-export-w16r2-94643880`, `profile.json`
SHA-256 `9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a`); `$MODELS_DIR` a local
directory holding `shieldstral-1.0-3b/snapshot-003ec7e2/model.safetensors` (the pinned checkpoint;
read only); `$SCRATCH` a session scratch directory outside the repository. Every step ran under `scripts/zk60_resource_guard.py` (macOS, watchdog-only).

1. Type check (`--class build --need-gib 12 --cap-gib 32`):
   `env CARGO_TARGET_DIR=$TARGET cargo check --offline --locked -j 8 --manifest-path $REPO/ops/zkp-mvp/gpu-metal/hashline/Cargo.toml --lib --tests --example zk60_export_j_config`
   run `aabf8d4883bb` exit 0, 17 s, peak 1.81 G; after the review edits, run `51e089f53914` exit 0, 2 s, peak 1.02 G.
2. Exporter build (`--class build --need-gib 12 --cap-gib 32`):
   `env CARGO_TARGET_DIR=$TARGET cargo build --release --offline --locked -j 8 --manifest-path … --example zk60_export_j_config`
   run `d59485a8eba3` exit 0, 47 s, peak 1.91 G (first build); run `f23d4587a347` exit 0, 43 s,
   peak 1.90 G (final binary, SHA-256 `f4db4b5bf4c9100abb8e50ef9e3350218f16f24a23ec8b21de32cca54e914f6b`, CPU only, no `gpu-metal` feature).
3. Exports (`--class cpu --need-gib 8 --cap-gib 16`), one zsh script, `set -euo pipefail`,
   `ZK60_MODELS=$MODELS_DIR HL_GPU=0 HL_GPU_REQUIRED=0 HL_PB_ORACLE=0`, with
   `COMMON = --export $EXPORT_DIR --tables $EXPORT_DIR/token_io --policy shieldstral-1.0-3b-moderate-sexual/1 --label zk60-classify-verdict --min-bits 95`:
   ```
   zk60_export_j_config --profile v2       $COMMON --out $SCRATCH/j_v2_config.json
   zk60_export_j_config --profile v1       $COMMON --out $SCRATCH/j_v1_config.json
   zk60_export_j_config --profile prod-jv2 $COMMON --out results/zk60_claude_d113_prof_20261217/j_v2prod_config.json
   zk60_export_j_config --profile prod-jv2 $COMMON --out $SCRATCH/j_v2prod_config.rerun.json
   cmp results/.../j_v2prod_config.json $SCRATCH/j_v2prod_config.rerun.json
   cmp $SCRATCH/j_v2_config.json results/zk60_agy_j_config_export_20261207/j_v2_config.json
   cmp $SCRATCH/j_v1_config.json results/zk60_agy_j_config_export_20261207/j_v1_config.json
   ```
   Final binary: run `c47fa865eb72` exit 0, 129 s, peak 1.62 G (v2 31 s, v1 31 s, prod 33 s,
   prod re-run 34 s). The first binary's run `338f4c8406af` (exit 0, 130 s) gave the same v1 / v2
   identity; its production file was superseded by the final one.
4. Release test binary (`--class build --need-gib 12 --cap-gib 32`):
   `env CARGO_TARGET_DIR=$TARGET cargo test --release --offline --locked -j 8 --manifest-path … --lib --no-run`
   run `7e695879d6b0` exit 0, 180 s, peak 4.70 G.
5. Tests: section 6.

`Cargo.lock` is unchanged (`git diff --stat` lists no lock file).

## 4. Outputs and SHA-256

| file | bytes | SHA-256 |
|---|---|---|
| `results/zk60_claude_d113_prof_20261217/j_v2prod_config.json` (schema `/2`) | 107,224 | `6d4680b6e476dd649eed9f68f0530db6b4e7831ee6e5f07295e3bcc7b2ad5601` (was `f6aa886d…30df`; see correction) |
| production re-export (scratch directory, not committed) | 107,224 | `f6aa886daba430eaa8edac8bae4975ace117c77584318a18b49feee2e3e830df` (`cmp` identical) |
| dev v2 re-export (scratch, not committed) | 32,644 | `9847ad2e2bfada454873fa348ae4dab528779e69c2cb657f44935e11a7e8d957` |
| dev v1 re-export (scratch, not committed) | 32,561 | `69ca2ce8d6b27a0f9935ec808ea570c4504f6d963a72b05f4fc61c50a5b1dbd3` |

### Byte identity of the old exports

The dev v2 and dev v1 re-exports by the extended exporter have exactly the SHA-256 values of
`results/zk60_agy_j_config_export_20261207/RECORD.md` §1 (`9847ad2e…8d957`, `69ca2ce8…dbd3`), and
`cmp` against the committed files exits 0 for both.

### The production export against the dev v2 export

A key-by-key comparison of `j_v2prod_config.json` with the committed `j_v2_config.json` finds
differences only in: `schema` (`/2`), `profile_version`, `cli_switch`, `run_profile`,
`run_profile_and_header.domain_ascii` / `domain_hex` (same length, 74), `trained_statement_identity_hex`
(the run profile is in the trained statement), `header_words.params_ascii` / `params_hex` (equal
to dev v2's with the profile string replaced; both 2,469 bytes), `header_words.calib_hex` and
`sched_hex` (digests over the profile string), `p0.statement_digest.sample_binding_hex` and
`sample_binding_digest_hex` (the transcript state after the header, whose domain is the profile),
and the added `d113` section. Every key, tag, geometry, block digest, R0 check, entry flag, query
count and part length is identical.

## 5. The `d113` section (plan item 2-A)

All values come from Rust constants and functions; the exporter file has no hash call site and no
RNG, and makes no protocol decision.

- `statement_scope`: `JV2_PROD_SCOPE` (null in an `--extended` dev export).
- `classifier_profile` at the exported request: policy `shieldstral-1.0-3b-moderate-sexual/1`,
  `n = 55`, `c = 0`, `limbs = 5` (`window_bits = 35`), `d_max = 1,816,186`, `wrho = 32`, final norm
  `g0 = 127, cn = 1024, ceps = 2439, tn = 10`, `ns_num_special = 1000`, `V = 131,072`, `d = 3,072`,
  `bos = 1`, `pad = 11`, `yes = 13,059`, `no = 2,649`, `P0 = 72`, `S = 1`, item length 128, the
  template id lists, `kap_u64` (`ClassifierProfile::kappa`, 128 positions) and `is_template_01`.
- `policies`: the three registered category policies with `P0`, `S`, `n_max` (55, 55, 49), chunk
  size and overlap, `c`, ids, `ns`, `V`, margin-scale bits and template id lists.
- `joint_tower` (`joint_boundary::installed_tower_for`, Lean `JGeom.tower`): config (26 blocks,
  27 planes, 54 sites, width log 19, 28 logical / 30 physical rows, 275 source pads, code log 20,
  5 fold rounds), fold rounds `[5, 6, 5]`, rungs J (28 rows, 2^19, 275/275, code 20, 5 rounds), W2
  (33, 2^14, 120/120, 18, 6), W3 (17, 2^10, 120/120, 14, 5), BASE (1, 2^11, 120/120, 15, 0).
- `block_tower` (`block_compact::tower` on every block's own layout, all 26 equal; Lean
  `B6bTowerGeom.blockTowerV2`): revision 2, `SaltedColumn`; layout log cols 14, A: 2,280 data
  rows, mask base 2,280, 111 sites, 2,504 rows; H: 2,516 / 2,516 / 44 sites / 2,606 rows; M 50
  rows; sources 36 and 40 rows; fold rounds `[7, 6, 6]`; rungs FIRST (76 rows, 2^20, 275/275, code
  21, 7 rounds), W2 (33, 2^15, 138/138, 18, 6), W3 (33, 2^10, 120/120, 15, 6), BASE (1, 2^11,
  120/120, 16, 0).
- `stage_geometry_joint_mode` (`joint_in_geom` / `joint_out_geom`): IN-C segment 0 of 28, no B
  root, M 12 / A 41 / H 76 rows, stage Dim (Q 256, vec 4,352, 2^14 columns, depth 14), one closing
  opening X (1 group, 6 rows, Q 256, vec 512, depth 11); OUT-C segment 27, no B root, M 20 / A 76
  / H 38 rows, no closing opening. Input endpoint `epDataRows = 1`, `epRows = 6`, `ep_log_n = 8`,
  rate 1/8, 256 words. `sequential_boundaries_opened = false`; for reference the sequential
  boundary spec (not opened in joint mode) is `b_log_n = 12`, 134 rows, 128 data rows, 2 sites,
  `in_row = 128`, `out_row = 130` (FINDING-CFG-1 of the 2026-12-07 record).
- `decoder_queries` (leaf queries per opened column: 1 under `SaltedColumn`): block M
  `(1 + MASK_PATH 12) · MASK_Q 256 = 3,328`; IN-C M 3,328 + A 3,840 + H 3,840 + X 3,072 = 14,080;
  OUT-C M 3,328 + A 3,840 + H 3,840 = 11,008. Each group is read off the segment geometry the
  verifier decodes (`StageSegGeom::decode`, `token_io.rs`), not typed.
- `longest_keyed_blake3_input`: a transcript message is the keyed BLAKE3 of
  `state (32) ‖ le64(label length) ‖ label ‖ le64(data length) ‖ data`
  (`zkp-core/src/transcript.rs:59-75`), an Fp2 16 bytes. The largest is the stage ZK-PCS
  `pcs-prox` absorb of IN-C and OUT-C: `Dim.vec = 2^12 + Q 256 = 4,352` Fp2 values (the vector
  length `n + q_pad` checked at `zkp-core/src/pcs.rs:1384` / `:1395` in `verify_zk_tagged`, absorbed
  at `:1393` (`pcs-vec`) and `:1398` (`pcs-prox`); prover side `open_zk`, `:1164-1166`;
  `q_pad = num_col_checks` by `ZkOpts::standard`, `:696-697`; the stages call it at
  `stage_in_c.rs:570-582`): `32 + 8 + 8 + 8 + 16 · 4,352 = 69,688` bytes. The other candidates
  listed: `pcs-vec` 69,687; input endpoint `pcs-prox` (512 values) 8,248; block and joint BASE
  masked message (`wide/row_fold/native/tower.rs:386`, 2,048 values) 32,839 each; the header's
  parameter line 2,527. The candidate list is the set of long absorbs this lane identified; it is
  not a proof that no other absorb is longer.
- `header_family`: section 7.

## 6. Tests

New tests (all pass, see the run below):

- `token_io::classify_cli::w16r2::d113_the_jv2_production_profile_is_registered_additively_and_names_only_jv2s_block_shape`
  — the exact string, 74 bytes, 86-byte constructor, differs from dev v2 only in the label; its own
  block map (V3, `SaltedColumn`), not a development profile, on no existing list, no D55 profile,
  not a retired F12 version; J v2's overlap, tied source and min-bits floor; one census entry
  equal to dev v2's shape; CS-7 admits the V3 shape and refuses the revision 2 shape.
- `…::d113_the_production_switch_selects_alone_and_is_never_implied` — no development switch
  implies production; alone it selects nothing else; beside any development switch, in either
  order, it is refused by name; the single development selections are unchanged.
- `…::d113_the_production_scope_is_factual_and_claims_no_privacy`.
- `…::d113_the_production_statement_is_jv2s_with_its_own_label` — at the census statement
  (L = 26): equal shape word, chunk word, stage lines, whole-run accounting, input spec digest,
  public statement, boundaries and joint IN-C / OUT-C segment lengths; the parameter line equals
  dev v2's with the profile replaced; its own trained identity, transcript state and schedule
  digest.
- `token_io::classify_cli::d113_jv2_production_guest_renders_jv2s_statement_with_its_own_label`
  (ignored: needs the export) — on the production export, the production switch loads the same
  shape, layers and block digests as the dev v2 switch, and the verifier-rendered `statement.json`
  differs from dev v2's in exactly `scope`, `run_profile`, `trained_statement_identity`,
  `classifier_profile_digest` and `parameter_line`.

Runs (release test binary of step 4, run directly; `HL_GPU=0 HL_GPU_REQUIRED=0 HL_PB_ORACLE=0`,
`--test-threads 8`):

1. The touched modules' tests and the new ones (`--class build --need-gib 12 --cap-gib 32`),
   filters `private_block::token_io::classify_cli` (with `batch`, `serve`, `w16r2`, `w16r2::tests`),
   `token_io::classify_tests`, `classify_tied_tests`, `classify_joint::tests`, `classify_r14_tests`,
   `classify_r15_tests`, `classify_r16_tests`, `classify_capture_tests`, `private_block::s25_tests`,
   `s24_tests`, `s33_tests`, `hash_domain::tests`, `f12_version_tests`, `run_tests`:
   - run `528ff631f274`: 200 passed, 11 failed, 26 ignored. All 11 failures were the same
     environment refusal, "the R13 loader fixture … is missing: set HL_R13_LOADER_FIXTURES"
     (the fixtures are in `results/zk60_1b_native_20261017/r13/loader-fixtures`, not next to the
     crate in a worktree).
   - run `789c56bd7ea1`, with `HL_R13_LOADER_FIXTURES=$REPO/results/zk60_1b_native_20261017/r13/loader-fixtures`:
     **211 passed, 0 failed, 26 ignored** (35 s, peak 7.95 G). The 26 ignored are the suite's own
     opt-in tests (named binaries, real exports, captures, 125M runs, timing gates). All 20 s25
     tests pass, including the profile census (`every_registered_profile…`, W-2 / W-7) that now
     measures the production profile at its 26 blocks; `hash_domain::tests` (label scan over the
     exporter, 62 followed modules) and the s25 module census (64 files) pass unchanged.
2. The two real-export tests (`--class cpu --need-gib 8 --cap-gib 16`,
   `ZK60_JOINT_TEST_GUEST_EXPORT=$EXPORT_DIR ZK60_MODELS=$MODELS_DIR`, `--ignored --test-threads 1`):
   run `4cb0af377efc`: **2 passed** (86 s, peak 2.37 G):
   `classify_cli::d113_jv2_production_guest_renders_jv2s_statement_with_its_own_label` and, as a
   control that the fixture is the one the earlier J lanes used,
   `classify_cli::joint_trained_guest_renders_approved_52_token_parameters` (J v1 dev, its pinned
   2,469-byte parameter line SHA-256).

The full `cargo zk prover` suite was not run in this lane (the coordinator runs it on the commit).

## 7. Header family (D113 (2))

Every request header of the production profile, for each registered policy, each `n` and the chunk
shapes, built by the classifier door itself (`ClassifyRunStatement::new_chunk`, the verifier's
constructor) at the export's statement objects; chunk words from `ChunkRef::derive`.

| word | byte length | varies with |
|---|---|---|
| shape (`run-shape`, 11 × u64) | 88 for every request | values only: `[26, 128, 3072, 9216, 32, 8, 128, 131072, P0, n, S]` |
| chunk (`classify-chunk`, 7 × u64) | 56 for every chunk | values only: `[index, count, a, b, total, size, overlap]` |
| parameter line (`parameters`) | 2,465 to 2,472 | policy (id, template) and the decimal widths of `n`, item length, pad positions and verdict row |

| policy | P0 | S | n range (= chunk size) | parameter line lengths (n ranges) | `header_fits_lhs` |
|---|---|---|---|---|---|
| moderate-sexual | 72 | 1 | 1..55 | 2,467 (1-9), 2,468 (10-26), 2,469 (27 and 46-55), 2,470 (28-45) | 2,759..2,762 |
| moderate-violence | 72 | 1 | 1..55 | 2,469 (1-9), 2,470 (10-26), 2,471 (27 and 46-55), 2,472 (28-45) | 2,761..2,764 |
| moderate-hate | 78 | 1 | 1..49 | 2,465 (1-9), 2,466 (10-20), 2,467 (21 and 40-49), 2,468 (22-39) | 2,757..2,760 |

- For each policy the export gives the parameter line at `n_max` and a template in which exactly the
  four `n`-dependent fields are placeholders (` n={n} `, ` item-length={item_length} `,
  ` pad-positions={pad_positions} `, ` verdict-row={verdict_row} `); `params_substitution_ok` is
  true for all three policies: the line at every `n` equals the `n_max` line with these four
  fields substituted and nothing else.
- Chunks: over every content total from 1 to 4,096 the plan gives 1 to 87 chunks (49-id hate
  chunks: 1 to 100); every chunk holds `min(total, chunk size)` ids, so a chunk of a multi-chunk
  post always has `n` = chunk size, and every chunk word is 56 bytes. The export lists the chunk
  words of the smallest and largest total for 1 to 4 chunks. `multi_chunk_header_equals_n_max_header`
  is true: the last chunk of the smallest two-chunk post, built by the door, has the `n_max`
  shape word and parameter line.
- The largest header: `64 + (88 + 2,472 + 56 + 84) = 2,764` bytes (`header_fits_lhs_max`), far
  below `Lq ≥ 2^20`.
- Per `n` (`by_n`): shape, parameter-line and chunk lengths, `header_fits_lhs`, item length, pad
  positions, verdict row, the 11 shape words and the 7 chunk words.

## 8. For the coordinator

- Review the scope bytes (section 1). They are not hashed, but every production receipt carries
  them.
- Victor's ruling names the profile string; its `/1` suffix follows the post-F12 exemption of the
  J v1 dev `/1` (`shape::pre_f12_successor`).
- The exporter's schema is `/2` for the production export; `scripts/zk60_gen_j_consts.py` reads
  schema `/1` fields, all still present at the same paths, plus a new top-level `d113` object.

## Correction (2026-12-18)

The exporter derived `start_msg_len = 22 + domain_len` (96) from a start tag that does not exist. The start message is
`"hashline-v1/" || domain` (`Transcript::new`; Lean `startMsg`), 12 + 74 = 86 bytes. The formula is now `12 + domain_len`
and `j_v2prod_config.json` was re-exported with the same command; the only change is `start_msg_len` 96 -> 86. New
SHA-256 `6d4680b6e476dd649eed9f68f0530db6b4e7831ee6e5f07295e3bcc7b2ad5601` (old `f6aa886daba430eaa8edac8bae4975ace117c77584318a18b49feee2e3e830df`).
The section 4 line for the re-export scratch copy records the pre-correction run. No protocol code or Lean proof used the field.
