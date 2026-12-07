# D109 Salted-Leaf Profile J v2 Implementation Record

- **Decision:** D109 (`docs/zkmatrix-poc/ZK60_DECISIONS.md`)
- **Brief:** `docs/zkmatrix-poc/ZK60_D109_SALTED_LEAF_BRIEF.md`
- **Branch:** `agy/salted-leaf-j2` (base `d1f80e878`, `origin/perf/zk-batch-optimizations`)
- **Worktree:** `.agy-worktrees/salted-leaf-j2`

---

## Step 1: Lean Model Twins and Corpus Checker (§5)

### Commits
- `fe4c18678`: `D109 Lean twins: single-query salted column leaf (ExecMerkleSalted, ProverCommitSalted, HonestShieldProgSalted, L5SaltedCheck)`
- `e56acac27`: initial `results/zk60_agy_salted_leaf_20261207/RECORD.md`
- `a385931ca`: `zk60(formal): address D109 Step 1 review fixes (saltedMerkleTreeProg, L5SaltedCheck strict parse, refusal fixtures)`
  - Strictly new files only (`0` existing Lean files modified, including `formal/ZK60Formal.lean` kept untouched per brief §5).

### New Lean Modules (4 files)
1. `formal/ZK60Formal/ExecMerkleSalted.lean` (`ZK60.Exec`, `ZK60.Exec.Salted`):
   - `saltedColLeaf (H : HIn → Dig) (tag : MTag) (s : Dig) (col : List Fp) : Dig := H ⟨tag.leaf, s.toList ++ colBytes col⟩`
   - `verifyColumnSalted`: executable single-query column verifier (path depth, column length, `verifyPath` from `saltedColLeaf`)
   - Length separation: `saltColBytes_length` (`32 + 8 * col.length`), `saltColBytes_length_ne_47`
   - Binding for the new leaf: `splitSaltCol` / `splitSaltCol_append`, `saltedColLeafQ_inj`, `saltedColLeaf_binding_local`, `saltedColLeaf_collision` (review fix 1: deleted vacuous `saltedColLeaf_binding_of_inj`, which assumed `Function.Injective H` on infinite `HIn` into finite `Dig`)
   - One-query Merkle model & ROM binding: `SaltedMerkleEnc`, `saltedMerkleEnc`, `foldPath_eq_climbSalted`, `verifyColumnSalted_iff`, `saltedMerkleEncB` (`L ≥ 64`, `L ≥ 32 + 8 * rows`), `opensSaltedB_iff`, `exec_merkle_binding_salted` and `exec_merkle_binding_salted_pair` (`collBound (q + 2 * (h + 1)) Dig`, vs. v1's `q + 2 * (h + 2)`)
   - Non-vacuity (`ZK60.Exec.Salted.nonVacuitySpec` / `nonVacuity`) and negative controls (`salted_fixture_checks`).
2. `formal/ZK60Formal/Lib/SegmentRun/JHonest/ProverCommitSalted.lean` (`ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted`):
   - `authenticateSalted`, `commitRowsWithS`, `commitRowsS`, `openingS`
   - `commitRowsWithS_total`, `commitS_after_switch`, `committed_column_verifies_salted`
   - Non-vacuity (`nonVacuitySpec` / `nonVacuity`, `STRONG`) and negative controls (`saltedOracle_fixture`).
3. `formal/ZK60Formal/HonestShieldProgSalted.lean` (`ZK60.HonestShield`, `ZK60.HonestShield.Salted`):
   - `leafAtSalted`, `rootOfSalted`, `pathOfSalted`, `verifyPath_honest_salted`, `verifyColumnSalted_honest`
   - One-query `RootProg` twins: `saltedColLeafColP`, `saltedColLeafP`, `rootOfSaltedP` (`Sep key` for all `key`, `SqLE 0`, exact `final_eq`)
   - Review fix 3: full pure-`.pt` (`0` `.dep` queries) salted `merkleTreeProg` twin built with existing `PProg.andThen`, `PurePt`, and `buildLevelsProg` (`saltedLeafLayerAux`, `saltedLeafLayerPProg`, `saltedMerkleTreeProg`, `saltedMerkleTableProg`, `saltedMerkleMaskTableProg_run`), proving exact `.run G` agreement with `rootOfSalted`/`pathOfSalted`, `PurePt (2^d + (2^d - 1))` (`PtLE`, `QLE`, `DepStrict`, `DepAbsorbed`, `∀ S, DepIn S`), and `shdP_zkPad_ne_saltedColLeaf`
   - Review fix 4: `saltedMerkleTableProg_fixture` and `saltedRootProg_refusal_fixture` (tampered column, tampered salt, and v1 two-step leaf all refused against v2 root).
4. `formal/ZK60Formal/L5SaltedCheck.lean` (`ZK60.Exec.L5Salted`, standalone `main` corpus checker):
   - Review fix 2: strictly refuses unknown, wrong-arity, or out-of-block lines (`s.bad line`, witnessed by `l5Salted_refusal_fixture`), verifies `MTAG` key derivation against Lean's `Blake3.deriveKey` for v2 profiles, and replaces weak `MSLEAF_NE` with exact `MSLEAF_V1`, `MSLEAF_NODE`, `MSLEAF_ORDER` plus positive/negative/cross-rule `MKS` and `PCSS`/`PCSG`/`PCSP`/`PCSC`/`PCSSEND` records.

### Gate Verification (`agysalt-g1`, `agysalt-g2`)
- Initial gate `agysalt-g1` (`fe4c18678`):
  - Gate log `zk_agysalt-g1.out` SHA-256: `8ba015311ada24e7d9acc01642303244d407e88f1477b492cf20242c7d8e7807`
  - `zk lean: PASSED` (1,301 source modules, 484 witnesses, 1,216 modules / 45,396 declarations `AXIOMS OK`).
- Post-review gate `agysalt-g2` (`a385931ca`):
  - Gate log `zk_agysalt-g2.out` SHA-256: `c9929f3229a330ec7908c00a3d9e3c979b8b28079b95200b8130f3fa7406a635`
  - Key PASS lines:
    - `zk lean source: 1301 source modules (no Lean placeholders)`
    - `zk lean: 1218 modules in the axioms scope (J, Lib, and their imports)`
    - `zk-lean-build ... Build completed successfully`
    - `zk lean names: 49680 distinct qualified exports; 2112 shared base names` (`0` full-name collisions)
    - `ZKLEAN NONVACUITY OK: 484 owned, typed witnesses`
    - `AXIOMS OK: 1216 modules, 45395 declarations, only propext / Classical.choice / Quot.sound`
    - `zk lean: PASSED`
  - Review fix 5 — separate kernel meta-audit covering all 4 new modules (including `HonestShieldProgSalted` and `L5SaltedCheck`, which sit outside `ZK60.Lib.*` and the gate's J/Lib axiom scope):
    - Command: `scripts/zk60_j10_audit.py --repo <wt> --base d1f80e878 --target a385931ca`
    - Audit log `audit_agysalt-g2.out` SHA-256: `aa8f48f1a16f22cb61d686b2642c2c13f193cfe9c5e4efde9efc92adb32bc153`
    - Verdict: `[PASS_WITH_SPOTLIGHTS]`, 4 target modules (`ExecMerkleSalted`, `HonestShieldProgSalted`, `L5SaltedCheck`, `ProverCommitSalted`), 225 decls, 97 thms, `axioms=OK` across all 4 modules, `ProverCommitSalted=STRONG`, `0` FAILs.

---

## Step 2: Rust CPU Path, Unit Tests, and Corpus Export (§2–§3, §4.1–§4.2, §5.4)

### Commits
- `eb5691a59`: `zk60(d109): implement Rust CPU salted-column leaf rule for profile J v2` (26 files across `zkp-core`, `multiproof`, `wide`, `hashline`).
- `ce514576c`: Step 2 record + initial v2 agreement corpus `corpus_salted.txt`.
- Step 2 review fixes commit (following review items a–d):
  - **(a) W-11 hash call-site census (`hashline/src/private_block/s25_tests.rs:3298-3416`):** added `"hash_columns_salted_keyed("` to `ENTRY_POINTS` (22 -> 23) and classified its call-site row for `src/private_block/token_io.rs:1703` (`CALL_SITES` 33 -> 34).
  - **(b) Exact profile matching & constructor guards (`zkp-core/src/hashtag.rs`):** replaced the `starts_with(".../b6b-wide-opening-dev-only/2/")` prefix check with `HashTag::leaf_rule_for_profile` matching only the **nine exact J v2 profile strings** (`.../w16b6b/3`, `.../w16b6b-dev/3`, and the 7 exact `hashline-zk-mr1/b6b-wide-opening-dev-only/2/{source-a,source-h,source-joint-classifier-boundary,switch-w2,switch-w3,switch-w4,switch-base-mask}` role strings). `HashTag::for_profile_with_leaf_rule` and `HashTag::for_profile_salted` assert `leaf_rule == HashTag::leaf_rule_for_profile(profile)`, and `HashTag::with_leaf_rule` refuses overriding a keyed tag's deterministic rule as well as refusing `SaltedColumn` under legacy; no code path can pair arbitrary profile keys with `SaltedColumn`. Removed the synthetic `"rungg_v2"` profile entry from `zkp-core/tests/lean_l5_export.rs` so the exported v2 corpus uses strictly the real J v2 profiles.
  - **(c) Justified deviation & registry-count edits:**
    - `OPENING_PROFILE_V2` (`"hashline-zk-mr1/b6b-wide-opening-dev-only/2"`): versioning the wide opening namespace derives fresh role keys for every tower role — **including new tower node keys** alongside new tower leaf keys (a justified deviation from brief §2's general "node hashing unchanged" statement, accepted because 4-row v2 salted leaves are 64 bytes = `32 + 4*8`, and versioning the role namespace keeps v1 64-byte `salt_leaf` inputs and v2 4-row leaves strictly separated across both leaf and node keys).
    - Registry-count test edits: updated BOTH `hashline/src/private_block/s24_tests.rs:224` (`+ 3 -> + 5` for the two new V3 block profiles `W16B6B_SHIELD_T128_H24_V3` and `W16B6B_8B_T128_H24_V3`) and `hashline/src/private_block/s25_tests.rs:1878` (`+ 2 -> + 4` for the two new opt-in 8B J31 v2 run profiles `RUN_PROFILE_W16B6J_8B_T128_DEV_V2` and `RUN_PROFILE_D55_W16B6J_8B_T128_DEV_V2`, matching D90's `4f7d83bdd`). Zero existing golden vectors or expected cryptographic values were edited.
  - **(d) Additional negative controls:** added tower path-tamper refusal and reverse cross-rule refusal (`v1` tower proof refused under `tower_v2`) in `wide/row_fold/native/tests.rs` (whole-receipt cross-version refusal covered in Step 4).

### New Profile Strings and CLI Switch (§2.7)
- **Block profiles (`hashline/src/private_block/shape.rs`):**
  - `W16B6B_SHIELD_T128_H24_V3`: `"hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/3"` (63 B; selects `LeafRule::SaltedColumn` in `HashTag::for_profile`)
  - `W16B6B_8B_T128_H24_V3`: `"hashline-zk-mr1/private-block-llama-3-8b-t128-lh24-w16b6b-dev/3"` (63 B; selects `LeafRule::SaltedColumn` in `HashTag::for_profile`)
- **Run profiles (`hashline/src/private_block/run.rs`):**
  - `RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV_V2`: `"hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/2"` (maps to `W16B6B_SHIELD_T128_H24_V3`; J v1 `.../1` exempted in `pre_f12_successor` so v1 and v2 coexist byte-identically)
  - `RUN_PROFILE_W16B6J_8B_T128_DEV_V2`: `"hashline-zk-mr1/private-run-llama-3-8b-t128-lh24-w16b6j-dev01/3"` (maps to `W16B6B_8B_T128_H24_V3`)
  - `RUN_PROFILE_D55_W16B6J_8B_T128_DEV_V2`: `"hashline-zk-mr1/d55-commit-fork-join-run/dev-opt-in-d90-j31-01/v1/private-run-llama-3-8b-t128-lh24-w16b6j-dev01/3"`
- **Wide opening tower profile (`wide/row_fold/native.rs`):**
  - `OPENING_PROFILE_V2`: `"hashline-zk-mr1/b6b-wide-opening-dev-only/2"` (versions tower `Role` keys — both leaf and node keys, an accepted justified deviation — for `SaltedColumn` so 4-row v2 leaves cannot collide in key+length with 64-byte v1 `salt_leaf` under `OPENING_PROFILE` `.../1`).
- **CLI switch (`hashline/src/private_block/token_io/classify_w16r2.rs`):**
  - `DEV_W16B6J_V2_SWITCH`: `"--dev-w16b6j-v2-public-content-only"` (mutually exclusive with all other dev switches; wired into `prove`, `verify`, `input-owner`, `label` in `classify_cli.rs`).

### Grep Account (§3 Mandatory Grep)
Command run from repo root:
`grep -rn 'salt_leaf\|hash_columns_keyed\|hash_column_keyed\|k_hash_cols' ops/zkp-mvp/gpu-metal --include='*.rs' --include='*.metal'` (96 hits total):

| File & Lines | Classification | Notes |
|---|---|---|
| `zkp-core/src/pcs.rs:167,200,298,311-312,794,801-802,808,902,906` | **changed** | Added `salted_column_leaf_keyed`, `hash_columns_salted_keyed`, `leaf_for_column`, `leaves_for_columns`; branched `commit_zk_owned_with_tag` and `verify_zk_tagged` on `tag.leaf_rule()` preserving exact RNG draw order (pads then salts before backend offer). |
| `zkp-core/src/pcs.rs:857,1257` | **out of scope** | Legacy unkeyed `commit_zk_owned` / `verify_zk` (frozen legacy rule; `SaltedColumn` refused under legacy). |
| `zkp-core/src/pcs.rs:1792-1842` | **test-only** | Existing v1/legacy PCS unit tests (unchanged, passing). |
| `zkp-core/src/pcs/encode_buffer/tests.rs:96-97` | **test-only** | Existing v1 encode-buffer parity test (unchanged, passing). |
| `zkp-core/tests/lean_l5_export.rs:87,89,331,400` | **test-only** | Frozen v1 L5 corpus export (unchanged); added separate `lean_l5_export_salted_v2_corpus` for v2. |
| `multiproof/src/lib.rs:10,105` | **changed** | `fn leaf` branches on `tag.leaf_rule()` (`SaltedColumn` hashes `salt \|\| col_bytes` under `tag.leaf_key()`, refusing unkeyed). |
| `wide/row_fold/native.rs:17,266,271,744,749,873` | **changed** | `CpuWideOracleCommitter`, `Oracle::commit_with`, and `authenticate` branch on `LeafRule`; `OracleHashKeys` & `Shape` carry `leaf_rule`; `Role::tag_with_rule` uses `OPENING_PROFILE_V2` under `SaltedColumn`; RNG draw stream unchanged. |
| `hashline/src/zk.rs:685,784,1214,1291` | **changed** | Tagged mask commit (`:842-843`, `:872-873`) and verify (`:1268`) now call `pcs::leaves_for_columns` / `pcs::leaf_for_column`. Unkeyed legacy `mask_commit` (`:784`) and `mask_verify` (`:1214`) stay legacy-only; `pcs_hash_column_keyed` (`:1291`) kept for legacy/helper parity. |
| `hashline/src/private_block/token_io.rs:1698-1699` | **changed** | `owner_rebuild_root` branches on `tag.leaf_rule()` (preserving exact 1 occurrence each of `hash_columns_keyed(` and `salt_leaf_keyed(` for `s25_tests.rs`). |
| `hashline/src/gpu/metal_kernels.metal:1203,1268,1353,1356,1409` & `hashline/src/gpu/metal.rs:52,705,717,743,3898,3935,3980` | **changed (Step 3)** | `Backend::try_commit_zk_salted_keyed` added to `zkp-core` and implemented in `MetalBackend` (`gpu/mod.rs`); Metal `b3_load_block_salted`, `k_hash_cols_salted`, `k_hash_chunk_salted`, `k_hash_merge_salted` (`metal_kernels.metal`, `metal.rs`) and `k_blake3_salted_first_chunk`, `k_blake3_salted_final` (`metal_wide_commit.rs`) all land in Step 3 with byte-identical CPU/GPU parity. |
| `hashline/src/gpu/cuda.rs:31,35,1813-2949` | **out of scope** | CUDA backend (not on macOS Metal path; `try_commit_zk_salted_keyed` default returns `None` and falls back to CPU). |
| `hashline/src/pcs.rs:417` | **out of scope** | **Not on J's receipt path:** CUDA-only legacy unkeyed `commit_zk_device` (J uses `zkp_core::pcs::commit_zk_owned_with_tag` with keyed `HashTag`). Left untouched per §3. |
| `hashline/src/stable_weight_material.rs:268` | **out of scope** | **Not on J's receipt path:** legacy unkeyed stable-weight commitment helper (`pcs::hash_columns` + `pcs::salt_leaf`), unused by J's `TrainedExport` / `W16B6J` receipt path. Left untouched per §3. |
| `hashline/src/zk_f12_tests.rs:51`, `hashline/src/private_block/hash_domain_tests.rs:49`, `w16r2_tests.rs:1221,1222,1481`, `s25_tests.rs:3317-3412`, `hashline/tests/zk60_tagged_gpu_commit.rs:32,36`, `zk60_endpoint_hash_boundary.rs:13` | **test-only** | Existing tests & source-scan invariants (all unchanged and passing; D109 additive tests added in `hash_domain_tests.rs`, `classify_w16r2.rs`, `zkp-core`, and `wide`). |
| `cubecl-spike/src/main.rs:359-761`, `cube_blake3.rs:5,9,367` | **out of scope** | Explicitly out of scope per brief §3 (`cubecl-spike` spike crate). |

*(Note: in addition to `metal_kernels.metal`, `hashline/src/gpu/metal_wide_commit.rs` also implements a fused Metal BLAKE3 column-hash + leaf-salt kernel for B6b/J tower commitments; Step 3 implements its native Metal single-chunk and multi-chunk streaming `SaltedColumn` kernels.)*

### Test Counts (Zero Edits to Existing Expected Values / Golden Vectors)
- **`zkp-core`** (`cargo test --offline --locked -j 2`): **98 passed, 0 failed, 2 ignored** (93 unit incl. exact-9-profile & constructor panic guards + 5 integration incl. `lean_l5_export` v1 & v2).
- **`multiproof`** (`--offline --locked -j 2`, default): **3 passed, 0 failed, 0 ignored**.
- **`multiproof`** (`--features wide-rung --offline --locked -j 2`): **3 passed, 0 failed, 0 ignored**.
- **`wide/native`** (`zk60-b6b-opening-dev`, `--offline --locked -j 2`): **44 passed, 0 failed, 1 ignored** (includes `d109_salted_column_tower_round_trip_tamper_and_cross_rule_refusal` covering salt, word, path tamper, and bidirectional v1/v2 cross-rule refusal).
- **`hashline` integration tests** (`--test "*"`, 27 test binaries, `--offline --locked -j 2`): **141 passed, 0 failed, 0 ignored**.
- **`hashline` unit tests** (`--release --lib`, with `HL_R13_LOADER_FIXTURES`):
  - Full Step 2 run: **1,061 passed** (`1,060` on `r13/loader-fixtures` + `accuracy_v2_dense_witness_matches_all_nineteen_independent_integer_traces` on `r14-tier-capture/loader-fixtures`), 104 ignored, 1 expected Mac-absent pre-lane receipt (`private_block::review_tests::a_toy_receipt_made_before_f12_is_refused`).
  - Post-fix re-verification (`s24_tests`, `s25_tests`, `s33_tests`, `hash_domain`, `d109_`, `classify_w16r2`): **56 passed, 0 failed** (including `every_hash_call_site_in_the_lanes_own_sources_is_classified` with `hash_columns_salted_keyed(`).
  - Zero existing golden vectors or expected cryptographic values changed (only the additive profile count edits in `s24_tests.rs:224` `+3 -> +5` and `s25_tests.rs:1878` `+2 -> +4`).
- **Rust ↔ Lean Agreement Corpus (§5.4):**
  - Exported v2 corpus (after removing non-v2 `"rungg_v2"`): `results/zk60_agy_salted_leaf_20261207/corpus_salted.txt` (135 lines, 73,232 bytes, SHA-256 `8d05be48f36a8d0cb64b34537d3fa851055bba1296218b9a2b1a530dfa0d6b29`).
  - `lake -d formal env lean --run formal/ZK60Formal/L5SaltedCheck.lean results/zk60_agy_salted_leaf_20261207/corpus_salted.txt`: **`L5SaltedCheck: 174 checks, 0 failed`** (`TAG-KEYS-DERIVED: 2`, `SALTED-LEAF: 10`, `SALTED-LEAF-V1: 10`, `SALTED-LEAF-V2: 22`, `SALTED-LEAF-V1-NE-V2: 10`, `SALTED-LEAF-REV: 10`, `SALTED-LEAF-ORDER-NE: 10`, `SALTED-LEAF-NODE: 2`, `SALTED-LEAF-NODE-NE-V2: 2`, `PCSS-INDICES: 2`, `PCSS-STATE: 2`, `PCSS-COLUMN: 32`, `SALTED-OPENING: 60`).
  - Regression check of v1 corpus on `L5Check.lean`: **`L5Check: 5553 checks, 0 failed`**.

---

## Step 3: Metal Kernel and CPU/GPU Parity (§2.4, §4.3)

### Implementation Summary
- **`hashline/src/gpu/metal_kernels.metal`:**
  - Added `b3_load_block_salted` (prepends the 32-byte column salt at byte offset `0..32` before row-major canonical `Fp` little-endian 8-byte words at byte offset `32 + r * 8`, hashing directly under `leaf_key` with `KEYED_HASH` flag and zero second BLAKE3 call).
  - Added single-pass `k_hash_cols_salted` and A28 two-pass `k_hash_chunk_salted` + `k_hash_merge_salted` handling arbitrary chunk counts `(32 + rows * 8).div_ceil(1024)` (single-chunk `rows <= 124`, multi-chunk `rows >= 125`, exact 64-byte block and 1024-byte chunk boundaries).
- **`hashline/src/gpu/metal.rs` & `hashline/src/gpu/mod.rs`:**
  - Registered the three new Metal pipelines (`KERNELS: [&str; 26]`), added `upload_salts` and `encode_hash_salted`, generalized `commit_impl` with `salts: Option<&[[u8; 32]]>` across all three dispatch paths (A28 two-pass `HL_A28_HASH=1`, single-pass `HL_A28_HASH=0`, and staged `HL_METAL_STAGED=1`), exposed `metal_commit_zk_salted`, and implemented `MetalBackend::try_commit_zk_salted_keyed` (returning `Ok(None)` cleanly if legacy/unkeyed or mismatched salt count).
  - Existing v1 `TwoStep` GPU kernels (`k_hash_cols`, `k_hash_chunk`, `k_hash_merge`) are untouched.
- **`hashline/src/gpu/metal_wide_commit.rs`:**
  - Added `MAX_SINGLE_CHUNK_SALTED_ROWS = 124` (`32 + 124 * 8 = 1024` B), `k_blake3_salted_first_chunk` (single-chunk direct root or multi-chunk chunk-0 CV with `salt[32]` + `4 + 8k` rows), and `k_blake3_salted_final` (merges chunk CVs directly into the root leaf with zero second BLAKE3 call).
  - Removed the Step 2 CPU fallback so `LeafRule::SaltedColumn` runs natively on Metal for both single-chunk and multi-chunk streaming B6b/J tower commitments (chunk 0 carries `4 + 8k` rows, middle chunks carry `8k` rows reusing `k_blake3_col_chunk`, final chunk completes via `k_blake3_salted_final`).
- **`hashline/tests/zk60_metal_commit.rs` & `hashline/src/gpu/metal_wide_commit.rs`:**
  - Added `d109_metal_salted_column_commit_parity_across_chunk_boundaries` testing `rows = 1, 4, 37, 124 (1024 B = 1 chunk), 125 (1032 B = 2 chunks), 128, 129, 257, 133 (W16B1 endpoint)` for byte-identical `Commitment`, `root`, `leaves`, `encoded`, `pads`, `salts`, and `open_zk` verification against CPU.
  - Added `d109_metal_wide_commit_salted_column_parity_and_streaming` verifying native Metal single-chunk and forced multi-chunk streaming parity against `CpuWideOracleCommitter`, plus distinctness from v1 and proof verification.

### GPU Parity Verification (`--release --features gpu-metal`, `HL_GPU=1 HL_GPU_REQUIRED=1`, guard `agy-d109-step3-gpu-parity`)
- **`metal_wide_commit` (`--lib -- metal_wide_commit`):** **4 passed, 0 failed** (0.23s; v1 + `d109_metal_wide_commit_salted_column_parity_and_streaming`).
- **`zk60_metal_commit` (`HL_A28_HASH=1`, two-pass `k_hash_chunk_salted` + `k_hash_merge_salted`, full suite):** **11 passed, 0 failed, 2 heavy ignored** (3.06s; v1 regression + `d109_metal_salted_column_commit_parity_across_chunk_boundaries`).
- **`zk60_metal_commit` (`HL_A28_HASH=0`, single-pass `k_hash_cols_salted`):** **1 passed, 0 failed** (0.09s).
- **`zk60_metal_commit` (`HL_METAL_STAGED=1`, staged dispatch):** **1 passed, 0 failed** (0.09s).

---

## Step 4: End-to-End Shieldstral T128 Classify Verification at v2 (§4.4)

### Run Configuration and Provenance
- **Driver & Summary:** Committed in this directory as `step4_e2e_driver.py` (parameterized CLI, no machine-local paths) and `step4_e2e_summary.json` (scrubbed output of guard run `0af09306a00e`, including exact command templates and artifact SHA-256 digests).
- **Binary:** `zk60_classify` built from `agy/salted-leaf-j2` (`ba0cd3ae9`) with `--release --features gpu-metal --offline --locked -j 2` (guard `agy-d109-build-classify-metal`, `exit=0`; `4,458,672` bytes, SHA-256 `de8529aad9a489b897a88c210864d2e35d884c417a36e92ed4f5d2ba4448a5db`).
  - *Build-target note:* to conserve disk space, `CARGO_TARGET_DIR` reused the main checkout's `ops/zkp-mvp/gpu-metal/hashline/target`, so `ops/zkp-mvp/gpu-metal/hashline/target/release/examples/zk60_classify` in the main checkout now holds this branch build (v1 behavior is byte-identical).
- **Export:** A29 uniform-calibration Shieldstral-1.0-3B T128 app-pilot export (`verifier-export-w16r2-94643880`, read-only, `profile.json` SHA-256 `9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a`), with separate prover and verifier export directories.
- **Input & Policy:** Owner-private 35-token input ID list (SHA-256 `ba6e5de65586f7e74913cf95611999e473022af1125e4b83da3691064009b8d1`, never copied into the repository) and owner-private precomputed uniform-export activations for `category_1` (52 files `x_{in,out}_L00..L25.bin`, `40,894,464` bytes, sorted manifest SHA-256 `20998d6214a77a02223f65d2004f7848c698d63a9d983ebe2aeaafdd109f7808`, `complete.json` SHA-256 `512cc3826e8cea10d298a6c3ddeb3b23e5092c8492f7197c6ea67a155f4e103f`), `chunk = 0`, `T = 128`, `blocks = 26`, `segments = 28`, policy `shieldstral-1.0-3b-moderate-sexual/1`, label `zk60-classify-verdict`.
- **Execution:** Guard `agy-d109-step4-shieldstral-e2e` (`run_id 0af09306a00e`, `--class gpu`, `exit=0`, `peak_rss=5.82 GiB`, `peak_vram=4,436 MiB`). Prover ran on Metal GPU (`HL_GPU=1 HL_GPU_REQUIRED=1`, `RAYON_NUM_THREADS=8`, fresh OS randomness); verifier and `input-owner` ran in separate fresh CPU processes (`HL_GPU=0`, `RAYON_NUM_THREADS=4`, `--min-bits 97`, `--expect-statement <independent verifier-derived pin>`).
- **Disk hygiene:** Both temporary receipts (~31.3 MB each) were deleted immediately after hashing and cross-version testing.

### Side-by-Side Results: Profile J v2 vs. Profile J v1

| Metric | Profile J v2 (`--dev-w16b6j-v2-public-content-only`) | Profile J v1 (`--dev-w16b6j-public-content-only`) |
|---|---|---|
| Run profile | `hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/2` | `hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/1` |
| `trained_statement_identity` | `8df5458e787f58e47f36ec372dbf4a357a8be2e177df9e1aa37d818e3382915b` | `a7d627c37ed1d9d734d5466f1d10371621d32786a2d23757945811488bdf0600` |
| Verdict / `whole_run_floor_bits` | `not-flagged` / `97` (`published_by: this verifier`) | `not-flagged` / `97` (`published_by: this verifier`) |
| `input-owner` check | `content-checked` (`content_total = 35`, `range = [0, 35]`) | `content-checked` (`content_total = 35`, `range = [0, 35]`) |
| Segments / total segment bytes | `28` / `31,323,876` B (`segment-000`: 1,122,088; `segment-001`: 1,056,908; `segment-027`: 2,701,620) | `28` / `31,316,532` B (`segment-000`: 1,120,392; `segment-001`: 1,059,356; `segment-027`: 2,704,148) |
| Total receipt dir bytes | `31,329,240` B | `31,321,896` B |
| `frame_inventory_sha256` (ordered 28 segments) | `4e6a20d77cf21fa636964249803f8aa940270162cddf2dd3f26c58aeb6ec6fc4` | `02e5eb187290c5ed4fd1d5688315ac7c486332ff160ef58783712452eb753510` |
| `receipt_manifest_sha256` (all receipt files) | `ff9bfe699db7e74c0e36bef66f832d0a3b47885cd57eb127b3510a1f73ad8449` | `0ce397ee4c3425000e3287eb792cd956bcd8c959e5c8f85447e39de507928560` |
| Verified `statement.json` SHA-256 | `480c342fa5a09247b2dd3a5c0b4321c5fd92c49ca720899544663bc808e239c4` | `af7d6ad4f870b3b10a16138e16b405081b3b5a9856666348b05872931ca23424` |
| `input_token_endpoint_root` | `61efe2a4d1da9374c822a99f30437fe755a32fa55d3774715711aca279b0f726` | `1540f5e3ddefa442ceb71c5b55287311127a6f29b4629929b2622c445d47876c` |
| Prove wall / core prove (Metal GPU) | `53.479` s / `21.734` s | `52.552` s / `21.605` s |
| Verify wall / core verify (CPU) | `39.773` s / `10.322` s | `39.208` s / `9.785` s |
| `input-owner` wall (CPU) | `39.797` s | `38.992` s |

- **Receipt size-variance note:** Receipt layout, field count, and profile string lengths are unchanged between J v1 and J v2 (run profiles `.../w16b6j-dev-only/1` and `.../2` are both 70 bytes; block profiles `.../2` and `.../3` are both 63 bytes). The `+7,344`-byte total difference (`31,323,876` B vs `31,316,532` B) is purely query-position / Merkle-multiproof sibling-deduplication variance under fresh OS randomness (per-segment signs vary: `segment-000` `+1,696` B, `segment-001` `-2,448` B, `segment-027` `-2,528` B; fresh v1 runs alone span `31,275,588` to `31,316,532` B).

### Whole-Receipt Bidirectional Cross-Version Refusal
- **v2 receipt checked by v1 verifier** (`--dev-w16b6j-public-content-only`, `--expect-statement a7d627c3...0600`): **REFUSED** (`exit 1`, B-3 canonical statement mismatch).
- **v1 receipt checked by v2 verifier** (`--dev-w16b6j-v2-public-content-only`, `--expect-statement 8df5458e...915b`): **REFUSED** (`exit 1`, B-3 canonical statement mismatch).

### Guard Attempt Log (Step 4)
Four earlier guarded attempts failed cleanly before passing run `0af09306a00e`:
1. `09:47:35Z` (`run_id 4be86a280be8`, `exit=1`, `0.09` s): initial driver attempted to import `mistral_common` under the default `python3` interpreter to retokenize inline before switching to precomputed activations.
2. `09:49:48Z` (`run_id 51455fd7b330`, `exit=71`): guard `OSError: [Errno 5] Input/output error` caused by an external session restart 15 s after job start.
3. `10:10:35Z` (`run_id 9ba3e59c5f36`, `exit=1`, `29.05` s): `zk60_classify verify` properly refused the non-uniform baseline export `native_low_h24_t128` (`layer 0's own calibration moves the plane list A 72 -> 71, H 44 -> 43`), prompting the switch to the A29 uniform-calibration export (`94643880...`).
4. `10:25:57Z` (`run_id 57b40ad8cf08`, `exit=1`, `55.77` s): `zk60_classify prove` properly refused `--owner-dir` placed in the same parent directory as `--out` (`owner_dir_at` isolation check); fixed by placing `--out` under `<work>/<case>/public/receipt` while keeping `--owner-dir` at `<work>/<case>/owner`.
5. `10:33:41Z` (`run_id 0af09306a00e`, `exit=0`, `378.30` s): **PASSED** (results above).
