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

### New Profile Strings and CLI Switch (§2.7)
- **Block profiles (`hashline/src/private_block/shape.rs`):**
  - `W16B6B_SHIELD_T128_H24_V3`: `"hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/3"` (63 B; selects `LeafRule::SaltedColumn` in `HashTag::for_profile`)
  - `W16B6B_8B_T128_H24_V3`: `"hashline-zk-mr1/private-block-llama-3-8b-t128-lh24-w16b6b-dev/3"` (63 B; selects `LeafRule::SaltedColumn` in `HashTag::for_profile`)
- **Run profiles (`hashline/src/private_block/run.rs`):**
  - `RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV_V2`: `"hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/2"` (maps to `W16B6B_SHIELD_T128_H24_V3`; J v1 `.../1` exempted in `pre_f12_successor` so v1 and v2 coexist byte-identically)
  - `RUN_PROFILE_W16B6J_8B_T128_DEV_V2`: `"hashline-zk-mr1/private-run-llama-3-8b-t128-lh24-w16b6j-dev01/3"` (maps to `W16B6B_8B_T128_H24_V3`)
  - `RUN_PROFILE_D55_W16B6J_8B_T128_DEV_V2`: `"hashline-zk-mr1/d55-commit-fork-join-run/dev-opt-in-d90-j31-01/v1/private-run-llama-3-8b-t128-lh24-w16b6j-dev01/3"`
- **Wide opening tower profile (`wide/row_fold/native.rs`):**
  - `OPENING_PROFILE_V2`: `"hashline-zk-mr1/b6b-wide-opening-dev-only/2"` (versions tower `Role` keys for `SaltedColumn` so 4-lane v2 leaves cannot collide in key+length with 64-byte v1 `salt_leaf` under `OPENING_PROFILE` `.../1`)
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
| `hashline/src/gpu/metal_kernels.metal:1203,1268,1353,1356,1409` & `hashline/src/gpu/metal.rs:52,705,717,743,3898,3935,3980` | **changed (Step 3)** | `Backend::try_commit_zk_salted_keyed` added to `zkp-core`; Metal `k_hash_cols_salted` + `metal_wide_commit.rs` salted-column kernel land in Step 3 (in Step 2 both decline cleanly to CPU). |
| `hashline/src/gpu/cuda.rs:31,35,1813-2949` | **out of scope** | CUDA backend (not on macOS Metal path; `try_commit_zk_salted_keyed` default returns `None` and falls back to CPU). |
| `hashline/src/pcs.rs:417` | **out of scope** | **Not on J's receipt path:** CUDA-only legacy unkeyed `commit_zk_device` (J uses `zkp_core::pcs::commit_zk_owned_with_tag` with keyed `HashTag`). Left untouched per §3. |
| `hashline/src/stable_weight_material.rs:268` | **out of scope** | **Not on J's receipt path:** legacy unkeyed stable-weight commitment helper (`pcs::hash_columns` + `pcs::salt_leaf`), unused by J's `TrainedExport` / `W16B6J` receipt path. Left untouched per §3. |
| `hashline/src/zk_f12_tests.rs:51`, `hashline/src/private_block/hash_domain_tests.rs:49`, `w16r2_tests.rs:1221,1222,1481`, `s25_tests.rs:3317-3412`, `hashline/tests/zk60_tagged_gpu_commit.rs:32,36`, `zk60_endpoint_hash_boundary.rs:13` | **test-only** | Existing tests & source-scan invariants (all unchanged and passing; D109 additive tests added in `hash_domain_tests.rs`, `classify_w16r2.rs`, `zkp-core`, and `wide`). |
| `cubecl-spike/src/main.rs:359-761`, `cube_blake3.rs:5,9,367` | **out of scope** | Explicitly out of scope per brief §3 (`cubecl-spike` spike crate). |

*(Note: in addition to `metal_kernels.metal`, `hashline/src/gpu/metal_wide_commit.rs` also implements a fused Metal BLAKE3 column-hash + leaf-salt kernel for B6b/J tower commitments; in Step 2 it cleanly delegates `SaltedColumn` to `CpuWideOracleCommitter`, and Step 3 adds its native Metal single-chunk salted-column kernel.)*

### Test Counts (Zero Edits to Existing Expected Values / Golden Vectors)
- **`zkp-core`** (`cargo test --offline --locked -j 2`): **96 passed, 0 failed, 2 ignored** (91 unit + 5 integration incl. `lean_l5_export` v1 & v2).
- **`multiproof`** (`--offline --locked -j 2`, default): **3 passed, 0 failed, 0 ignored**.
- **`multiproof`** (`--features wide-rung --offline --locked -j 2`): **3 passed, 0 failed, 0 ignored**.
- **`wide/native`** (`zk60-b6b-opening-dev`, `--offline --locked -j 2`): **44 passed, 0 failed, 1 ignored** (includes `d109_salted_column_tower_round_trip_tamper_and_cross_rule_refusal`).
- **`hashline` integration tests** (`--test "*"`, 27 test binaries, `--offline --locked -j 2`): **141 passed, 0 failed, 0 ignored**.
- **`hashline` unit tests** (`--release --lib`, with `HL_R13_LOADER_FIXTURES`):
  - **1,060 passed, 104 ignored, 2 failed** on `r13/loader-fixtures`, of which:
    - `accuracy_v2_dense_witness_matches_all_nineteen_independent_integer_traces` **PASSED** (`1 passed, 0 failed`) when pointed at `results/zk60_sol_20261031/r14-tier-capture/loader-fixtures` (which holds `independent_trace.tsv`), bringing total verified `hashline --lib` passes to **1,061 passed**.
    - The sole remaining failure is `private_block::review_tests::a_toy_receipt_made_before_f12_is_refused` (pre-lane laptop-only toy receipts absent on this Mac, as documented in `review_tests.rs:714-716`).
  - Zero existing golden vectors or expected cryptographic values changed (only the additive opt-in profile count `+ 2 -> + 4` in `s25_tests.rs:1878` for the two new opt-in 8B J31 v2 run profiles, matching D90's `4f7d83bdd`).
- **Rust ↔ Lean Agreement Corpus (§5.4):**
  - Exported v2 corpus: `results/zk60_agy_salted_leaf_20261207/corpus_salted.txt` (152 lines, 80,177 bytes, SHA-256 `fa6ea77d939f9c565e8bca32291b9805dc1e040a85c3f66976f0a51d6e7ff7e0`).
  - `lake -d formal env lean --run formal/ZK60Formal/L5SaltedCheck.lean results/zk60_agy_salted_leaf_20261207/corpus_salted.txt`: **`L5SaltedCheck: 213 checks, 0 failed`** (`TAG-KEYS-DERIVED: 3`, `SALTED-LEAF: 15`, `SALTED-LEAF-V1: 15`, `SALTED-LEAF-V2: 33`, `SALTED-LEAF-V1-NE-V2: 15`, `SALTED-LEAF-REV: 15`, `SALTED-LEAF-ORDER-NE: 15`, `SALTED-LEAF-NODE: 3`, `SALTED-LEAF-NODE-NE-V2: 3`, `PCSS-INDICES: 2`, `PCSS-STATE: 2`, `PCSS-COLUMN: 32`, `SALTED-OPENING: 60`).
  - Regression check of v1 corpus on `L5Check.lean`: **`L5Check: 5553 checks, 0 failed`**.

---

## Step 3: Metal Kernel and CPU/GPU Parity (Pending)

## Step 4: End-to-End Shieldstral T128 Classify Verification at v2 (Pending)
