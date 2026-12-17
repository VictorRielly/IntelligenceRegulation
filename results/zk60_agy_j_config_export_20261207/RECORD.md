# Profile J (v2 / v1) Deployed Statement & Config Export Record

Date: 2026-12-07
Branch: `agy/j-config-export`
Scope: Read-only deterministic export of the deployed Profile J v2 (`--dev-w16b6j-v2-public-content-only`, `.../w16b6j-dev-only/2`, `.../w16b6b/3`, `LeafRule::SaltedColumn`) and Profile J v1 (`--dev-w16b6j-public-content-only`, `.../w16b6j-dev-only/1`, `.../w16b6b/2`, `LeafRule::TwoStep`) statement and configuration parameters, plus the Lean constants generator (with the `ZK60.Lib.NonVacuity` witness required by `lean_gates.rs`) and byte-for-byte checker. No protocol behavior changed; no existing Lean files edited; `JDeployedConstsJ.lean` is not root-imported.

---

## 1. Deliverables & Artifact Hashes

| Artifact | Size (B) | SHA-256 |
|---|---|---|
| `zk60_export_j_config` (CPU-only binary, separate temp `CARGO_TARGET_DIR`, deleted after runs) | 1,937,024 | `68393a5a0b42caae710e0914c442a0acf0671931f2f0325f64ab644d1efdca95` |
| `results/zk60_agy_j_config_export_20261207/j_v2_config.json` | 32,644 | `9847ad2e2bfada454873fa348ae4dab528779e69c2cb657f44935e11a7e8d957` |
| `results/zk60_agy_j_config_export_20261207/j_v1_config.json` | 32,561 | `69ca2ce8d6b27a0f9935ec808ea570c4504f6d963a72b05f4fc61c50a5b1dbd3` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.lean` | 52,006 | `e7543a3147bc483390fe86bca6a42b53af5455c8b1d7a5bb143a206b983de124` |
| `scripts/zk60_gen_j_consts.py` | — | deterministic generator (`j_v2_config.json` -> `JDeployedConstsJ.lean`, with `ZK60.Lib.NonVacuity` witness) |
| `scripts/zk60_check_j_consts.py` | — | deterministic byte-for-byte + non-vacuity hygiene checker |

### Export Source
- Shieldstral-1.0-3B T128 uniform-calibration export (`shieldstral-s2-uniform-cal-a29-low-h24-t128-dev1`, read-only, `profile.json` SHA-256 `9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a`) with its `token_io/` tables directory and pinned Shieldstral checkpoint (`ZK60_MODELS`).
- Policy: `shieldstral-1.0-3b-moderate-sexual/1` (full single chunk `[0, 55)`, `P0 = 72`, `n = 55`, `S = 1`, `T = 128`, `pad_positions = 0`, `verdict_row = 127`).
- Context label: `zk60-classify-verdict`.
- `--min-bits`: `95` (D27 production floor; derived `whole_run_floor_bits = 97`).

---

## 2. Exact Commands Run

All Rust builds/runs and Lean checks ran under `scripts/zk60_resource_guard.py`. A separate temporary `CARGO_TARGET_DIR` (`$TEMP_TARGET`, outside the main checkout) was used and deleted immediately after all exports and regression tests completed.

1. **Build CPU-only exporter (`--class build`, no `gpu-metal` feature):**
   ```bash
   python3 scripts/zk60_resource_guard.py run --class build \
     --label agy-j-config-export-build --need-gib 4 --cap-gib 12 --max-secs 1800 --wait-secs 1800 -- \
     env CARGO_TARGET_DIR="$TEMP_TARGET" CARGO_INCREMENTAL=0 \
       CARGO_PROFILE_DEV_OPT_LEVEL=2 CARGO_PROFILE_DEV_DEBUG=0 \
       cargo build --offline --locked -j 2 \
         --manifest-path ops/zkp-mvp/gpu-metal/hashline/Cargo.toml \
         --example zk60_export_j_config
   ```
   Result: `exit=0`, `child_wall=69s`, `peak_rss=1.57G`, `run=3e833cc8fd84`.

2. **Export J v2, J v1, and back-to-back v2 determinism check (`--class cpu`, `HL_GPU=0`):**
   ```bash
   python3 scripts/zk60_resource_guard.py run --class cpu \
     --label agy-j-config-export-run --need-gib 8 --cap-gib 16 --max-secs 600 --wait-secs 600 -- \
     env ZK60_MODELS="$MODELS_DIR" HL_GPU=0 HL_GPU_REQUIRED=0 /bin/zsh -c '
       set -euo pipefail
       "$BIN" --profile v2 --export "$EXPORT_DIR" --tables "$EXPORT_DIR/token_io" \
         --policy shieldstral-1.0-3b-moderate-sexual/1 --label zk60-classify-verdict --min-bits 95 \
         --out results/zk60_agy_j_config_export_20261207/j_v2_config.json
       "$BIN" --profile v1 --export "$EXPORT_DIR" --tables "$EXPORT_DIR/token_io" \
         --policy shieldstral-1.0-3b-moderate-sexual/1 --label zk60-classify-verdict --min-bits 95 \
         --out results/zk60_agy_j_config_export_20261207/j_v1_config.json
       "$BIN" --profile v2 --export "$EXPORT_DIR" --tables "$EXPORT_DIR/token_io" \
         --policy shieldstral-1.0-3b-moderate-sexual/1 --label zk60-classify-verdict --min-bits 95 \
         --out "$TMP_CHECK"
       cmp results/zk60_agy_j_config_export_20261207/j_v2_config.json "$TMP_CHECK"
       rm -f "$TMP_CHECK"
     '
   ```
   Result: `exit=0`, `child_wall=97s`, `peak_rss=1.61G`, `run=85af405f4d00`. Byte-for-byte determinism check passed (`cmp` exit 0).

3. **Generate `JDeployedConstsJ.lean`, run byte-for-byte checker, and run negative tamper control:**
   ```bash
   python3 scripts/zk60_gen_j_consts.py
   python3 scripts/zk60_check_j_consts.py
   # Negative control: append comment to temp copy and verify non-zero exit
   cp formal/ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.lean "$TMP_TAMPER"
   printf "\n-- tamper\n" >> "$TMP_TAMPER"
   python3 scripts/zk60_check_j_consts.py --target "$TMP_TAMPER"   # exits 1 (PASS)
   rm -f "$TMP_TAMPER"
   ```
   Result: `PASS: JDeployedConstsJ.lean matches byte for byte (52006 B, sha256=e7543a31...de124; json sha256=9847ad2e...8d957)`; tampered copy exited `1` as required.

4. **Standalone Lean 4 type-check + `lean_gates.rs` `witness_driver` + `#print axioms` (`--class light`):**
   ```bash
   # Compiles formal/ZK60Formal/Lib/NonVacuity.lean, JDeployedConstsJ.lean, and exact lean_gates.rs driver:
   #   example : ZK60.Lib.NonVacuityWitness ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.nonVacuitySpec :=
   #     ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.nonVacuity
   #   #print axioms ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.nonVacuity
   python3 scripts/zk60_resource_guard.py run --class light \
     --label agy-j-consts-nv-verify --need-gib 1 --cap-gib 3 --max-secs 120 -- \
     /bin/zsh -c '
       cd "$TMP_LEAN" && export LEAN_PATH="$TMP_LEAN"
       lean -o ZK60Formal/Lib/NonVacuity.olean ZK60Formal/Lib/NonVacuity.lean
       lean -o ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.olean ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.lean
       lean witness_driver.lean
     '
   ```
   Result: `exit=0`, `child_wall=2s`, `peak_rss=0.47G`, `run=f3e814297e71`. Axiom check output: `'ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.nonVacuity' does not depend on any axioms`. Temporary Lean verification directory deleted immediately after the run.

5. **Rust regression suites (`wide` + full `cargo zk prover`):**
   - `wide/native` (`cargo test --offline --locked -j 2 --lib`): **44 passed, 0 failed, 1 ignored** (`run=69dadf551bf4`).
   - Initial targeted `hashline` run (`s24_tests`, `s25_tests`, `joint_boundary`; `s25_tests.rs` module-graph census `63 -> 64`): **38 passed, 0 failed, 0 ignored** (`run=f0fab93088a9`, `child_wall=129s`, `peak_rss=4.85G`).
   - Registered `token_io/classify_j_config_export.rs` in `ops/zkp-mvp/gpu-metal/hashline/src/private_block/hash_domain_tests.rs` (`lane` `63 -> 64`, `followed` `61 -> 62`; verified zero `.absorb` calls in `classify_j_config_export.rs`).
   - Prior failed build attempt: `zk-prover-build` `run=5157c6fc9a46` (`exit=101`, `child_wall=59s`: fixed-size array length `lane: [(&str, &str); 63]` needed updating to `64`).
   - **Full `cargo zk prover` suite** (`ZK60_REPO=<worktree>`, separate temp `ZK60_CHECKS_TARGET_DIR` and `CARGO_TARGET_DIR`, both deleted immediately after completion):
     - `zk-prover-build`: `exit=0`, `child_wall=215s`, `peak_rss=5.18G`, `run=01f72bd10ecc`.
     - `zk-prover-lib-bins`: `exit=0`, `child_wall=357s`, `peak_rss=9.07G`, `run=143f99d6db4f` — **1092 passed, 0 failed, 170 ignored** (`private_block::hash_domain::tests::every_absorb_label_on_the_path_is_in_the_table ... ok`).
   - All temporary `CARGO_TARGET_DIR` / `ZK60_CHECKS_TARGET_DIR` directories deleted immediately after tests; main checkout's `hashline/target` untouched.

---

## 3. Cross-Check Results Against Lean

| Check | Rust Exported Value | Lean Expected Value / Reference | Status |
|---|---|---|---|
| **v2 keys (`DeployedV2Keys.lean`)** | All 40 32-byte keys (`jV2Stage*` x4, `jV1Opening*` x4, `jJointOpening*` x4, 7 `jV2Role_*` x4) | `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/DeployedV2Keys.lean` (`JV2KeysPinned`) | **40/40 EXACT MATCH** |
| **v1 run & mask keys (`KeySepJ.lean`)** | `run_key = 47a25092...87fff0`, `blockKey = 089d0793...adb236`, `jointKey = c541b56b...6fc083`, `stage_tag = (bf5bf79c...84637f, c2064efe...374286, 018377da...99f924)` | `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/KeySepJ.lean` (`litRunJ`, `litOpenJ`, `litJointJ`, `jMaskTagJ` = `litColJ`/`litLeafJ`/`litNodeJ`) | **6/6 EXACT MATCH** |
| **IN-C part length** | `602` (`pre=191 [24+167]`, `M=77`, `A=112`, `H=149`, `X=73`; far replay `1+8+2+602 = 613`) [formula-derived from live layout] | `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/InLenJ.lean` (`jIncLen_J = 602`, `jFarN_J = 613`) | **EXACT MATCH** (parameter/formula check) |
| **IN-C decoder query count** | v1 TwoStep: `15,104` (`3584+4096+4096+3328`); v2 SaltedColumn: `14,080` (`3328+3840+3840+3072`, `-1,024` single-query leaf savings) [formula-derived from live `Dim`/`JointInGeom`] | `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/FarDepJ.lean` (`jInNd_J = 15,104` at v1 TwoStep) | **EXACT MATCH** (parameter/formula check; v2 savings noted) |
| **Run profile domain length** | `74` bytes (both v2 `.../2` and v1 `.../1`), `74 != 35` | `domain.length != 35` | **MATCH** |
| **Header fits `Lq >= 2^20`** | `64 + (88 + 2469 + 56 + 84) = 2,761 <= 1,048,576` (`startMsg` len `96`) | `FarDepJ.lean:177`, `RunAbsHdr.lean:109` | **MATCH** |
| **EntryFlags & `cfg.key`** | `rulingsBuilt=true`, `tierOk=true`, `floorBits=97 >= minBits=95`, `blockCount=26`, `fitsNtt=true` (`nttLog=21`), `tablesOk=true`, `legacyStack=false`, `isJoint=true`, `cfg_key_present=true` | `EmittedRunTrace.lean:163`, `JRunAccept.lean:76`, `SealedFreshS.lean:260-261` | **MATCH** |
| **Vocabulary `R.inp.V`** | `131,072` (`d=3072`, `d_pad=4096`, `r_emb_bits=12`) | `SealedFreshS.lean:266` (`R.inp.V = 131072`) | **MATCH** |
| **Input endpoint geometry** | `encoded_cols = 2048`, `checked_cols = 256`, `inv_rate = 8` (rate `1/8`), `message_cols = 256` (`2^8`), `merkle_depth = 11`, `data_rows = 1`, `commitment_rows = 6` | Brief & `RunShieldInstP.lean:129-130` | **MATCH** |
| **Decoder canonicity** | Enforced by `Reader::fp` (`token_io.rs:1562-1568`, called from `compact_wire/joint.rs:98`): rejects any word `>= P = 2^64 - 2^32 + 1 = 18446744069414584321` | `FarDepJ.lean:215-217` (`Block.CoreCanon`, `Block.HidingCanon`) | **MATCH** |
| **R0 per-block checks (26 blocks)** | All 26 blocks loaded from export; `stage_ok = true` (`stage_block_is_the_statements`), `layout_ok = true` (`block_layout` & `stage_shape`), `passed = false` (standalone), `stage_gate_shift = 20`; `inputLayoutOk=true`, `outputLayoutOk=true`, `towerOk=true`, `wireOk=true` | `WireVerify.lean:126`, `SealedFreshS.lean:262-265` | **MATCH** |
| **`P0` boundary mask rows (`inRow`, `outRow`, `ioIn`, `ioOut`)** | `(in_row, io_in, io_out, out_row) = (128, 130, 128, 130)` (`bLogN=12`, `bDataRows=128`, `bRows=134`) | `SealedFreshS.lean:267-269` & `InstalledCover28Base.lean:773-775` expect `32/34`; `RunShieldInstP.lean:149,192` expect `bLogN=14, bDataRows=32, bRows=38` | **MISMATCH -> `FINDING-CFG-1`** |

---

## 4. Findings

### `FINDING-CFG-1`: `P0` sequential boundary mask rows (`128/130`) vs Lean's W16R2 `32/34` pins

- **Rust locations:**
  - `ops/zkp-mvp/gpu-metal/hashline/src/private_block/shape.rs:323-327`, `:737`, `:1130` — `is_w16b6b_shield_profile` (covering both `W16B6B_SHIELD_T128_H24_V2` [J v1] and `W16B6B_SHIELD_T128_H24_V3` [J v2]) pairs the compact A/H tower with W16B1 narrow endpoints: `endpoint_log_n = 12`, `endpoint_inv_rate = 8`, `endpoint_rows = 133` (unlike W16R2's `endpoint_log_n = 14`, `endpoint_rows = 37`).
  - `ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify.rs:1700-1706` (`ClassifyRunStatement::boundary_spec`) and `ops/zkp-mvp/gpu-metal/hashline/src/private_block/boundary.rs:202-207` (`BoundarySpec::mask_row(site) = data_rows() + 2 * site`) — since `t_pad * d_pad = 128 * 4096 = 2^19`, dividing by `2^12` gives `data_rows = 128` and `commitment_rows = 134`, so:
    - `in_row = st.boundary_spec(0)?.mask_row(0)? = 128` (`stage_in_c.rs:450,552`)
    - `io_in = st.boundary_spec(k)?.mask_row(1)? = 130` (`classify.rs:1951`)
    - `io_out = st.boundary_spec(k + 1)?.mask_row(0)? = 128` (`classify.rs:1951`)
    - `out_row = st.boundary_spec(26)?.mask_row(1)? = 130` (`stage_out_c.rs`)
- **Lean locations:**
  - `formal/ZK60Formal/Lib/SegmentRun/JHonest/SealedFreshS.lean:267-269` (`JConfigPins`: `hInRow`, `hIoOut`, `hOutRow`) and `formal/ZK60Formal/Lib/SegmentRun/JHonest/InstalledCover28Base.lean:773-775` (`ShieldInstanceOk`) require the W16R2 `32/34` pattern (`inRow = 32 ∧ ioIn = 34`, etc.).
  - `formal/ZK60Formal/RunShieldInstP.lean:149` (`shdP_incGeo`) and `:192` (`shdP_outcGeo`) hardcode W16R2's `bLogN = 14, bRows = 38, bDataRows = 32`.
- **Protocol impact:** In Profile J's joint mode, Rust routes all 54 IO claims through `joint_boundary::StageIo::record` (`token_io.rs:1148-1150`, `protocol.rs:4496`), which ignores `BoundarySpec::mask_row` and uses the single joint commitment's `within_mask_row = [2*ord, 2*ord+1]` (`joint_boundary.rs:141`). Thus no joint-mode proof or transcript byte depends on `128/130` vs `32/34`. However, Lean's `JConfigPins` (`hInRow`/`hIoOut`/`hOutRow`) cannot be proved against the exported deployed Rust constants (`jP0InRow = 128`, `jP0IoIn = 130`, `jP0IoOut = 128`, `jP0OutRow = 130`) until Lean reconciles those pins with W16B6B's `128/130` boundary geometry (or drops the unused sequential boundary-row pins in joint mode).
- **Non-finding note (v2 decoder query count):** `FarDepJ.jInNd_J = 15,104` matches Rust's v1 TwoStep IN-C decoder (`(2+12)*256 + (2+14)*256 + (2+14)*256 + (2+11)*256`). At Profile J v2 (`LeafRule::SaltedColumn`), single-query salted leaves reduce this by `4 * 256 = 1,024` queries to `14,080` (`(1+12)*256 + (1+14)*256 + (1+14)*256 + (1+11)*256`). Both values are exported (`jDecoderQueriesV1TwoStep = 15104`, `jDecoderQueriesV2SaltedColumn = 14080`).
- **Methodology & review notes:**
  - *Transcript op/query counts (review note a):* Because `zk60_export_j_config` is strictly witness-free and executes no prover/verifier run, `in_c_part_len` (`602`) and decoder query counts (`15,104` v1 / `14,080` v2) in `classify_j_config_export.rs:273-330` are computed from the live `StageLayout`, `Dim`, `JointInGeom`, and `PcsParams` via the verifier's call-schedule formulas rather than counted from a live proof transcript. They therefore confirm parameter and formula consistency against Lean (`InLenJ.jIncLen_J`, `FarDepJ.jInNd_J`), not an independent transcript execution measurement (which requires a full proof/verify run outside this read-only exporter).
  - *Hash helper call sites (review note b):* `classify_j_config_export.rs` header comment was updated (comment-only edit; binary and exported JSONs unchanged) to clarify that it adds no new hash call sites or profile string literals under `src/private_block/`, deriving all keys and statement digests through existing helpers in `wide` (`tower_keys_for_rule`) and `private_block` (`statement_digest`).

---

## 5. Hygiene Verification
- Zero local home paths, credentials, personal data, or agent names in any committed JSON, Lean, Python, or Rust file on `agy/j-config-export`.
- `JDeployedConstsJ.lean` imports only `ZK60Formal.Lib.NonVacuity`, exports constants plus the single required `ZK60.Lib.NonVacuitySpec` / `nonVacuity` witness (non-trivial premises over exported flags/header fit + explicit failure controls `dom.length != 35`, `inR != 32`, `jP0RowPattern32_34Ok = false`, `leafKey != jStageNodeKeyBytes`, `incLen != 605`; proved by `rfl` / `decide` with zero axioms; no `sorry`, no other theorems), is not root-imported in `ZK60Formal.lean`, and passes the exact `lean_gates.rs` `witness_driver` check.
- Separate temporary `CARGO_TARGET_DIR` and temporary Lean verification directory deleted after runs; main checkout's `hashline/target` untouched.
