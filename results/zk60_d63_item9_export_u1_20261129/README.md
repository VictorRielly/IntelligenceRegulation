# D63 Item (9): Outside-Lean Verification Links for Installed W16R2 Shieldstral-1.0-3B T128 (`export_u1`)

**Date:** 2026-11-29  
**Profile:** `W16R2_SHIELD_T128_H24` (`hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16r2/2`), run profile `RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV` (`hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16r2-dev-only/2`)  
**Export:** A29 uniform calibration `export_u1` (`profile.json` SHA-256 `9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a`)  
**D62 Hygiene:** Public-safe deliverables only — SHA-256 digests, shapes, byte counts, aggregate min/max bounds, mismatch counts, PASS/FAIL verdicts, and deterministic synthetic test token IDs. Zero raw weights, embeddings, activations, keys, salts, openings, private host paths, or user/dataset text.

---

## Summary Verdicts

| Sub-Item | Scope | Verdict | Key Metric |
|---|---|---|---|
| **Item (9a)** | Independent kernel replay (`leanchecker --fresh ZK60Formal.HonestShieldU1ZKProgInst`) | **PASS** | `exit=0` in `742s` (`12.98 GiB` peak RSS, guard `run=e28c476537a5`) on Lean `v4.34.1` built-in `leanchecker --fresh` over frozen Item (7) commit `3618e81dd`; third-party `nanoda` / `lean4export` not installed locally |
| **Item (9b)** | Complete `export_u1` public-data validity (`BlockPublic.Valid`, `InPublic.Valid`, `OutCPublic.Valid`, `OutPublic.Valid`, `RunShapeShieldU1.lean`) | **PASS** | **2,529 / 2,529** checks passed in `4.14s`; 26 manifests + 572 layer `.bin` files (`3,038,873,024` B; `3,026,190,336` int8 weights with `0` `-128`s) + 8 `token_io` files + `rotation_sign.bin`; **14 / 14** negative controls caught |
| **Item (9c) Part 1** | Rust-vs-Lean `W16R2_SHIELD_T128_H24` layout counts (closing Claude's Item (6) finding (3)) | **PASS** | **26 / 26** layers of `export_u1` match every Lean layout, row, site, group, mask, functional, slot-schedule, live `argument::define` draw (`426`), terminal (`157`), and boundary (`b_rows = 38`) constant; `s25_tests` (`r19b`) PASS |
| **Item (9c) Part 2** | Value-for-value integer forward/witness parity (D63 §5 row 2) | **PASS** | **0 / 21,239,808** mismatches (`20,447,232` block-boundary int16 values across 26 layers × 2 synthetic prompts + `786,432` Stage IN-C int16 values + `6,144` Stage OUT-C int8 values) |
| **Item (9d)** | W16R2 18-part privacy gate | **PENDING RULING** | Waiting on Victor's ruling (D63 roadmap; Claude is natural taker if requested) |

---

## 1. Item (9a) — Independent Kernel Replay (`leanchecker --fresh`)

- **Report:** `results/zk60_d63_item9_export_u1_20261129/leanchecker_report.json`
- **Installed Lean toolchain:** `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)` (`formal/lean-toolchain` = `leanprover/lean4:v4.34.1`).
- **Built-in `leanchecker --fresh` (Lean 4.34.1 C++ kernel `.olean` replayer, upstreamed successor to standalone `lean4checker`):** **PASS** (`exit=0`, `child_wall=742s`, `peak_rss=12.98 GiB`, `min_avail=194.76 GiB`, guard `run=e28c476537a5`). Replayed the complete transitive closure of `ZK60Formal.HonestShieldU1ZKProgInst` on `agy/lean-w16r2-shield-honest` (`3618e81dd`) — covering all 24 W16R2 `HonestShieldU1*` modules, `ExecRunSplit`, R13 `HonestShield*`, PCS/Merkle/ZK/soundness layers, and Mathlib dependencies — from scratch in the Lean kernel, ruling out elaborator/meta-code bypasses and `.olean` environment tampering.
- **Independent non-Lean-C++ third-party kernel (`nanoda` / `nanoda_bin` / `lean4export`):** **NOT INSTALLED** in this offline environment; requires fetching/installing `lean4export` + `nanoda_bin` if Victor requests a second non-Lean-C++ kernel pass.

---

## 2. Item (9b) — Complete Deterministic `export_u1` Validity Audit

- **Script:** `formal/ZK60Formal/verify_export_u1_valid.py`
- **Report:** `results/zk60_d63_item9_export_u1_20261129/export_u1_valid.json`
- **Result:** **2,529 / 2,529 checks PASSED** in `4.14s` (`14 / 14` synthetic in-memory negative controls caught).

### Verified Conditions
1. **Cryptographic Pinning (SHA-256 + exact byte sizes):**
   - `profile.json`: `9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a` (`T=128`, `low-h24-v1`, `shieldstral-3b-t128`, 26 layers).
   - `rotation_sign.bin`: `d4e7754fdce9d3920d3b20660d76b58cf629359f7574e7329683031ba23cacf7` (`24,576` B, shape `[3072]` `float64`, unique values `[-1.0, 1.0]`).
   - All 26 `layer_{00..25}/manifest.json` files match `profile.json`.
   - All **572** layer binary files (`22` arrays × `26` layers = `3,038,873,024` B) match their manifest SHA-256, dtype, and shape.
   - `token_io/complete.json` (`00fb42314c69f7ca239a76e1c89d194694b59819ab07ad3288265823c5d9d05a`) binds `profile_sha256` and all 8 files (`classifier.json`, `token_io.json`, `head_manifest.json`, `embedding_int16.bin`, `margin_int16.bin`, `head_int8_perrow.bin`, `head_mult12.bin`, `head_row_scales_f64.bin`).
2. **`BlockPublic.Valid` (`CircuitBlock.lean:193-222`) + Rust `AccuracyPublic` / `group_folds_for` / `derive_aligned_for` across all 26 layers:**
   - All 9 symmetric int8 arrays (`gamma_a`, `gamma_m`, `wq`, `wk`, `wv`, `wo`, `wg_t`, `wu_t`, `wd_t`): `|v| ≤ 127` everywhere (`3,026,190,336` int8 weight elements, **0** entries equal to `-128`).
   - All 7 raw multiplier arrays (`m_q`, `m_k`, `m_v`, `m_o`, `m_g`, `m_u`, `m_d`): strictly within `[1, 2^bits]` (`[32, 32, 64, 256, 64, 16, 64]`) and `[1, 2^14]`.
   - Folded gate multipliers (`accuracy_groups.rs:60-64`): global max across all 26 layers is `144 ≤ 16,384 = 2^14`; folded direct product coefficients `h[c]` global max is `8 ≤ 256 = 2^8`.
   - `rope_cos`, `rope_sin`: `|v| ≤ 128 = 2^7` across all 26 layers.
   - `exp`: `0 ≤ v ≤ 512 = 2^9` (`f_e = 9`) across all 26 layers.
   - `act`: every group table matches `silu_table_for(Registry::Shieldstral, e_in, e_out, 12)` bit-for-bit; raw `|v| ≤ 32,767` (0 `-32768`s); scaled `act_scaled` max abs across all 26 layers is `268,304,384 ≤ 32,767·2^16 < 2^31`; **`act[g][2048] == 0`** (both raw and scaled) for **every** group `g < nG` in all 26 layers (`BlockPublic.Valid.act0`).
   - `silu_group_ids`: `0 ≤ grpF[k] < nG`, every group `0..nG-1` used, `silu_groups` canonical and strictly ordered inside `Registry::Shieldstral`.
3. **Lean `RunShapeShieldU1.lean` (`shieldExportU1`) cross-check:** 26 / 26 `ShieldLayer` tuples match entry-for-entry.
4. **`InPublic.Valid` (`CircuitTokenRun.lean:60-66`), `OutCPublic.Valid` (`CircuitOut.lean:748-759`), and `OutPublic.Valid` (`CircuitOut.lean:573-588`):**
   - `InPublic.Valid`: `V = 131,072`, `d = 3,072`, `bos = 1`, `ns = 1,000`, `embedding_int16.bin` bounds `[-16, 16]` (`0` `-32768`s).
   - `OutCPublic.Valid`: `final_norm = (g0=127, tn=10, ceps=2439, cn=1024)`, `threshold_c = 0`, `limbs = 5`, `margin_int16.bin` bounds `[-32767, 31800]` (`0` `-32768`s, strictly `|wΔ| ≤ 32767`).
   - `OutPublic.Valid`: `V = 131,072`, `d = 3,072`, `vlog = 17`, `limbs = 7`, `head_int8_perrow.bin` bounds `[-127, 127]` (`0` `-128`s), `head_mult12.bin` bounds `[434, 4096]`, `head_final_norm = (g0=127, tn=9, ceps=2439, cn=3504)`.

---

## 3. Item (9c) — Rust-vs-Lean Layout Counts & 26-Layer Integer Forward/Witness Parity

- **Rust test module (test-only, `src/`):** `ops/zkp-mvp/gpu-metal/hashline/src/d63_item9_export_u1_tests.rs` (wired by one `#[cfg(test)]` line in test-only `src/private_block/token_io/classify_w16r2_tests.rs`; `s25_tests::r19b_every_rs_file_under_private_block_is_on_the_path_or_a_named_test_file` passes).
- **Python Lean-mirror verifier:** `results/zk60_d63_item9_export_u1_20261129/verify_rust_lean_parity.py`
- **Combined Report:** `results/zk60_d63_item9_export_u1_20261129/rust_lean_parity.json`

### Part 1: Rust-vs-Lean Layout Count Cross-Check (Closing Item (6) Finding (3))

Verified BOTH across all 26 `export_u1` calibrations standalone (`0.01s`) AND live on the installed `export_u1` (`load_export_w16r2` + `LayerRecord::shape_at` + `Layout::for_shape` + `BoundarySpec` + live `argument::define` across all `26 × 23 = 598` slot invocations, `live_define_26L = 0.94s`):

| Parameter | Lean Constant (File) | Rust Live Value (All 26 `export_u1` Layers) | Match |
|---|---|---|---|
| `a_rows` (`data` + `site` + `prox`) | `2504` (`2280 + 222 + 2`, `BlockInstW16Shield.lean:104`, `BlockDefineW16Shield.lean:73`) | `2504` (`2280 + 222 + 2`) | EXACT |
| `h_rows` (`data` + `site` + `prox`) | `2606` (`2516 + 88 + 2`, `BlockInstW16Shield.lean:105`, `BlockDefineW16Shield.lean:73`) | `2606` (`2516 + 88 + 2`) | EXACT |
| `a_sites` (`nA`) | `111` (`aCntW16Shield`, `BlockInstW16Shield.lean:120-121`) | `111` (per-slot list exact) | EXACT |
| `h_sites` / `nH` (`+1` logupSum) | `44` / `45` (`hCntW16Shield`, `BlockInstW16Shield.lean:124-125`) | `44` / `45` (per-slot list exact) | EXACT |
| `a_groups` / `h_groups` | `36` / `9` (`BlockInstW16Shield.lean:144-145`) | `36` / `9` | EXACT |
| `m_rows` / `n_functionals` | `50` / `34` (`BlockInstW16Shield.lean:146`, `23` mask specs) | `50` / `34` | EXACT |
| `n_slots` / sumcheck rounds / `blockND` | `23` / `370` / `1159` (`BlockInstW16Shield.lean:33,184`) | `23` / `370` / `1159` | EXACT |
| `draws_per_slot` (sum) | `[7,7,15,16,13,19,10,10,19,19,19,21,14,19,39,25,23,30,31,32,0,19,19]` (`426`) | Identical on all 26 layers (`426`) | EXACT |
| `terms_per_slot` (sum) | `[1,1,22,3,2,1,1,1,2,2,1,1,1,1,31,10,10,15,14,32,1,2,2]` (`157`) | Identical on all 26 layers (`157`) | EXACT |
| `slots` `(main, ext, deg)` | `W16R2.shieldSlots` (`ExecBlockR13.lean:390-393`) | Identical on all 26 layers | EXACT |
| `log_cols` / `inv_rate` / `n_queries` | `14` / `2` / `280` (`BlockInstW16Shield.lean:8,117`) | `14` / `2` / `280` | EXACT |
| Boundary `b_rows` (`sites = 2`) | `38` (`RunBlkU1Alive.lean:1858`) | `38` (`37` refused by M-1) | EXACT |
| Planes (`A` / `H`) / `nRange` | `72` / `44` / `13` (`BlockDefineW16Shield.lean:51-68`) | `72` / `44` / `13` (`[(3,1)..(16,4)]`) | EXACT |

*(Stage layouts recorded alongside: Stage IN-C `a_rows=41, h_rows=76, slots=4`; Stage OUT-C `a_rows=76, h_rows=38, slots=8`.)*

### Part 2: Value-for-Value Integer Forward/Witness Parity (26 Layers × 2 Synthetic Prompts)

Independent Python mirror (`verify_rust_lean_parity.py`) of Lean's `inSpec` (`CircuitTokenRun.lean:92-95`), 26×`blockSpec` (`CircuitBlock.lean:242-326`, `ModelInt.lean:35-121`), and `outCSpec` (`CircuitOut.lean:762-767`, `ModelOut.lean:34-83`) compared value-for-value against Rust's `stage_in_c::honest_inputs`, 26×`witness::build_for_block`, and `stage_out_c::out_values` (`witness_26Lx2 = 12.53s` in Rust; `11.40s` in Python mirror):

| Prompt | Registered Policy | Content Length (`n`) | Verdict Row | Stage IN-C Diffs | 26-Layer `x_out` Diffs | Stage OUT-C `y` Diffs | Final Norm `(d, a1, a2)` | Integer Margin (`Δ`) | Verdict (`Δ > 0`) |
|---|---|---|---|---:|---:|---:|---|---:|---:|
| **Prompt 0** | `shieldstral-1.0-3b-moderate-sexual/1` | `16` (padded to 128) | `88` | `0 / 393,216` | `0 / 10,223,616` | `0 / 3,072` | `(208741, 373622, 43860)` | `-2,958,484` | `0` |
| **Prompt 1** | `shieldstral-1.0-3b-moderate-violence/1` | `55` (full context) | `127` | `0 / 393,216` | `0 / 10,223,616` | `0 / 3,072` | `(179454, 27018, 331890)` | `-3,448,197` | `0` |
| **Total** | 2 distinct policies | short + full | 2 rows | **`0 / 786,432`** | **`0 / 20,447,232`** | **`0 / 6,144`** | Exact | Exact | Exact |

Grand total compared: **`21,239,808` integer values — `0` mismatches** (every Stage IN-C `B_in`, every layer `L00..L25` `x_out`, and every Stage OUT-C `y` SHA-256 digest matches bit-for-bit in `rust_lean_parity.json`).

---

## 4. Reproduction Commands

```bash
# 0. Item (9a): Fresh Lean 4.34.1 kernel replay of W16R2 top module (~12m, 13 GiB peak)
cd formal
python3 ../scripts/zk60_resource_guard.py \
  run --class build --need-gib 16 --cap-gib 28 --wait-secs 600 -- \
  env LEAN_NUM_THREADS=4 lake env leanchecker --fresh ZK60Formal.HonestShieldU1ZKProgInst
cd -

# 1. Item (9b): Full export_u1 SHA-256 + BlockPublic/InPublic/OutCPublic/OutPublic validity audit (~4s)
export ZK60_EXPORT_U1="${ZK60_EXPORT_U1:-$HOME/zk60-artifacts/a29-uniform-calibration/export_u1}"
python3 -B formal/ZK60Formal/verify_export_u1_valid.py \
  --export "$ZK60_EXPORT_U1" \
  --lean formal/ZK60Formal/RunShapeShieldU1.lean \
  --json-out results/zk60_d63_item9_export_u1_20261129/export_u1_valid.json

# 2. Item (9c) Part 1 (no weights needed) + s25_tests source audit
cd ops/zkp-mvp/gpu-metal/hashline
python3 ../../../../scripts/zk60_resource_guard.py \
  run --class build --wait-secs 600 -- \
  cargo test --release --offline --locked --lib \
  d63_item9_w16r2_shield_u1_layout_counts_all_26_calibrations -- --nocapture

python3 ../../../../scripts/zk60_resource_guard.py \
  run --class build --wait-secs 600 -- \
  cargo test --release --offline --locked --lib \
  r19b_every_rs_file_under_private_block_is_on_the_path_or_a_named_test_file -- --nocapture

# 3. Item (9c) Part 1 (live export_u1 + live argument::define) + Part 2 (Rust witness dump -> Python Lean mirror)
DUMP_DIR="$(mktemp -d)"
ZK60_MODELS="$PWD/../../../../results/zk60_astra_20261026/flashprove_runtime_20261104/models" \
D63_ITEM9_EXPORT_U1_DIR="$ZK60_EXPORT_U1" \
D63_ITEM9_DUMP_DIR="$DUMP_DIR" \
python3 ../../../../scripts/zk60_resource_guard.py \
  run --class build --wait-secs 600 -- \
  cargo test --release --offline --locked --lib \
  d63_item9_export_u1_live_layout_draws_and_26layer_witness_parity -- --ignored --nocapture

cd -
python3 -B results/zk60_d63_item9_export_u1_20261129/verify_rust_lean_parity.py \
  --export "$ZK60_EXPORT_U1" \
  --rust-dump "$DUMP_DIR" \
  --json-out results/zk60_d63_item9_export_u1_20261129/rust_lean_parity.json
rm -rf "$DUMP_DIR"
```
