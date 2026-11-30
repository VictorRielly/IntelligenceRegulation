# D63 Tick 81 `T-X1` Result — Value-by-Value Public-Table Corpus Check at `W16R2_SHIELD_T128_H24` (`export_u1`)

- **Date (UTC):** 2026-11-30
- **Branch:** `agy/d63-tx1-export-u1-tables` (branched from `d89c0ecdf`)
- **Profile / Export:** `W16R2_SHIELD_T128_H24` on installed Shieldstral-1.0-3B T128 classifier `export_u1`
- **Verdict:** **`PASS`** (`0` failed across `SHORT` + `FULL` + all negative controls + `T-P1` + `Item 128` + `s25_tests`/`s33_tests` + Lean axiom audit; `0` production code changes)

## 1. Scope & Pass Criteria Verification

1. **All 40 non-fold public tables (`9,617,408` `Fp2` entries) + 7 sampled matmul fold tables (`1,280` entries):**
   - Checked against `Tab.pubsU1` (`= Pub.pubsR13 c0 Pb Lay B (Tab.restU1 Pb nG)`), `DefW16.progW16`, `DefW16.logupSumW16`, `ZK60.Exec.Slot.W16R2.kindOf`, and `RunShapeShieldU1.shieldExportU1` in standalone `formal/ZK60Formal/BlockW16U1ExportCheck.lean` (not imported by `formal/ZK60Formal.lean`).
   - **Host half (`14` full tables, slots `0, 1, 4, 14..18`):** `(0,0)`, `(1,0)`, `(4,0)`, `(14,0..2)`, `(15,0..1)`, `(16,0..1)`, `(17,0)`, `(18,0..1)`.
   - **Lookup half (`26` full tables, slots `3, 19, 20`):** `(3,0)` `supp(L)`, `(19,0..15)` value columns, `(19,16..24)` 9 gates (`nRange=13`), `(20,0)` all-ones.
   - **Sampled fold half (`7` slots `5, 6, 7, 10, 11, 12, 13`):** `1,280` sampled fold entries (`FSAMPLE`) + `1,280` exact weight columns (`WCOL`) verified against `foldSampleU1` via proved `fastFoldSampleU1_eq` and `foldSampleU1_eq`.
   - **Zero-discrepancy checks:**
     - **`SHORT + neg`** (`run=42a7c77619ad`, `286 s`, `4.04 GiB` RSS): **`350 passed, 0 failed`**, **`63 of 63` negative controls caught**.
     - **`FULL + neg`** (`run=3e400263144a`, `594 s`, `4.60 GiB` RSS): **`2,070 passed, 0 failed`**, **`81 of 81` negative controls caught**.
2. **Explicit pad-tail verification (`pad_stored: 387`, `pad_tables: 9`):**
   - `gamma_a[3072..4096) == 0` and `gamma_m[3072..4096) == 0` verified across **all 26 layers** of `export_u1` in Rust AND explicitly checked on both stored arrays and full `(14,0)`/`(14,1)` tables (`131,072` pad entries each) in Lean.
   - `supp(D)` `(0,0)`, `(1,0)`, `(14,2)`: `1` on `[0..3072)`, `0` on all `131,072` pad entries `[3072..4096)` per table.
   - `group_col` `(18,0)` & `supp(F)` `(18,1)`: `0` on all `917,504` pad entries `[9216..16384)` across 128 token rows (`supp(F)` `1` on `[0..9216)`).
   - `supp(L)` `(3,0)`: `1` on `[0..1152)`, `0` on all `15,232` pad entries `[1152..16384)`.
   - `ACT` support gate `(19,17)`: `1` on `[0..12288)` (`nG = 3`), `0` on all `4,096` pad entries `[12288..16384)`.
   - Sampled padded `WCOL` weight columns: all **`384`** sampled padded input columns across `Q, K, V, G, U, D` are identically zero.
   - Onto axes: `tokens = t_pad = 128`, `q_heads = h_pad = 32`, `trueSlot` all `1`, `headSlot = 0..31` (zero pad entries on causal mask and RoPE).
3. **`W16R2_PUBLIC_TABLES_READ_20261127.md` Finding 5 (`nG` pinning) — CLOSED:**
   - Across **all 26 layers** of `export_u1`, `AccuracyPublic::groups().len() == shieldExportU1[k].nG` (`3` on layer 0), every layer passes CS-6 `blk.digest() == ep.digests[k]`, every `ACT[g][2048] == 0`, and every `group_ids` entry lies in `0..nG`.
   - `BlockPublic::digest()` length-frames and hashes `AccuracyPublic::encode()` (domain `b"zk60-low-public/v2\0"`, encoding `groups.len() as u64` plus all group scales/tables with `encoded_len` stride `8,208 B/group`), cryptographically binding `nG` at the run-verifier level (`CS-6`).
4. **Tick 83 `T-P1` (`PubGen` descriptor parity) & Item 128 (switch byte-identity) at `W16R2_SHIELD_T128_H24`:**
   - Deployed mode (`HL_HOST_FAST=1, HL_HOST_FAST_W2=0`): `11` `PubGen` tables (`7,897,088` `Fp2` entries) matched materialized `Tab::Pub` vectors entry-for-entry (`0` mismatches).
   - W2 mode (`HL_HOST_FAST=1, HL_HOST_FAST_W2=1`): `16` `PubGen` tables (`9,224,192` `Fp2` entries) matched materialized `Tab::Pub` vectors entry-for-entry (`0` mismatches).
   - `CoreProof` across `(hf=0, w2=0)`, `(hf=1, w2=0)`, and `(hf=1, w2=1)` is **3-way byte-identical**, accepted by production `protocol::verify_core` on CPU.

## 2. External Corpora & Check Logs (Stored Outside Repository)

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `tx1_u1_layer0_short.txt` | `466,997` | `f42bd142aa3af1a19cac6384c40572cf0f3785aa68629efdbc1f3abf5dbc722e` |
| `tx1_u1_layer0_full.txt` | `78,247,802` | `46b07a5938e2c2580e1947cb4695df3c22a1105ca90e2dbac159020738a8a6b9` |
| `lean_short_neg.log` | `4,547` | `875eddddd26e73ed6b8e6264e4d52326044a121c7794eb15451d7c0217783071` |
| `lean_full_neg.log` | `5,992` | `55892f9cbdc795484c27bdca09b0684df7a718c3898ffcbdb30792413e254f78` |

## 3. Guarded Runs & Stop-Line Margins

| Guard Run ID | Label | Class | Exit | Wall (s) | Peak RSS (GiB) | Summary |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `fb361ae563f7` | `agy-tx1-rust-build` | `build` | `0` | `38` | `4.35` | CPU-only test binary build |
| `aa52bdb30c97` | `agy-tx1-rust-export` | `cpu` | `0` | `48` | `3.82` | 26-layer pre-audit + Layer-0 prove/verify + `T-P1` + Item 128 + corpus export |
| `cfd30e59a6f3` | `agy-tx1-lean-build-v4` | `build` | `0` | `6` | `4.17` | Standalone Lean checker build (`0` warnings) |
| `42a7c77619ad` | `agy-tx1-lean-short-v2` | `cpu` | `0` | `286` | `4.04` | `SHORT + neg`: `350 passed, 0 failed`, `63/63` caught |
| `3e400263144a` | `agy-tx1-lean-full-v2` | `cpu` | `0` | `594` | `4.60` | `FULL + neg`: `2,070 passed, 0 failed`, `81/81` caught |
| `c16aad4fb842` | `agy-tx1-axioms-s25-s33` | `cpu` | `0` | `15` | `4.69` | Lean `#print axioms` + token scan + `s25_tests` (`20/20`) + `s33_tests` (`10/10`) |

- **Stop lines:** Peak RSS `4.69 GiB << 96 GiB`; max leaf wall `594 s << 14,400 s`; free disk `92 GiB >= 45 GiB`.

## 4. Lean Soundness & Axiom Audit

All fast-path evaluators used in `BlockW16U1ExportCheck.lean` are proved equal to the formal specification (`Tab.pubsU1 Pb Lay B nG = Pub.pubsR13 W16U1.c0 Pb Lay B (Tab.restU1 Pb nG)`):

- `pubsU1_pubsU1F`, `foldSampleU1_eq`, `fastFoldSampleU1_eq`, `fastTabU1_eq`, `fastTabU1_eq_pubsU1`, `foldTerm_eq`: `[propext, Classical.choice, Quot.sound]`
- `fold_entry_of`, `fprintA_eq_fprint`: `[propext, Quot.sound]`
- `sumRange_eq`: `[]` (no axioms)
- Zero `sorry`, `axiom`, `partial`, `unsafe`, or `native_decide` in code; `formal/ZK60Formal.lean` does not import `BlockW16U1ExportCheck`.

## 5. Negative Controls Summary

- **`SHORT + neg` (`63 / 63` caught):** `40` single-table fingerprint mutations + `23` data/calibration/kind/sum-claim mutations (including `gamma_a`/`gamma_m` live & pad tails, `rope_cos`/`rope_sin`, `group_ids`, `exp`, `ACT` live & `ACT[0][2048]`, `nG`, header `nG`, `gate`, `beta`, `trueSlot`, `tokens - 1`, standalone slot kinds on **both** slot `19` `SC_TAB` and slot `21` `SC_IO_IN`, slot public-table counts `14` & `19`, and `SUMCLAIM`/`PART` offset & coef).
- **`FULL + neg` (`81 / 81` caught):** all `63` controls above (with full-table entry mutations on all `40` tables) + `6` explicit full-table pad-tail mutations (`(14,0)`, `(14,1)`, `(18,0)`, `(18,1)`, `(3,0)`, `(19,17)`) + `12` fold controls (`Q`/`G` multipliers, `SC_QMM`/`SC_WO` draws, `SC_GMM` sample entry, and `WCOL` single-weight mutations on all `7` matrices `Q, K, V, O, G, U, D`).
