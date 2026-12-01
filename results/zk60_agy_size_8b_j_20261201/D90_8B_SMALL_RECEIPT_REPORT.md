# D90 8B Small Receipt (`agy/size-8b-j`) — Gates (1)–(6) Report

- **Branch:** `agy/size-8b-j` (base: `974aab818da664f09cf6f252185a2df1896da0d1` on `perf/zk-batch-optimizations`)
- **Date (UTC):** `2026-12-01`
- **Status:** **PASS on all Gates (1)–(6)**; committed on `agy/size-8b-j` only (unmerged, unpushed, awaiting Claude's readback).
- **Development-Profile Disclaimer (D63/D90):** Opt-in development profile (`D55OptIn::dev_8b_joint_j31()`). Refused on sequential D12a (`prove_run_with` / `RunVerifier::start`) and under all legacy selectors. Zero byte change to any existing registered or development profile.
- **Scope Compliance:** `ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify_run.rs` is **untouched**. No binaries, receipts, or local paths are committed.

---

## 1. Architecture Summary (Sol D83 + Tick 80)

Target: Llama-3-8B T128 H24 (`32` blocks, `width=4096`, `hidden=14336`, `32 Q / 8 KV` heads), replacing the `818,728,672 B` legacy `W16R2` D55 receipt with:

1. **Compact `/2` wide-packed `A`/`H` per block** (`W16B6B_8B_T128_H24_V2`, `"hashline-zk-mr1/private-block-llama-3-8b-t128-lh24-w16b6b-dev/2"`):
   - `2,280` `A` rows → `36` wide rows; `2,516` `H` rows → `40` logical + `2` hiding = `42` physical lanes → `78` opened lanes; `code_log = 21`; rungs `W2: 138/18`, `W3: 120/15`, `W4: 120/16`; legacy `M` retained at `243,712 B/block`.
   - Reuses the Metal wide NTT and Batch 3 Metal first fold with no new GPU kernels.
2. **One joint internal-boundary commitment `J31`** (`JointConfig::LLAMA_8B_J31`):
   - `31` internal boundaries (`62` sites, `32` logical rows, `34` physical lanes, `code_log = 20`, `fold_rounds = [5, 6, 5]`, `has_endpoint_stages = false`), `J31` root + payload = `657,232 B`.
   - Lock-free single-use `ForkBlockPairs` / `ForkJointClaims` / `ForkJointProver` / `ForkJointVerifier` across D55 Phase 1 (commit `J31` root), Phase 2 (parallel fork proving of 32 compact blocks), and Phase 3 (single `J31` opening + 2 retained endpoints).
3. **Two retained caller-committed external endpoints:**
   - Standard `W16R2` rate-2 geometry (`endpoint_log_n = 14`, `endpoint_inv_rate = 2`, `endpoint_rows = 37`, `761,728 B` each = `1,523,456 B`).
4. **Separate D55+J31 wire framing** (`run_fork_wire.rs`, leaving legacy magics untouched):
   - `HLFKJH01` head (`112 B`), `HLFKJB01` fork (legacy `M` + length-prefixed compact `A`/`H` tower), `HLFKJT01` tail (`J31` `JointWire` + 2 legacy endpoints = `2,180,772 B`).
5. **Whole-Run Soundness Accounting (derived, never hardcoded):**
   - **`floor_bits = 97`** (`total_bits = 97.2751`, `col_bits = 101.2492`, `logup_bits = 97.9406`, `omitted_bits = 98.9839`, `wire_openings = 34`; per-block `/2` tower `104.0138 bits`, `J31` tower `104.75 bits`).

---

## 2. Comparison vs Baselines & Sol Model

| Metric | Legacy 8B W16R2 D55 (Measured) | Sol D83 + Tick 80 Model | D90 8B Compact + J31 (Measured, 3-Pass Mean) |
|---|---:|---:|---:|
| Receipt size (bytes) | `818,728,672 B` | `38,381,864 B` mean (`38,875,668 B` ceil) | **`38,394,505 B`** (`+0.033%` vs model; **`21.32×` smaller** vs legacy) |
| Prove wall (6 workers, Metal) | `3.678 s` | `37–56 s` | **`10.325 s`** (`12.40 proved tok/s`; **3.6× faster** than scenario) |
| Prove process CPU-s (6 workers) | `42.7 CPU-s` | `284–430 CPU-s` | **`182.278 CPU-s`** (**36% lower** than scenario) |
| Verify wall (6 threads, CPU) | `1.15 s` | — | **`3.295 s`** (`79.404 CPU-s`) |
| Whole-run soundness floor | `97 bits` | `≥ 97 bits` | **`97 bits`** (`97.2751 bits` derived) |

---

## 3. Gates (1)–(6) Summary

### Unit & Census (`s24`, `s25`, `s33`, `hash_domain_tests`, `block_compact`, `joint_boundary`, `d90_`)
- **Result:** **PASS (`51/51`, 0 failed, 2 ignored)** — Guard `2e0fb9015a67` (`exit=0`, `200.1 s`, `5.47 GiB` RSS).
- All 110 profile strings, 34,803 hash input kinds, and 5,780 J-7a layouts pass with 0 new collisions.

### Gate (1) — Single Compact 8B Block (Metal GPU & CPU)
| Mode | Guard Run | Exit | Wall | Peak RSS / VRAM | Prove Wall / CPU | Verify Wall | Tower / M / Endpoint (B) |
|---|---|---:|---:|---:|---:|---:|---:|
| Metal GPU (`HL_GPU=1`, final tree) | `d5f7bc885d5a` | `0` | `2.5 s` | `5.06 GiB` / `1,659 MiB` | `1.161 s` / `12.928 s` | `0.217 s` | `861,868` / `243,712` / `761,728` |
| CPU (`HL_GPU=0`) | `70b8c3ed278e` | `0` | `7.9 s` | `5.42 GiB` / — | `6.531 s` / `38.487 s` | `0.215 s` | `863,660` / `243,712` / `761,728` |

Tampered tower byte refused on both GPU and CPU.

### Gate (2), Gate (3), and Gate (6) — Full 32-Block 8B D55+J31 Run (Exact Final Tree)
- **Guard Run:** `b29a06a7e031` (`exit=0`, `214.7 s`, peak RSS `34.08 GiB`, peak VRAM `10,595 MiB`, min avail `185.01 GiB`).
- **Gate (2) Worker Parity & Disk Roundtrip:**
  - `workers=1`: `38,397,604 B` (`head=112`, `forks=36,216,720`, `tail=2,180,772`), `wall=28.271 s`, `cpu=291.145 s` (`commit=0.171`, `forks=27.710`, `join=0.289`), verified at 1 and 6 threads (`10.087 s` combined).
  - `workers=6`: `38,394,132 B` (`head=112`, `forks=36,213,248`, `tail=2,180,772`), `wall=10.260 s`, `cpu=182.582 s` (`commit=0.132`, `forks=9.706`, `join=0.305`), verified at 1 and 6 threads (`10.876 s` combined).
  - Disk roundtrip (`write_fork_receipt` + `verify_run_with_forks_from_dir`) SHA-256 exact.
- **Gate (3) Rejection Controls (15/15 REFUSED):**
  - `head_jroot`, `head_s0`, `fork_tower`, `fork_m`, `fork_swap`, `tail_j31`, `tail_in`, `tail_out`, `wrong_selector` (legacy W16R2 D55 verifier), `endpoint_root_swapped`, `j_site_moved_prover`, `j_site_moved_verifier_swap` (after non-vacuous positive control), `j_site_moved_verifier_offset`, `stale_fork_state`, `claim_not_joined`.
- **Gate (6) 3-Pass 6-Worker Benchmark:**

| Pass | Total Bytes | Head / Forks / Tail (B) | Min / Max Fork (B) | Prove Wall (commit / forks / join) | Prove CPU-s | Verify Wall / CPU-s | Ratio vs 818M |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | `38,381,988` | `112` / `36,201,104` / `2,180,772` | `1,128,280` / `1,133,976` | `10.329 s` (`0.151`/`9.766`/`0.304`) | `181.360` | `3.158 s` / `80.197` | `21.33×` |
| 1 | `38,405,668` | `112` / `36,224,784` / `2,180,772` | `1,128,808` / `1,135,064` | `10.255 s` (`0.150`/`9.675`/`0.297`) | `182.682` | `3.335 s` / `79.118` | `21.32×` |
| 2 | `38,395,860` | `112` / `36,214,976` / `2,180,772` | `1,128,984` / `1,134,744` | `10.391 s` (`0.152`/`9.749`/`0.362`) | `182.791` | `3.393 s` / `78.896` | `21.32×` |

### Gate (4) — Existing Profiles Byte-Identical & Cross-Selector Refusals
- Rebuilt `zk60_classify`: CPU-only `9ee067054bd2` (`exit=0`, `55.7 s`, `1.78 GiB`), Metal `fcaf07f7272e` (`exit=0`, `63.4 s`, `2.06 GiB`).
- Legacy 8B `W16R2` D55 anchor: `64f3f7e432d2` (`exit=0`, `39.6 s`, `18.01 GiB` RSS, `21,201 MiB` VRAM) — exact `818,728,672 B` (forks N=6, `3.678 s` prove, `1.15 s` verify) and `818,728,480 B` (serial D12a, `8.907 s` prove, `3.34 s` verify).
- Frozen 3B `W16R2` replay: `e5e1fdcda18f` (`exit=0`, `669,561,472 B`, `794eb7cf...`, `97 bits`, ACCEPTED); refused under `J` (`7c7fd422111a`, `exit=1`).
- Frozen 3B `/1` replay: `707da9b41062` (`exit=0`, `45,808,552 B`, `5d6cfd45...`, ACCEPTED); refused under `/2` (`49da8b3238c4`, `exit=1`) and `J` (`7aae5029aa27`, `exit=1`).
- Frozen 3B `/2` replay: `0bc44491e863` (`exit=0`, `46,175,696 B`, `b59153f6...`, `97 bits`, ACCEPTED); refused under `/1` (`bbd647b15919`, `exit=1`) and `J` (`52329cc19fe3`, `exit=1`).
- Live trained 3B `J` (`w16b6j-dev-v1`, pin `532b47c31d9d` `a7d627c3...`): proved Metal (`8c16b867bb99`, `exit=0`, `31,304,364 B`, `33.421 s`, `7.02 GiB` RSS / `4,930 MiB` VRAM), verified CPU-only (`06169d33a144`, `exit=0`, `not-flagged`, `97 bits`, `11.351 s`), refused under `W16R2` (`992be2da52ff`, `exit=1`), `/1` (`763028ff83d5`, `exit=1`), and `/2` (`adafe1bd2f72`, `exit=1`).

### Gate (5) — Dual Feature Builds & Full `hashline` Suite
- `--features gpu-metal --release --lib --bins --no-run`: `cbd1912e0247` (`exit=0`, `195.4 s`, `6.19 GiB` RSS).
- `--no-default-features --release --lib --bins --no-run`: `c370ed565788` (`exit=0`, `175.9 s`, `5.71 GiB` RSS).
- Full `--lib --bins` suite (`HL_GPU=0`): `5faa2b67f357` (`508.1 s`, `11.97 GiB` RSS) ran `1,074 passed; 2 failed; 166 ignored` (all source/soundness/domain-separation invariants including `w16r2_the_lemmas_load_bearing_invariants_are_pinned` passed). Both bulk-run failures were fixture-path lookups only and each passed on re-run:
  - `accuracy_v2_dense_witness_matches_all_nineteen_independent_integer_traces` with `r14-security-tier/loader-fixtures`: `8485cd6f39d8` (`exit=0`, `0.7 s`).
  - `a_toy_receipt_made_before_f12_is_refused` with the 4 archived pre-F12 toy receipts staged: `18cd4f696e36` (`exit=0`, `0.1 s`, 4/4 refused).
- **Combined non-ignored pass count:** **`1,076 / 1,076` (0 code failures, 166 ignored)**.

---

## 4. Modified Source Files (13 files; `token_io/classify_run.rs` untouched)

| File | SHA-256 |
|---|---|
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/argument.rs` | `186fb805a32a258f997b746608d0ead28775caf151c16e1e664e468fc3a01adb` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/block_compact.rs` | `cf0cc607a55bd70850ef488459abda0d2a488b467c90364a1c0b29a6bd0d1638` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/joint_boundary.rs` | `c36bc80c0c9ea81c07861a2cd16e167cdd83d881cd7ec8383d8f90d11dec69d2` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/protocol.rs` | `6256d7d87ed90e47cc7ccc5393946e9b756f6fa4ee614703ffd178ae581f0ed7` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/run.rs` | `f64f3419250e1af80e10ee131fb0eee6df32ef96e5ab82f5355f30bb93debd7a` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/run_fork.rs` | `b4260756b3dde4df57f2b0d39e2c794a46fe5d0578ecbf9aecac95fb2458fa3a` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/run_fork_tests.rs` | `fcc172acce40f3d3e8e78358ef4c029854b7196881ef86fd6a7499cd005e592d` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/run_fork_wire.rs` | `f27a668d5c89a348ece7824ae90591a4878a1d2826a63f98df0b98bd8129f526` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/s24_tests.rs` | `6f97c269d4488aa5baf5035f3f74c9955e43bc941b915053c61c46c50c85a1fd` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/s25_tests.rs` | `bb63a0d2fbb153c8d6cfe8c28d6622eabc1b7777cbf3f1b9dc881a1bf37849d8` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/s33_tests.rs` | `9e15f350fc8ae4c20925837197ec44dffc89d93a0c92a895251c7c83579a83f0` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/shape.rs` | `4108a64ae9817b026804fbc4afb01f642eefad9afe9c169037359763b8cc4317` |
| `ops/zkp-mvp/gpu-metal/hashline/src/private_block/wire/compact.rs` | `f584f5138e0da2cbd13cf2422108abfd44c47f6e83fc32158d0ae8965e2efac3` |
