# ZK60 D102(c) Design Note — Rust Module Map & Code-to-Lean Bridging Method

**Date:** 2026-12-03  
**Author:** Antigravity (source-only design note, base `4d87eaa10` / `8bf74dc39`)  
**Decision:** D102(c) (`docs/zkmatrix-poc/ZK60_DECISIONS.md`)  
**Scope:** Prover and verifier Rust module boundaries, current Lean coverage inventory, code-to-Lean equivalence method comparison, first spike target with kill rule, and scoring against Victor's D102 reuse acceptance test.

---

## 1. Executive Summary

Today's Rust prover/verifier stack (`ops/zkp-mvp/gpu-metal/`, ~139,000 LoC total across `zkp-core`, `wide`, `multiproof`, and `hashline`) and Lean proof tree (`formal/ZK60Formal/`, **797 files, 417,738 LoC**, `leanprover/lean4:v4.34.1`) share an important structural asymmetry:

1. **The reusable cryptographic core is already small and mostly clean.** Across `zkp-core` (`3,910` prod LoC), `wide` (`5,152` prod LoC), and `multiproof` (`733` prod LoC), **9,795 prod LoC** implement field arithmetic, NTT, MLE, Merkle/multiproof, Fiat-Shamir transcripts, generic sumcheck, Ligero PCS, wide row folding, BAT weights, and the B6b tower — with **zero `unsafe`** outside `zkp-core/src/rng.rs` (OS entropy/zeroize).
2. **The existing Lean executable & kernel models are even smaller — ~10,500 LoC (~2.5% of the Lean tree)** — while **~79% (`329,313 LoC` across 562 files)** is profile-specific `HonestShield*` / `Run*` / `Block*` duplication across R13 and W16R2.
3. **Two reusable components remain entangled inside `hashline`:** **LogUp** (inside `protocol.rs` / `argument.rs` / `range16.rs`) and **Masks** (inside `hashline/src/zk.rs` `2,548` prod LoC, `argument.rs::CompactSlotMasks`, and `joint_boundary.rs::PairOwner`), and **NTT** (`zkp-core/src/ntt.rs`, `181` prod LoC) is the one core primitive with **no Lean executable model yet**.
4. **The Rust↔Lean gap is currently bridged only by manual audits plus ~16 differential corpus exporters** (`lean_l*_export_tests.rs`, `j4_census_export.rs`, `j5_tower_export.rs`).

**Recommended Architecture (3-Layer Rust Split + Hybrid Bridge):**
- **Layer 0 (Pure Scalar Reference Core, ~7,400–8,200 prod LoC across 9 modules):** Zero `unsafe`, zero `rayon`, zero GPU, parameterized over narrow `HashOracle` / `Coins` traits. Every component maps 1-to-1 onto D102(a)'s Lean component library and D102(b)'s compiled Lean verifier.
- **Layer 1 (Parallel CPU Kernels & Prover-Only GPU Backends, ~19,000 LoC):** Never passed to a Rust-to-Lean translator. Parallel CPU kernels sit behind `zkp-core::kernel` (`KernelLaunch.lean`, `BatKernel.lean`, `FirstFoldKernel.lean`, `OracleKernel.lean`); GPU backends are prover-only and validated via guarded fixed-coin GPU-vs-CPU byte parity plus algorithmic tiling proofs.
- **Layer 2 (Declarative Profile & Statement Composition):** Thin profile descriptors (`Shape`, `Layout`, `HashDomain`, `ProfileSpec`, `StatementSlots`) mirroring D102(a)'s profile composition.
- **Bridging Method:** Use **D102(b)'s compiled Lean verifier** to eliminate the verifier code-to-Lean gap where it matters most; run a **time-boxed Aeneas (hax fallback) translator spike** on **Spike 1 (`zkp-core/src/field.rs`, `240` prod LoC)** and **Spike 2 (`wide/row_fold/native/bat_kernel.rs::add_eq_slice`, `35` LoC `&mut [Fp2]` recursion)** with a strict kill rule. If the spike passes, mechanically link Layer 0 modules to Lean; if it fails the kill rule, keep D102(b) + hand-written `Exec*` models + automated signature/corpus checks without paying translator debt.

---

## 2. Current Inventory: Rust Crates vs. Existing Lean Models

### 2.1 Rust Core & Protocol Inventory (Exact Line & Dependency Counts)

*Measured on `ops/zkp-mvp/gpu-metal/` (`Prod` = lines before `#[cfg(test)] mod tests`; `rayon` counts `rayon`/`par_*`/`launch_tiles`/`launch_ordered_checks` references).*

| Domain | Current Rust File(s) | Total LoC | Prod LoC | `pub` Fns | `unsafe` | `rayon` | `blake3` | Current Crate |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **1. Field (`Fp`, `Fp2`)** | `zkp-core/src/field.rs` | 367 | 240 | 35 | 0 | 0 | 0 | `zkp-core` |
| **2. NTT** | `zkp-core/src/ntt.rs` | 255 | 181 | 6 | 0 | 1 | 0 | `zkp-core` |
| **3. MLE & Interp** | `zkp-core/src/mle.rs` | 564 | 352 | 14 | 0 | 9 | 0 | `zkp-core` |
| **4. Merkle & Multiproof** | `zkp-core/src/merkle.rs`, `hashtag.rs`, `multiproof/src/{lib,wide,wide/tower,wide/tower/joint,retained}.rs` | 1,201 | 1,022 | 36 | 0 | 6 | 16 | `zkp-core` + `multiproof` |
| **5. Transcript & FS** | `zkp-core/src/transcript.rs`, `hashline/src/private_block/hash_domain.rs` | 1,185 | 1,049 | 44 | 0 | 8 | 16 | `zkp-core` + `hashline` |
| **6. Sumcheck Rounds** | `zkp-core/src/sumcheck.rs` | 525 | 448 | 13 | 0 | 3 | 0 | `zkp-core` |
| **7. Folding & Wide Tower** | `wide/{wide_claim,row_fold,row_fold/{dense,round_kernel,switch,native,native/{source,tower,tower/joint}}}.rs`, `block_compact.rs`, `joint_boundary.rs` | 6,419 | 5,729 | 200 | 0 | 12 | 1 | `wide` + `hashline` |
| **8. BAT Weights** | `wide/row_fold/native/{bat,bat_kernel}.rs` | 551 | 385 | 15 | 0 | 4 | 0 | `wide` |
| **9. LogUp** *(entangled)* | `private_block/{protocol.rs (helpers), argument.rs (slots), range16.rs}` | ~1,300* | ~900* | ~15* | 0 | ~8* | 0 | `hashline` |
| **10. Masks** *(entangled)* | `hashline/src/zk.rs`, `argument.rs::CompactSlotMasks`, `joint_boundary.rs::PairOwner` | 5,409+ | 2,548+ | 51+ | 0 | 34 | 5 | `hashline` |
| **Legacy PCS & RNG** | `zkp-core/src/{pcs,rng,tables,kernel}.rs`, `hashline/src/{pcs,pcs_compact}.rs` | 4,568 | 3,800 | 99 | 10 | 47 | 22 | `zkp-core` + `hashline` |
| **GPU Backends** *(Layer 1)* | `hashline/src/gpu/{mod,metal,cuda,metal_first_fold,metal_wide,metal_wide_commit}.rs` | 18,454 | ~16,200 | — | heavy | — | — | `hashline` |
| **Profile / Statement Wiring** *(Layer 2)* | `private_block/{protocol,argument,argument_accuracy,run,run_fork,run_fork_wire,wire,boundary,shape,layout,witness*,trained_block,token_io/*}.rs` | ~68,000 | ~64,000 | — | 3 | heavy | 2 | `hashline` |

*\*LogUp is currently split inline across `protocol.rs` (e.g. `logup_sum_claim` at `:173` and helper builders around `:4200–4330`), `argument.rs` (LogUp slot definitions), and `range16.rs` (`496` LoC).*

### 2.2 Existing Lean Model & Corpus Coverage by Component

*Measured on `formal/ZK60Formal/` (`797` files, `417,738` LoC, `leanprover/lean4:v4.34.1`).*

| Component | Existing Lean `Exec` / Kernel Model | Existing Lean Soundness / ZK Model | Existing Rust↔Lean Corpus | Gap Today |
|---|---|---|---|---|
| **1. Field** | `ExecField.lean` (671 LoC) | `Goldilocks.lean` (68), `CircuitField.lean` | `L5Check.lean` | **None in model**; only Rust-to-Lean mechanical link missing |
| **2. NTT** | **NONE** (`OracleKernel.lean` treats `ntt.forward` abstractly) | Codeword/RS specs only | Indirect via tower corpora | **Missing `ExecNtt.lean`** + Cooley-Tukey / bit-reversed equivalence |
| **3. MLE & Interp** | `ExecMle.lean` (688), `ExecMleSplit.lean` (336) | `SoundMultilinear.lean` | `L6` corpus | **None in model**; mechanical link missing |
| **4. Merkle & Multiproof** | `ExecMerkle.lean` (271), `B6bTowerMerkle.lean` (561) | `SoundMerkle.lean` (288), `HidingMerkle.lean` (741) | `L5` + `J5CorpusCheck.lean` (558) | Multiproof deduplication (`multiproof/src/lib.rs`) needs unified `ExecMultiproof.lean` |
| **5. Transcript & FS** | `ExecBlake3.lean` (197), `ExecTranscript.lean` (385) | `FSChain.lean` (583), `FSPath.lean` (381), `FSTree*.lean` (1,333) | `L5` BLAKE3 35-vector check | **None in model**; mechanical link missing |
| **6. Sumcheck** | `ExecSumcheck.lean` (480), `ExecSumcheckFS.lean` | `SoundSumcheck.lean` (394), `FSSumcheck.lean` (238), `HidingSumcheck*.lean` | `L6` corpus | **Verifier complete**; prover round-poly folding not yet in `Exec` |
| **7. Folding & Wide Tower** | `FirstFoldKernel.lean` (1,020), `OracleKernel.lean` (586), `B6bTowerExec.lean` (785), `B6bFirstExec.lean` (290) | `B6bTowerSound.lean` (1,132), `B6bFirstSound.lean` (290), `B6bTowerHiding.lean` (876) | `J5CorpusCheck.lean` (`j5_tower_export.rs`, 487 LoC) | First-rung M4/M5 in progress (`hFirst`); mechanical link missing |
| **8. BAT Weights** | `BatKernel.lean` (815) + `KernelLaunch.lean` (254) | Used inside `B6bTowerSound.lean` | `J5CorpusCheck.lean` | Needs 5-line update for Target 1b (`scale - scale*x`); mechanical link missing |
| **9. LogUp** | **NONE** (no standalone `ExecLogUp.lean`) | `SoundLogUp.lean` (292), `SoundLogUpBlock.lean` (357), `FSLogUp.lean` (285) | Block-level export checks (`lean_l*_export_tests.rs`) | Entangled in Rust `protocol.rs`/`argument.rs`; needs clean Rust extraction + `ExecLogUp.lean` |
| **10. Masks** | **NONE** (no standalone `ExecMask.lean`) | `JMask.lean` (399), `HidingMOpening.lean` (767), `CircuitMasked.lean` | `J4CorpusCheck.lean` (`j4_census_export.rs`, 425 LoC) | Entangled in `zk.rs` + `argument.rs` + `joint_boundary.rs`; needs extraction + `ExecMask.lean` |

**Key structural observation:** Across `formal/ZK60Formal/`, **18 core `Exec*`/kernel files total ~8,950 LoC** and already cover almost the entire mathematical core of R13, W16R2, J, and J31. The explosion to 417,738 LoC happened *above* these components, because profiles lacked a shared composable module interface.

---

## 3. Target 3-Layer Rust Module Architecture & Clean Interfaces

To support **both** mechanical Rust-to-Lean bridging and **Victor's D102 reuse goal** (reusing all components across new geometries, protocol variants, and model statements), the prover and verifier crates should split cleanly into three layers with strictly downward dependencies (`Layer 2 → Layer 1 → Layer 0`).

### 3.1 Layer 0 — Pure Scalar Reference Core (Translatable & Verifiable)

**Hard invariants for every Layer 0 module:**
- `#![forbid(unsafe_code)]`, zero `rayon`, zero threads, zero GPU dependencies, zero filesystem/clock/OS calls.
- All hashing and randomness enter through two tiny traits (`HashOracle`, `CoinStream`), so BLAKE3 SIMD and OS CSPRNG stay outside the pure algebraic core (matching `ExecTranscript.lean`'s quantification over every hash function `H`).
- Every verifier function is a pure deterministic `fn(...) -> Result<Output, VerifyError>` with explicit canonicality and bounds checks.

| Module (Crate / Path) | Extracted From | Target Prod LoC | Public Interface (Trait / Key Functions) | Mirrors Lean Component (D102a/b) |
|---|---|---:|---|---|
| **`zkp_core::field`** | `zkp-core/src/field.rs` (as-is) | 240 | `Fp`, `Fp2`: `new`, `add`, `sub`, `neg`, `mul`, `reduce128`, `pow`, `inv`, `to_bytes`, `from_bytes_canonical` | `ExecField.lean` |
| **`zkp_core::ntt::scalar`** | Split out of `zkp-core/src/ntt.rs` | ~140 | `NttTables::new`, `forward_scalar`, `inverse_scalar`, `forward_bit_reversed_scalar` | *New* `ExecNtt.lean` |
| **`zkp_core::mle::scalar`** | Split out of `zkp-core/src/mle.rs` | ~220 | `interpolate_eval`, `eq_point`, `eq_table`, `eq_table_msb`, `eval_mle_ext_scalar`, `eval_mle_base_scalar` | `ExecMle.lean` |
| **`zkp_core::merkle::scalar`** + **`multiproof`** | `merkle.rs` + `hashtag.rs` + `multiproof/src/` | ~950 | `trait HashOracle { fn hash(&self, key: Option<&[u8;32]>, msg: &[u8]) -> [u8;32]; }`; `hash_column`, `salt_leaf`, `hash_pair`, `verify_path`, `Multiproof::verify_with` | `ExecMerkle.lean`, `B6bTowerMerkle.lean` |
| **`zkp_core::transcript::scalar`** | `transcript.rs` (serial path) + `HashDomain` trait | ~280 | `Transcript<H: HashOracle>`: `new_tagged`, `absorb`, `absorb_fp`, `absorb_fp2`, `squeeze_bytes`, `challenge_fp`, `challenge_fp2`, `challenge_indices` | `ExecTranscript.lean`, `FSChain.lean` |
| **`zkp_core::sumcheck::scalar`** | `sumcheck.rs` (verifier + scalar round) | ~320 | `verify_rounds`, `masked_terminal`, `fold_eval_table_scalar` | `ExecSumcheck.lean` |
| **`wide::bat::scalar`** | Split out of `wide/row_fold/native/{bat,bat_kernel}.rs` | ~260 | `add_eq_slice`, `add_terms_scalar`, `generator_message_scalar`, `batch_next_scalar` | `BatKernel.lean` |
| **`wide::folding::scalar`** | `wide/{wide_claim,row_fold,native/{source,tower,tower/joint}}.rs` (scalar/verify core) | ~2,600 | `trait WideRowEncoder`, `trait WideOracleCommitter`, `trait RowFoldBackend`; `Tower::verify_attached`, `JointTower::verify`, `WideLayout::pack` | `B6bTowerExec.lean`, `B6bFirstExec.lean`, `FirstFoldKernel.lean` |
| **`zkp_logup`** *(new crate/mod)* | Extracted from `protocol.rs`, `argument.rs`, `range16.rs` | ~700 | `LookupDomain`, `count_multiplicities`, `build_helpers`, `logup_sum_claim`, `verify_logup_balance` | `SoundLogUp.lean` + *new* `ExecLogUp.lean` |
| **`zkp_masks`** *(new crate/mod)* | Extracted from `hashline/src/zk.rs`, `argument.rs::CompactSlotMasks`, `joint_boundary.rs::PairOwner` | ~1,100 | `trait MaskScheme`: `RowMaskScheme` (W16R2 `mask_commit`/`mask_open`), `CompactSlotMaskScheme` (`/2` `CompactSlotMasks`), `JointPairMaskScheme` (`PairOwner`); `consume_once`, `check_non_degenerate_e`, `mask_claim_terms` | `JMask.lean`, `HidingMOpening.lean` + *new* `ExecMask.lean` |
| **Total Layer 0** | **10 pure modules (9 domains + MLE)** | **~6,810** | **All pure, `0 unsafe`, `0 rayon`, `0 GPU`** | **~10k existing + ~3k new Lean** |

### 3.2 Layer 1 — Parallel CPU Kernels & Prover-Only GPU Backends

Layer 1 implements Layer 0's narrow backend traits (`WideRowEncoder`, `WideOracleCommitter`, `RowFoldBackend`, `pcs::Backend`, `HashOracle` with `blake3::Hasher`) and parallel wrappers:
- **Parallel CPU tiling (`zkp-core/src/kernel.rs` + tiled bodies in `ntt.rs`, `mle.rs`, `transcript.rs`, `wide/row_fold/native/*.rs`, `~1,800` prod LoC):** All parallelism flows through `launch_tiles`, `launch_try_tiles`, and `launch_ordered_checks`. Equivalence to Layer 0 scalar code is proved once per algorithmic kernel in Lean (`KernelLaunch.lean`, `BatKernel.lean`, `FirstFoldKernel.lean`, `OracleKernel.lean`) and checked by 1-worker vs N-worker differential tests.
- **GPU backends (`hashline/src/gpu/{metal,cuda,metal_first_fold,metal_wide,metal_wide_commit}.rs`, `~16,200` prod LoC):** Strictly **prover-only** (never invoked by any verifier!). Soundness does not trust GPU code at all; completeness/ZK/byte-parity are protected by (a) fixed-coin GPU-vs-CPU byte-equality gates across all profiles, and (b) Lean algorithmic equivalence proofs for non-trivial GPU shortcuts (exact precedent: `FirstFoldKernel.lean:38-42` proving the Metal 2-round deferred-zero shortcut `metalR1Mat_eq_twoSeqFolds`).

### 3.3 Layer 2 — Declarative Profile & Statement Composition

Everything above Layer 0/1 in `hashline/src/private_block/` becomes a thin profile assembly:
- **Profile specification (`ProfileSpec`):** selects (1) geometry (`Shape`, `Layout`), (2) hash domain keys (`HashTag`), (3) commitment/opening scheme (`LegacyLigero` vs `CompactTower` vs future PCS), (4) mask scheme (`RowMask` vs `CompactSlotMask` + `JointPairMask`), and (5) statement circuit slots (`StageIn`, `Block23Slots`, `StageOut`, or future `Embedding`/`LmHead`).
- **Stream/runtime orchestration (`run_fork.rs`, `trained_block.rs`):** scheduling only (D101 Target 2 `ForkSlotPool`, `Turn::with_width`); provably byte-neutral because every block carries its own independent Layer 0 transcript and coins.

---

## 4. Code-to-Lean Equivalence Methods: Comparison & Cost by Count

Three candidate methods exist for bridging Rust modules to Lean specifications:

| Dimension | Method A: Rust→Lean Translator (`Aeneas` / Charon, or `hax`) | Method B: Differential / Agreement Corpora (current `lean_l*` / `J4` / `J5`) | Method C: Hand-Written `Exec*` Models + Compiled Lean Verifier (D102b) |
|---|---|---|---|
| **Guarantee strength** | **Universal (`∀ x`)** machine-checked proof that extracted Rust MIR equals Lean spec | **Pointwise only** (specific test cases; misses rare `x=0`, `x=p-1`, `d=0`, overflow, or non-canonical bugs) | **Zero gap on verifier** wherever D102(b) compiled Lean verifier runs; manual reading gap remains for Rust prover / Rust verifier |
| **Rust subset supported** | Layer 0 pure scalar Rust only (`0 unsafe`, `0 rayon`, no raw ptrs/SIMD/FFI). `Aeneas`: strict borrow/aliasing discipline (no nested `&mut` loops without clean refactoring). `hax`: broader Rust/iterator support via monadic extraction, heavier proof terms. | **Everything**, including `rayon`, `blake3` SIMD, Metal/CUDA GPU, and wire I/O | N/A for Rust; Lean `Exec*` compiles natively on `leanprover/lean4:v4.34.1` |
| **Toolchain risk (`v4.34.1`)** | **High:** Both Aeneas and hax pin their own Lean 4 prelude versions (`aeneas-lean` / `hax-lib`), which typically lag upstream `v4.34.1`. Requires either an isolated `formal-bridge/` Lake workspace pinned to the translator's Lean version + audited spec boundary, or waiting/patching prelude. | **Zero** | **Zero** (already running on `v4.34.1`) |
| **Maintenance cost on Rust edits** (e.g., D101 Target 1b's 6-line `bat_kernel.rs` edit) | Re-run extractor + update 1 algebraic lemma (~15–60 min for clean Layer 0 edit; can break sharply if edit introduces unsupported Rust idioms) | Re-run corpus test (~1 min); does **not** catch missed edge cases | Zero for pure prover optimizations (verifier unchanged); manual audit required if verifier changes |
| **Initial setup cost** | ~1–2 weeks (toolchain pin, bridge workspace, first module `field.rs`) | Already built (~4.5k LoC Rust exporters + ~5.1k LoC Lean checkers) | Already built (~9k LoC `Exec*` + kernel models); D102(b) compiles them |
| **Per-module proof cost (by count)** | **~1.5–2.5× Rust prod LoC** in refinement proofs against existing `Exec*`/math specs -> **~10k–16k LoC** for all ~6.8k prod LoC of Layer 0 | ~200–400 LoC exporter + ~200–500 LoC Lean checker per module | ~1.5–2.0× Rust prod LoC for missing `Exec*` (`ExecNtt`, `ExecLogUp`, `ExecMask`, `ExecMultiproof`: **~3,000–4,000 new LoC**) |

### Why Neither Pure Translation Nor Pure Corpora Alone Works
1. **Pure translation fails on Layer 1 & Layer 2:** `hashline/src/gpu/*.rs` (`18.5k` LoC Metal/CUDA), `rayon` thread pools, `blake3` SIMD, and OS entropy (`rng.rs`) cannot be translated by Aeneas or hax. Attempting to translate `hashline` monolithically is a non-starter.
2. **Pure corpora fail on Layer 0 soundness/ZK edge cases:** Corpora did not catch `sumcheck::verify` panicking on `degree == 0` (finding L6-1) or non-canonical word acceptance (finding L5-2) — *manual Lean `Exec*` modeling caught both!*
3. **D102(b) changes the economics of the verifier gap:** Wherever the **compiled Lean verifier** is run, soundness rests directly on the Lean code whose theorems are proved (TCB = Lean kernel + Lean compiler/runtime + BLAKE3). The code-to-Lean gap that still **requires** Rust-side bridging is therefore:
   - **Prover ZK & honest-prover refusal/completeness** (masks, LogUp, sumcheck, folding, transcript absorption order in Rust), and
   - **Rust verifier parity** (wherever the Rust verifier runs alongside or faster than the compiled Lean verifier).

---

## 5. Recommendation & Phased Migration Plan

Adopt a **Hybrid 3-Layer Bridge**:

1. **Verifier Trust Anchor (D102b + D102a):** Build the compiled Lean verifier directly from D102(a)'s reusable components (`ExecField`, `ExecMle`, `ExecMerkle`, `ExecTranscript`, `ExecSumcheck`, `B6bTowerExec`, plus new `ExecNtt`, `ExecLogUp`, `ExecMask`, `ExecMultiproof`).
2. **Layer 0 Mechanical Bridge (Gated by Spike 1 + Spike 2 below):** Extract pure scalar Rust cores in Layer 0 (`~6.8k` prod LoC) and bridge them to Lean via **Aeneas** (primary, cleaner pure-functional Lean output) with **hax** as fallback — *strictly gated by the Spike Kill Rule in §6*. If the spike passes, every Layer 0 module gets a machine-checked `extracted_rust_fn = exec_spec_fn` theorem; if the spike trips the kill rule, Layer 0 still pays off via clean module boundaries + hand-written `Exec*` models + automated AST/corpus checks.
3. **Layer 1 Algorithmic & Differential Bridge:** Keep parallel CPU tiling proved once in `KernelLaunch.lean`-style modules (`BatKernel`, `FirstFoldKernel`, `OracleKernel`, plus a new `NttKernel.lean` for `forward_bit_reversed_rows_parallel`), and keep Metal/CUDA prover backends under fixed-coin GPU-vs-CPU byte-parity + refusal gates.

### Phased Migration Order (Zero Broken Theorems, All 1,088 Tests Green at Every Step)

| Phase | Scope | Files Touched / Added | Est. Rust LoC | Est. New Lean LoC | Proofs Reused vs. New |
|---|---|---|---:|---:|---|
| **P0 — Translator Spike** | Spike 1 (`zkp-core/src/field.rs`) + Spike 2 (`bat_kernel::add_eq_slice`) | 0 prod edits (read-only spike in isolated `formal-bridge/` workspace) | 0 | ~450–700 | Reuses 100% of `ExecField.lean` (671) & `BatKernel.lean` (815); ~500 new refinement LoC |
| **P1 — Pure Scalar Seams in Existing Crates** | Split scalar vs. parallel in `ntt.rs`, `mle.rs`, `transcript.rs`, `sumcheck.rs`, `bat_kernel.rs`; add `ExecNtt.lean` + `NttKernel.lean` | 5 Rust files + 2 Lean files | ~300 refactor (0 net) | ~900–1,200 | Reuses `ExecField`, `ExecMle`, `ExecTranscript`, `ExecSumcheck`, `BatKernel` (~3,039 LoC reused) |
| **P2 — Extract `zkp-logup` & `zkp-masks`** | Lift LogUp helpers/claims out of `protocol.rs`/`argument.rs`/`range16.rs`; lift `RowMask`/`CompactSlotMask`/`PairOwner` out of `zk.rs`/`argument.rs`/`joint_boundary.rs`; add `ExecLogUp.lean` & `ExecMask.lean` | 2 new Rust modules + 5 callers + 2 Lean files | ~1,800 moved (byte-neutral) | ~1,400–1,800 | Reuses `SoundLogUp*` (649), `FSLogUp` (285), `JMask` (399), `HidingMOpening` (767) (~2,100 LoC reused) |
| **P3 — Layer 0 Bridge Rollout** *(conditional on P0 PASS)* | Mechanically bridge remaining Layer 0 modules (`ntt`, `mle`, `merkle`/`multiproof`, `transcript`, `sumcheck`, `bat`, `logup`, `masks`, `folding` verify core) | `formal-bridge/` only | ~100–200 (idiom cleanups, 0 perf loss) | ~9,000–13,000 | Reuses 100% of D102(a) soundness/ZK theorems (~20k+ LoC); bridge proves `extracted = Exec*` only |
| **P4 — Layer 2 Profile Trait** | Introduce declarative `ProfileSpec` tying Layer 0 modules to `private_block` profiles (R13, W16R2, J, J31) | `private_block/{protocol,run_fork,shape}.rs` | ~800 refactor | ~500 per profile | Eliminates per-profile `HonestShield*` duplication on all future profiles |

---

## 6. First Spike Target & Explicit Kill Rule

### Spike 1 — `ops/zkp-mvp/gpu-metal/zkp-core/src/field.rs` (Toolchain & Arithmetic Viability)
- **Exact size:** `240` prod LoC, `35` functions (`Fp` + `Fp2`), `0 unsafe`, `0 rayon`, `0 blake3`, `0` external crate dependencies.
- **Why first:** Every single target specification and theorem (`reduce128_toNat`, `toGF_add/sub/neg/mul/pow/inv`, `toK_add/sub/neg/mul/inv`, `Fp2.fromBytes_toBytes`) **already exists and is proved** in `formal/ZK60Formal/ExecField.lean` (`671` LoC). This isolates translator setup, `u128` Goldilocks reduction extraction, and `v4.34.1` interop with zero protocol noise.
- **Acceptance test:** Translate `field.rs` unmodified (or with pure annotations only, zero runtime diff) via **Aeneas** (Charon → Lean 4; **hax** fallback if Charon rejects `u128` widening or `overflowing_add`/`overflowing_sub`), prove `∀ a b, extracted.op a b = ExecField.op a b` for all 35 `Fp`/`Fp2` operations with zero `sorry` and standard axioms only.

### Spike 2 — `ops/zkp-mvp/gpu-metal/wide/row_fold/native/bat_kernel.rs::add_eq_slice` (Mutable Slice Recursion Viability)
- **Exact size:** `35` prod LoC (including Sol's Target 1b sibling-subtraction `scale - scale * x` optimization), `0 unsafe`, `0 rayon`, recursive `&mut [Fp2]` with `split_at_mut`.
- **Why second:** `field.rs` has no mutable slices; `add_eq_slice` is the smallest real function using the exact `&mut [T]` + `split_at_mut` recursion pattern shared by `ntt.rs`, `mle.rs`, `sumcheck.rs`, and `wide/row_fold.rs`, and its mathematical equivalence theorem (`eqSliceContrib_eq_map`) **already exists** in `formal/ZK60Formal/BatKernel.lean` (`815` LoC).
- **Acceptance test:** Extract `add_eq_slice` with Aeneas (or hax) and prove exact equivalence to `BatKernel.eqSliceContrib` (and thus `eqWeight`) for all canonical `dst`, `skip`, `span`, `point`, `scale`, **including** re-discharging the proof across the Target 1b diff (`scale.mul(ONE - x)` vs `scale.sub(scale.mul(x))`).

### Explicit Kill Rule for Mechanical Translation (Any One Kills P3)
Kill the Rust-to-Lean translator path (and commit to **D102(b) compiled Lean verifier + Layer 0 modularization + hand-written `Exec*` models + corpus/AST drift checks**) if:
1. **Production code harm:** Extracting `field.rs` + `add_eq_slice` requires rewriting hot-path arithmetic/loops in a way that degrades D101 serial J/J31 wall time by **`> 1%`** (or breaks byte-for-byte parity).
2. **Toolchain deadlock:** Neither Aeneas nor hax can either run on `v4.34.1` OR cleanly export a verified boundary compatible with `formal/ZK60Formal/` without maintaining a forked compiler/prelude > 500 LoC.
3. **Proof/maintenance blowup:** Refinement proof size exceeds **`5×` the Rust prod LoC** (`> 1,200` LoC for `field.rs` or `> 200` LoC for `add_eq_slice`), OR re-discharging `add_eq_slice` after a Target 1b-sized algebraic refactor (`+7/-5` LoC) takes **`> 1` hour** or requires manual restructuring of extracted MIR.

---

## 7. Scoring Against Victor's D102 Reuse Acceptance Test

Victor's acceptance test (`D102`, 2026-12-03): *"the Lean is organized so that largely all of it is reused for any new ZKP; a new ZKP should add only its composition, its parameters and any genuinely new component."* Below is the exact reuse score of the 3-Layer Rust Module Map + Bridge (aligned with D102a/b) across all three benchmark ZKP scenarios:

| New ZKP Scenario | Layer 0 Modules Reused (of 10) | Rust Code Reused vs. New | Lean Bridge & Component Proofs Reused vs. New | Reuse Score |
|---|---|---|---|---|
| **1. New Geometry** (e.g., 8B J31 vs. 3B J: 32 blocks, wider rows, `T=128`) | **10 / 10** (`100%`) | Reused: `~6,810` prod LoC Layer 0 + all Layer 1 kernels. New: `~150–300` LoC (`Shape`/`Layout`/`TowerParams` constants) | Reused: **100%** of Layer 0 bridges + D102(a) component theorems. New: `~150–250` LoC parameter instantiation + `decide` checks | **~97% reused** (parameters + composition only) |
| **2. Swapped Component** (e.g., D95 Candidate A or new folding / PCS / mask scheme) | **9 / 10** (`90%`; only the 1 swapped module is new) | Reused: `~5,600–6,000` prod LoC (9 modules). New: `~600–1,200` LoC implementing the existing trait (`WideFoldBackend` or `MaskScheme`) + `~50` LoC `ProfileSpec` wiring | Reused: **9/10** module bridges + soundness/ZK theorems. New: 1 new component proof + 1 bridge (`~1.5–2.5×` new Rust LoC) + `~100` LoC composition swap | **~85–90% reused** (1 new component + wiring) |
| **3. New Model or Statement** (e.g., 8B next-token with embedding + LM head vs. 3B classifier) | **10 / 10** (`100%` of crypto & opening core) | Reused: `~6,810` prod LoC Layer 0 + all GPU/CPU opening & sumcheck kernels. New: `~1,500–2,500` LoC Layer 2 statement/slot definitions (`embedding`, `lm_head`, witness builders) | Reused: **100%** of crypto/FS/opening/sumcheck/LogUp/mask bridges & theorems. New: Layer 2 statement arithmetic & slot-to-circuit proof (`~2,000–3,500` LoC) plugged into shared sumcheck + LogUp + tower composition | **100% of crypto & bridge reused** (only genuinely new statement arithmetic added) |

---

## 8. Immediate Next Actions (Upon Coordinator Approval)

1. **Keep D101 Target 2 (`60433c55c`) and Target 1b (`3a36c9a3b`) unaffected:** Zero Rust edits until D101 closes.
2. **Coordinate interfaces with D102(a) (Lean component library) and D102(b) (compiled Lean verifier):** Align the 10 Layer 0 module interfaces in §3.1 with the type classes of D102(a) and the verifier entry points of D102(b) so one specification serves all three tracks.
3. **Run P0 (Spike 1 `field.rs` + Spike 2 `bat_kernel::add_eq_slice`)** in an isolated scratch workspace (`formal-bridge/`, zero edits to `formal/` or `ops/zkp-mvp/`), governed by the §6 kill rule, and report exact extraction logs, proof line counts, and `v4.34.1` interop verdict before starting P1/P2.
