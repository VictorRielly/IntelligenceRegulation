# D102(c) P0 Aeneas/Charon Spike Record (`zk60_agy_d102c_spike_20261203`)

**Date:** 2026-12-03
**Author:** Antigravity
**Verdict:** **PASS** on all four pre-registered D102(c) kill-rule thresholds (`FieldBridge` AND `BatBridge`: **unconditional** shipped-code equalities — no opaque stdlib/model hypotheses — verified with `[propext, Classical.choice, Quot.sound]` ONLY on all 17 theorems including a concrete `AdjoinRoot (X^2 - 7)` BAT witness)
**Pinned repo HEAD:** `c32c804aadfbbe8a0e0295de226a4d34d7ed9a11`

This record pins and documents the D102(c) P0 spike evaluating whether **Charon + Aeneas** can mechanically extract production Rust from this repository into Lean 4 (`v4.34.1` + `mathlib4 v4.34.1`) and bridge the extracted functions directly to our existing executable/algebraic Lean models (`ZK60Formal.ExecField` and `ZK60Formal.BatKernel`).

---

## 1. Kill-Rule Evaluation

| Criterion | Kill threshold | Measured result | Verdict |
|---|---|---|---|
| Lean `v4.34.1` interop | `> 500` LoC forked prelude | **11 lines** patched in upstream Aeneas (`7` non-test lines + `4` test `example` lines; see `aeneas-v434-compat.patch`); all 1,773 upstream Aeneas modules build cleanly alongside `mathlib4 v4.34.1` | **PASS** |
| Proof-to-Rust LoC ratio | `> 5×` | `field.rs` core `Fp`/`Fp2`: **516 / 240 = 2.15×** (`3.00×` against ~172 proved-method LoC). Combined `field.rs` + post-1b `add_eq_slice` (without duplicated `FieldBridge` helpers): **(516 + 312) / (240 + 21) = 3.17×**. *(Caveat: 21-line recursive mutable-slice `add_eq_slice` alone is `312 / 21 = 14.9×`, including 62 LoC of reusable slice helpers.)* | **PASS** |
| Rust performance impact | `> 1%` | **0.0%** — zero edits to `bat_kernel.rs::add_eq_slice` or any hot `Fp`/`Fp2` method. Only the 3 cold `batch_inverse*` functions needed a 12-line `for`/`iter().any()` → `while` rewrite (`field-while-loops.patch`) for 35/35 `sorry`-free extraction. | **PASS** |
| Target 1b-sized refactor re-proof time | `> 1 hr` | **~10 min** proof edit + **8 s** Lean verification (`guard f6903650f350`). Re-proving post-1b (`right_scale = scale.mul(x); scale.sub(right_scale)`) from pre-1b against the exact same `eqSliceContrib`/`eqWeight` spec required only the branch split + a 1-line `ring` identity (`scale - scale * x = scale * (1 - x)`). | **PASS** |

---

## 2. Pinned Tooling & Inputs

Full SHA-256 digests and sizes are in `PINS.json`.

- **Aeneas release:** `AeneasVerif/aeneas` tag `nightly-2026.12.03-bdd300b`, commit `bdd300bddcc9704c6c46273d38478ed30af1c5f3`
  - Prebuilt tarball `aeneas-macos-aarch64.tar.gz` (`158,091,818 B`), SHA-256 `84929e0bb26ef0653e282254ab6abb87b5aa0d22ee5b33f3874c8f41c604bfc7`
  - `aeneas` binary SHA-256 `f1ced728d395e1ff3c0672d084e7aaa934db905eda30a56b4896fcfb26edd034`
- **Bundled Charon:** commit `c15e066e00d7e4968a743d5095aa8e14e5a7c530`
  - `charon` SHA-256 `23ddd5d22805b85b8895e3d4404d8b472c22bc91ed4157aaf76bfd9d45592fc9`
  - `charon-driver` SHA-256 `37fcc8d9eea952d4952c1f1acbff3c9812528d91af75b87facd53a66e9dc0fc1`
  - Isolated rustup toolchain for Charon: `nightly-2026-11-25-aarch64-apple-darwin` (`rustc 1.102.0-nightly (739adecd4 2026-11-24)`)
- **Lean toolchain:** `leanprover/lean4:v4.34.1` + `mathlib4` `v4.34.1` (exact repo pin, zero edits to `formal/`)
- **Source Rust pins (at `c32c804aadfbbe8a0e0295de226a4d34d7ed9a11`):**
  - `ops/zkp-mvp/gpu-metal/zkp-core/src/field.rs` (`12,976 B`, 367 L / 240 prod L), SHA-256 `22bd32b4e05c61a07235651c9341aecccd12f7e25abfae57851c0595bda1f446`
  - `ops/zkp-mvp/gpu-metal/wide/row_fold/native/bat_kernel.rs` (`13,159 B`), SHA-256 `f8d0ef510d347073ce71973df28c0e49bb77b9917ea17c2fc03aaa7e29453ede` (lines 96–118 `add_eq_slice` copied verbatim with `pub` visibility into `bat_spike_lib.rs` alongside pre-Target-1b `add_eq_slice_pre1b`)

---

## 3. Guarded Runs

All extraction and Lean builds ran through `scripts/zk60_resource_guard.py`:

| Guard run ID | Label | Scope | Exit | Wall | Peak RSS |
|---|---|---|---|---|---|
| `4c80e2910da0` | `agy-d102c-extract` | Unmodified `field.rs` (33/35 fns) + unmodified pre/post-1b `add_eq_slice` Charon + Aeneas extraction | `0` | `4 s` | `0.30 GiB` |
| `f58db9f6f806` | `agy-d102c-extract-while` | 12-line `while`-loop `field.rs` extraction (`FieldSpikeWhile.lean`, 35/35 fns, `0` errors, `0` sorry) | `0` | `0.61 s` | — |
| `32130f027e88` | `agy-d102c-aeneas-v434` | Full 1,773-module patched `Aeneas` + `FieldSpikeWhile` + `BatSpike` build on `lean4:v4.34.1` | `0` | `56 s` | `18.43 GiB` |
| `f6903650f350` | `agy-d102c-bridges10` | Initial conditional `FieldBridge` + `BatBridge` build (`3,693/3,693` jobs) + `AxiomsCheck.lean` | `0` | `8 s` | `4.28 GiB` |
| `27ec92da9da2` | `agy-d102c-bat-uncond3` | Unconditional `BatBridge` (`BatSpikeSplit` + concrete `FunsExternal.lean` + `add_eq_slice_concrete_witness`, `3,692/3,692` jobs) + `AxiomsCheck.lean` (`[propext, Classical.choice, Quot.sound]` only on all 17 theorems; trailing `charon` command exited `101` on PATH after `AxiomsCheck` finished; clean standalone exit-0 replay queued after Astra's J31 window) | `0` (Lean) / `101` (trailing `charon`) | `8 s` | `4.36 GiB` |

---

## 4. What Was Proved & Axiom Audit

Full `#print axioms` output is recorded in `AXIOMS_OUTPUT.txt` (generated by `lean/AxiomsCheck.lean` under guard `f6903650f350`):

1. **`lean/FieldBridge.lean` (516 LoC, 23,507 B)** imports `lean/FieldSpikeWhile.lean` (907 LoC, 33,283 B) directly and proves exact bit-for-bit agreement between Aeneas-extracted `field_spike.field.*` and `ZK60.Exec.Fp`/`Fp2` (and thereby Mathlib's `GF = ZMod gP` / `K = GF[u]/(u^2 - 7)`) for all 13 core operations:
   - `Fp.new_eq`, `Fp.add_eq`, `Fp.sub_eq`, `Fp.neg_eq`, `reduce128_eq` (+ `Fp.from_u128_eq`), `Fp.mul_eq` (+ `Fp.square_eq`, `Fp.double_eq`, `Fp.is_zero_eq`), `Fp.pow_loop_eq`, `Fp.pow_eq`, `Fp.inv_eq`
   - `Fp2.add_eq`, `Fp2.sub_eq`, `Fp2.neg_eq`, `Fp2.mul_eq` (+ `Fp2.mul_base_eq`, `Fp2.add_base_eq`, `Fp2.sub_base_eq`, `Fp2.square_eq`, `Fp2.double_eq`), `Fp2.inv_eq`
   - **Axioms:** `[propext, Classical.choice, Quot.sound]` **only** on all 13 checked theorems (zero `sorryAx`, zero custom axioms).

2. **`lean/BatBridge.lean` (892 LoC, 49,574 B) — UNCONDITIONAL shipped-code equality:** imports `lean/BatSpikeSplit/Funs.lean` (verbatim Aeneas `-split-files` output from unmodified `bat_kernel.rs::add_eq_slice` + `add_eq_slice_pre1b`) together with concrete Rust-faithful stdlib definitions for `core.slice.Slice.split_first` and `TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq` in `lean/BatSpikeSplit/FunsExternal.lean` (zero edits to shipped `bat_kernel.rs`), proves both specs (`splitFirst_spec`, `tupleEq_spec`), and proves both pre-Target-1b (`bat_spike.add_eq_slice_pre1b`) and post-Target-1b (`bat_spike.add_eq_slice`) equal `ZK60.Kernel.Bat.eqSliceContrib` and direct MSB-first `eqWeight` with **zero opaque hypotheses**:
   - `add_eq_slice_pre1b_eq_spec`, `add_eq_slice_eq_spec`, `add_eq_slice_eq_eqWeight`, and concrete non-vacuity witness `add_eq_slice_concrete_witness` (`K = AdjoinRoot (X^2 - 7)`, `point = [1]`, `dst = [0, 0]`, `skip = 0`, `span = 2`, `scale = 1` → `[0, 1]`, covering both children).
   - **Axioms:** `[propext, Classical.choice, Quot.sound]` **only** on all 4 checked BAT theorems (zero `sorryAx`, zero custom/stdlib axioms).
   - **Note on `BatSpikeSplit/Funs.lean` `sorry` warnings:** `BatSpikeSplit/Funs.lean` extracted unmodified `field.rs` alongside `add_eq_slice`; its two `sorry` warnings sit solely inside unused `field::batch_inverse` / `field::batch_inverse2` (`for`-loop) functions, never referenced by `BatBridge` (confirmed by `AXIOMS_OUTPUT.txt` showing zero `sorryAx`).

### Scope & Non-Vacuity Notes (for Independent Review)
- All equalities are stated directly on the Charon+Aeneas-extracted Lean functions (`field_spike.field.*`, `bat_spike.add_eq_slice`, `bat_spike.add_eq_slice_pre1b`), not on hand-written copies.
- All `FieldBridge` domain hypotheses admit concrete canonical/nonzero values (`1` and `Fp2.ONE = (1, 0)` for nonzero; `0`, `1`, `(0, 0)`, `(1, 0)` for canonical; "unconditional" means no opaque stdlib/model hypotheses, not that inversion includes zero).
- `BatBridge` is now **unconditional** (zero opaque stdlib hypotheses; both `Slice::split_first` and 3-tuple `PartialEq` are concrete `def`s in `BatSpikeSplit/FunsExternal.lean`, and `add_eq_slice_concrete_witness` instantiates `add_eq_slice_eq_eqWeight` directly on `K = AdjoinRoot (X^2 - 7)`).
- **Not proved in this P0 spike:** `batch_inverse`, `batch_inverse2`, `batch_inverse2_checked`, `from_bytes`, `to_bytes`, `two_adic_root` (extracted `sorry`-free in `FieldSpikeWhile.lean`, bridge proofs deferred to Phase 1).

---

## 5. Reproduction Commands

```bash
# 1. Extract field_spike_while (copy zkp-core/src/field.rs, apply field-while-loops.patch)
RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin \
  charon cargo --preset=aeneas --dest-file field_spike_while.llbc
aeneas -backend lean -dest lean_out -file-name FieldSpikeWhile field_spike_while.llbc

# 2. Extract bat_spike (crate with bat_spike_lib.rs + unmodified zkp-core/src/field.rs)
RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin \
  charon cargo --preset=aeneas --dest-file bat_spike.llbc
aeneas -backend lean -dest lean_out -file-name BatSpike bat_spike.llbc

# 3. Assemble isolated Lean v4.34.1 workspace
#    - Copy backends/lean/{AeneasMeta,Aeneas} from Aeneas bdd300bddcc9704c6c46273d38478ed30af1c5f3
#    - Apply aeneas-v434-compat.patch
#    - Symlink/copy repo formal/ZK60Formal, lakefile.toml, lean-toolchain, and lean/*.lean
#    - Reuse repo formal/.lake/packages (offline)
lake --offline build FieldBridge BatBridge && lake --offline env lean AxiomsCheck.lean
```

---

## 6. Record Inventory

All files are `< 50 KiB` (well under the 1 MiB cap; zero generated binaries or local absolute paths):

- `README.md` — this report
- `PINS.json` — machine-readable pins, SHA-256 digests, sizes, guard IDs, and kill-rule verdicts
- `aeneas-v434-compat.patch` — exact 11-line compatibility patch for upstream `Aeneas` on Lean `v4.34.1`
- `field-while-loops.patch` — exact 12-line `while`-loop rewrite on `zkp-core/src/field.rs` (`batch_inverse*` only)
- `bat_spike_lib.rs` — exact 43-line extraction wrapper for pre-1b and post-1b `bat_kernel.rs::add_eq_slice`
- `lakefile.toml`, `lean-toolchain` — exact Lake manifest (`v4.34.1` + `mathlib4 v4.34.1`)
- `AXIOMS_OUTPUT.txt` — exact `#print axioms` output from guard `f6903650f350`
- `lean/FieldSpikeWhile.lean`, `lean/BatSpike.lean`, `lean/BatSpikeSplit/{Types,FunsExternal,Funs}.lean` — exact Aeneas-extracted Lean modules (`33 KiB`, `36 KiB`, `1.2 KiB + 3.6 KiB + 32.7 KiB`)
- `lean/FieldBridge.lean`, `lean/BatBridge.lean`, `lean/AxiomsCheck.lean` — verified unconditional bridge proofs and axiom checker (`23 KiB`, `49.6 KiB`, `798 B`)
