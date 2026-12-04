# D102(c) Target 5 Aeneas/Charon Bridge Record (`zk60_agy_d102c_t5_bat_20261204`)

**Date:** 2026-12-04
**Author:** Antigravity
**Verdict:** **PASS** — bit-for-bit `Slice field.Fp2` equivalence between Charon+Aeneas-extracted Target 5 grouped tile execution (`add_grouped_tile`) and baseline tile execution (`add_terms_tile`) for every aligned 4,096-word tile accepted by `preflight_groups`, with **no opaque axiom dependency of the audited theorems** (all 18 audited theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`; `0` errors, `0` warnings, `0` `sorry`).
**Pinned repo HEAD (rewritten history):** `562f38edf5feae435aee15444c4d8f5e2327e394` (Target 5 impl `87cd78539`, test-only dispatch counters `b9e6cafa5`, merge `a344e3192`).

---

## 1. Scope: Verbatim vs Aeneas-Normalized Rust & Trust Boundary

This record proves Target 5's suffix-grouping BAT kernel in `ops/zkp-mvp/gpu-metal/wide/row_fold/native/bat_kernel.rs` against the algebraic `eqWeight` / `eqSliceContrib` specification in Lean 4 (`v4.34.1` + `mathlib4 v4.34.1`) directly over Charon+Aeneas `-split-files` output (`lean/BatT5SpikeSplit/Funs.lean`, `72/72` transparent functions, `0` `sorry`).

### What is verbatim shipped Rust
- **`bat_kernel.rs::add_eq_slice` (lines 113–135):** copied **verbatim** (with `pub` visibility) into `rust/bat_t5_spike/src/lib.rs` lines 27–49.
- **`zkp-core/src/field.rs` hot `Fp`/`Fp2` operations:** verbatim (`Fp`, `Fp2`, `add`, `sub`, `mul`, `is_zero`, `ONE`, `ZERO`); only the 3 cold `batch_inverse*` functions carry the 12-line `while`-loop rewrite from `results/zk60_agy_d102c_spike_20261203/field-while-loops.patch` so the entire crate extracts `sorry`-free.

### What is Aeneas-normalized (flat-arena / `while`-loop) Rust
Aeneas does not yet support nested borrows (`&[Term<'a>]` containing `&'a [Fp2]` or `&[&[Fp2]]`) or Rust `Iterator` adapters (`for t in terms`, `keys.iter().position(...)`). Accordingly, `rust/bat_t5_spike/src/lib.rs` normalizes those representations while preserving exact control flow, bounds checks, arithmetic order, and array layout:
1. **`Term` (`bat_kernel.rs:103-108` → `lib.rs:17-24`):** `point: Option<&'a [Fp2]>` is represented as `(has_point: bool, point_start: usize, point_len: usize)` indexing a flat `points_buf: &[Fp2]`; suffix keys `&[&[Fp2]]` are stored as value arrays `&[[Fp2; SUFFIX_LOG]]` (`SUFFIX_LOG = 8`).
2. **`add_const_slice` (`lib.rs:52-58`) & `add_terms_tile` (`lib.rs:62-81`):** `while`-loop normalization of the per-tile closure in `bat_kernel.rs::add_terms` (lines 145–163).
3. **`suffix_eq` (`lib.rs:85-97`) & `preflight_groups` (`lib.rs:101-170`):** `while`-loop normalization of `bat_kernel.rs::try_add_grouped_terms` preflight (lines 169–216), comparing all 16 raw `u64` limbs of the 8-element `Fp2` suffix and returning `Option<(Vec<u8>, Vec<[Fp2; 8]>)>`.
4. **`add_grouped_tile` (`bat_kernel.rs:228-283` → `lib.rs:176-235`):** already uses explicit `while` loops in shipped `bat_kernel.rs`; normalized only for flat `points_buf` + value `keys`.

*(Provenance note: source comments inside `rust/bat_t5_spike/src/lib.rs` and `lean/BatT5SpikeSplit/FunsExternal.lean` cite `a6fb204c4`, the pre-history-rewrite T5 commit whose byte-identical production code is pinned on the rewritten history at `87cd78539` / merge `a344e3192` on `562f38edf5feae435aee15444c4d8f5e2327e394`.)*

### Explicit Trust Boundary (outside Aeneas extraction)
- **Parallel tile dispatch (`zkp_core::kernel::launch_tiles` in `bat_kernel.rs:145,218`):** Rayon partitioning of `weights` into disjoint `TILE_WORDS = 4096` chunks (`start = tile * 4096`) sits outside Aeneas extraction. Because every tile's read/write slice is disjoint and `preflight_groups` enforces `weights_len % 4096 = 0`, proving bit-for-bit equality `add_grouped_tile = add_terms_tile` for every aligned 4,096-word tile covers the entire per-tile computation.
- **Outer caller dispatch (`bat.rs` / `try_add_grouped_terms` boolean return):** calling `add_terms` when `try_add_grouped_terms` returns `false`, and the correspondence between `Term<'a>`/`&[&[Fp2]]` and the flat-arena `(Term, points_buf, [[Fp2; 8]])` representation, are verified by source review rather than mechanically extracted.
- **Concrete Rust stdlib models (`lean/BatT5SpikeSplit/FunsExternal.lean`):** 4 runtime stdlib functions used by the extracted BAT code are given concrete Rust-faithful `def`s:
  - `core.option.Option.Insts.CoreOpsTry_traitTry.branch`
  - `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual`
  - `core.slice.Slice.split_first`
  - `TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq`

---

## 2. Guarded Runs

All extraction and Lean verification runs executed under `scripts/zk60_resource_guard.py`:

| Guard run ID | Label | Scope | Exit | Wall | Peak RSS |
|---|---|---|---|---|---|
| `fdf8b640bcb3` | `agy-d102c-t5-extract` | Charon + Aeneas `-split-files` extraction of `bat_t5_spike` (`72/72` transparent functions, `0` errors, `0` `sorry`) | `0` | — | — |
| `3004f178c817` | `agy-d102c-t5-bat17` | **Clean standalone build + axiom check:** `lake --offline build BatBridgeT5Core BatBridgeT5` (`3,694/3,694` jobs, `0` errors, `0` warnings, `0` `sorry`) + `lake --offline env lean BatT5AxiomsCheck.lean` | `0` | `21 s` | `5.86 GiB` |

---

## 3. Verified Theorems & Axiom Audit

Full `#print axioms` output from guard `3004f178c817` is saved verbatim in `BAT_T5_AXIOMS_OUTPUT.txt` (generated by `lean/BatT5AxiomsCheck.lean`).

### Axiom audit summary
- **No opaque axiom dependency of the audited theorems:** all **18** audited theorems depend exclusively on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (`D102.BatBridgeT5.eqWeight_append` uses only `[propext, Quot.sound]`). Zero `sorryAx`, zero custom axioms.
- **Unused opaque axioms in `lean/BatT5SpikeSplit/FunsExternal.lean`:** Aeneas emits 2 unused trait-method axioms (`TupleVUT.Insts.CoreFmtDebug.fmt` and `U64.Insts.CoreHashHash.hash`) that are never referenced by any BAT function or theorem (confirmed by `BAT_T5_AXIOMS_OUTPUT.txt`).

### All 18 verified theorems (`BatBridgeT5Core.lean` 1,014 L + `BatBridgeT5.lean` 2,432 L)
1. **Field & algebraic embedding (`BatBridgeT5Core.lean`):**
   - `D102.BatBridgeT5.fp2_add_eq`, `fp2_sub_eq`, `fp2_mul_eq`, `fp2_is_zero_eq` — exact canonical preservation and agreement between extracted `field.Fp2` ops and `ZK60.Exec.Fp2` / `K = GF[u]/(u^2 - 7)`.
   - `D102.BatBridgeT5.elemK_inj`, `elemK_eq_zero_iff` — injectivity of canonical `Fp2 → K` (enabling bit-for-bit `Slice field.Fp2` equality from algebraic `K` equality) and exact zero-skip soundness (`!scale.is_zero()`).
   - `D102.BatBridgeT5.eqWeight_append` — factorization `eqWeight (high ++ low) idx = eqWeight high (idx / 2^|low|) * eqWeight low (idx % 2^|low|)` (`[propext, Quot.sound]` only).
2. **Core kernels (`BatBridgeT5Core.lean` + `BatBridgeT5.lean`):**
   - `D102.BatBridgeT5.add_eq_slice_eq_spec`, `add_eq_slice_eq_eqWeight` — exact algebraic specification of verbatim `bat_kernel.rs::add_eq_slice` on any valid slice/skip/span/point/scale.
   - `D102.BatBridgeT5.add_const_slice_eq` — exact pointwise addition spec of `add_const_slice`.
   - `D102.BatBridgeT5.suffix_eq_eq` — exact 16-limb `u64` equality spec of `suffix_eq`.
3. **Preflight & tile equivalence (`BatBridgeT5.lean`):**
   - `D102.BatBridgeT5.preflight_groups_sound`, `preflight_groups_keys_mem` — whenever `preflight_groups` returns `Some((groups, keys))`, `weights_len % 4096 = 0`, `groups.len = terms.len`, `keys.len ≤ 32`, every term is in-bounds with valid power-of-two `len`, every grouped term has `point_len ≥ 8`, `column % len = 0`, and its 8-element suffix equals `keys[groups[i]]` limb-for-limb.
   - `D102.BatBridgeT5.add_terms_tile_eq_spec` — algebraic per-word specification of baseline `add_terms_tile`.
   - `D102.BatBridgeT5.add_grouped_tile_eq_spec` — algebraic per-word specification of grouped `add_grouped_tile` (including both high-prefix accumulation into `scales[g][b]` and nonzero-filtered suffix flushes).
   - `D102.BatBridgeT5.add_grouped_tile_eq_add_terms_tile` — **bit-for-bit `Slice field.Fp2` equality** between `add_grouped_tile` and `add_terms_tile` on any valid preflighted tile.
   - `D102.BatBridgeT5.add_grouped_tile_of_preflight_eq_add_terms_tile` — **end-to-end composition** chaining `preflight_groups = ok (some (groups, keys))` directly into bit-for-bit equality `add_grouped_tile = add_terms_tile`.
4. **Concrete non-vacuity witness (`BatBridgeT5.lean`):**
   - `D102.BatBridgeT5.t5_grouped_concrete_witness` — concrete instantiation on `K = AdjoinRoot (X^2 - 7)` with a full 4,096-word tile (`start = 0`), 4 depth-8 terms (`len = 256`, `column = 0`):
     - 2 terms sharing suffix `s₁` with scales `1 + 1 = 2 ≠ 0` (triggering `shared = true` in `preflight_groups` and a real suffix flush in `add_grouped_tile`), and
     - 2 terms sharing suffix `s₂` with scales `1 + (-1) = 0` (exercising exact cancellation and the `!scale.is_zero()` skip branch),
     proving `preflight_groups` returns `some (groups, keys)` and `add_grouped_tile` equals `add_terms_tile` bit-for-bit on the concrete 4,096-word slice.

---

## 4. Reproduction Commands

```bash
# 1. Extract BatT5SpikeSplit from rust/bat_t5_spike/
RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin \
  charon cargo --preset=aeneas --dest-file bat_t5_spike.llbc
aeneas -backend lean -split-files -dest lean_out -file-name BatT5SpikeSplit bat_t5_spike.llbc

# 2. Assemble isolated Lean v4.34.1 workspace
#    - Copy backends/lean/{AeneasMeta,Aeneas} from Aeneas bdd300bddcc9704c6c46273d38478ed30af1c5f3
#    - Apply results/zk60_agy_d102c_spike_20261203/aeneas-v434-compat.patch
#    - Symlink/copy repo formal/ZK60Formal, lakefile.toml, lean-toolchain, and lean/*
#    - Reuse repo formal/.lake/packages (offline)
lake --offline build BatBridgeT5Core BatBridgeT5 && \
  lake --offline env lean BatT5AxiomsCheck.lean
```

---

## 5. Record Inventory

All files are `< 150 KiB` (zero generated binaries, zero absolute local paths; full SHA-256 digests in `PINS.json`):

- `README.md` — this report
- `PINS.json` — machine-readable pins, rewritten-history refs, SHA-256 digests, sizes, and guard IDs
- `BAT_T5_AXIOMS_OUTPUT.txt` — exact `#print axioms` output from guard `3004f178c817`
- `lakefile.toml`, `lean-toolchain` — exact Lake manifest (`v4.34.1` + `mathlib4 v4.34.1`)
- `rust/bat_t5_spike/{Cargo.toml,src/lib.rs,src/field.rs}` — exact extraction crate (`235 L` + `379 L`)
- `lean/BatT5SpikeSplit/{Types,FunsExternal,Funs}.lean` — exact Aeneas `-split-files` output + concrete stdlib models (`47 L` + `81 L` + `1,539 L`)
- `lean/BatBridgeT5Core.lean` (`1,014 L`), `lean/BatBridgeT5.lean` (`2,432 L`), `lean/BatT5AxiomsCheck.lean` (`20 L`) — verified bridge proofs and axiom checker
