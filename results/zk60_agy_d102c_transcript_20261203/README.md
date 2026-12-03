# D102(c) Phase 1 — Aeneas/Charon Rust-to-Lean Transcript Bridge

## Summary

This package records the Phase 1 Aeneas/Charon Rust-to-Lean equivalence bridge linking the extracted Rust `Transcript` / `hashtag` / `Fp` / `Fp2` implementation (`zkp-core/src/{transcript,hashtag,field}.rs`) to the repository's executable Lean specification (`ZK60Formal.ExecTranscript`, `ZK60Formal.ExecField`, `ZK60Formal.ExecBlake3`) under Lean `v4.34.1`.

- **Standalone guarded verification:** `agy-d102c-transcript16` (`run=da1cfd888e05`), `exit=0`, `child_wall=21s`, `peak_rss=4.43 GiB` (`3700/3700` Lake jobs green, zero errors, zero `sorry`, zero warnings in `TranscriptBridge.lean`).
- **Axiom closure (28 / 28 theorems):** Every theorem checked in `lean/TranscriptAxiomsCheck.lean` (verbatim output in `TRANSCRIPT_AXIOMS_OUTPUT.txt`) depends exclusively on `[propext, Classical.choice, Quot.sound]`, with **no opaque axiom dependency of the audited theorems**.
  - Note: `lean/TranscriptSpikeSplit/FunsExternal.lean` retains one unused opaque declaration, `U64.Insts.CoreHashHash.hash`, emitted by Aeneas for `#[derive(Hash)]` on `Fp`/`Fp2`. It is never referenced by any `Transcript` function or any of the 28 audited theorems.

## Verification Scope & Extraction Mapping

### 1. Methods verified against `ZK60Formal.ExecTranscript`

All 28 audited theorems in `D102.TranscriptBridge` (`lean/TranscriptBridge.lean`):
- **Field & byte helpers (8):** `field_fp_new_eq`, `field_reduce128_eq`, `field_fp_from_u128_eq`, `u64_to_le_bytes_eq`, `u128_from_le_bytes_val`, `u64_from_le_bytes_val`, `field_fp_to_bytes_eq`, `field_fp2_to_bytes_eq`.
- **Hasher surface (2):** `blake3_hasher_update_eq`, `blake3_hasher_finalize_eq`.
- **Transcript constructors & absorb (6):** `Transcript.new_eq`, `Transcript.new_tagged_eq`, `Transcript.absorb_eq`, `Transcript.absorb_u64_eq`, `Transcript.absorb_fp_eq`, `Transcript.absorb_fp2_eq`.
- **Squeeze & challenge derivation (6):** `Transcript.squeeze_bytes_eq`, `Transcript.challenge_fp_eq`, `Transcript.challenge_fp2_eq`, `Transcript.challenge_fp2_vec_eq`, `Transcript.challenge_indices_eq`, `Transcript.challenge_indices_not_pow2` (exact `.assertionFailure` on non-power-of-two `bound`).
- **Accessors, cloning & `fp2Chal` bridge (5):** `Transcript.state_eq`, `Transcript.counter_eq`, `Transcript.fs_key_eq`, `Transcript.try_clone_state_eq`, `Transcript.challenge_fp2_eq_fp2Chal`.
- **Concrete non-vacuity witness (1):** `transcript_concrete_witness` instantiating `new` + `absorb_u64` + `challenge_fp2` on domain `"d102"`, label `"x"`, value `42#u64` against `ZK60.Exec.Tr`.

### 2. Normalized direct matches vs. Aeneas-compatible extraction rewrites

The extraction crate (`rust/transcript_spike/src/`) mirrors shipped `ops/zkp-mvp/gpu-metal/zkp-core/src/{transcript,hashtag,field}.rs` (pinned in `PINS.json`):
- **Normalized direct matches to shipped `transcript.rs` / `hashtag.rs`:** `Transcript::new`, `Transcript::new_tagged`, serial `Transcript::absorb`, `Transcript::squeeze_bytes`, `Transcript::absorb_u64`, `Transcript::state`, `Transcript::counter`, `Transcript::fs_key`, unmasked `Transcript::try_clone_state`, and `hashtag::hasher`.
- **Aeneas-compatible Rust extraction rewrites** (checked against shipped order, endianness, and bounds by source reading; **not** byte-identical to the native iterator/slice combinators): `absorb_fp`, `absorb_fp2`, `challenge_fp`, `challenge_fp2`, `challenge_fp2_vec`, and `challenge_indices` (using explicit `while` loops and indexed 8/16-byte array construction instead of `for` / `flat_map` / `try_into().unwrap()`).

### 3. Extern seams & Lean module-header toggle

- **`blake3::blake3_hash` extern seam:** `rust/transcript_spike/src/blake3.rs` defines `blake3_hash` as a **zero-return extraction placeholder** (`[0u8; 32]`) solely to give Charon/Aeneas an extern boundary matching `blake3::Hasher::{new,new_keyed,update,finalize}` and `Hash::as_bytes`. In `lean/TranscriptSpikeSplit/FunsExternal.lean`, `blake3.blake3_hash` is bound concretely to `ZK60.Exec.blake3H` (`ZK60Formal.ExecBlake3`). Accordingly, `rust/transcript_spike/src/blake3.rs` is **not** a Rust hash implementation and **not** an executable Rust-vs-Lean hash parity fixture.
- **`core::option::Option::as_ref`:** Defined concretely in `FunsExternal.lean` as `ok o`.
- **3-line Lean `module` header toggle:** Because `ZK60Formal.ExecTranscript` is a non-`module` Lean file, Lean `v4.34.1` forbids importing it from a `module`-mode file (`cannot import non-module ... from module`). The 3-line header (`module` / `public import` / `@[expose] public section`) was switched to standard `import` on `TranscriptSpikeSplit/FunsExternal.lean` and `TranscriptSpikeSplit/Funs.lean`, with **zero edits to any Aeneas-generated Rust definition**.

### 4. Explicitly out of scope for Phase 1

- Parallel absorb paths — **both** the `HL_TRANSCRIPT_PAR` environment variable **and** the runtime override (`par_absorb_enabled` / `set_par_absorb_override`) in shipped `transcript.rs`.
- Linked external C/SIMD `blake3` crate internals (modeled at the `blake3_hash` boundary by `ZK60.Exec.blake3H`).
- Prover-only `RoundMask` / masked transcript state (`try_clone_state` covers the unmasked verifier/public path).

## Reproduction

In the Lean `v4.34.1` + Aeneas workspace containing `ZK60Formal` and `Aeneas`:

```bash
lake --offline build TranscriptSpikeSplit.Funs TranscriptBridge
lake --offline env lean TranscriptAxiomsCheck.lean
```

Exact file SHA-256 pins for shipped sources, extraction inputs, generated Lean, bridge proofs, and verbatim axiom output are recorded in `PINS.json`.
