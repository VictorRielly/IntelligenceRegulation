# Rust wire field reader bridge

At Rust revision `a156784412119eb19ebdbed4b1b42abf9bb28bc7`, `Reader::take::<8>` reads exactly eight bytes from the initial cursor or returns the truncated-frame error with the cursor unchanged. `Reader::fp` interprets those bytes using `ZK60.Exec.leNat` and returns the canonical `Exec.Fp` value. A noncanonical limb returns the source’s error string **after** the cursor advances by eight. [Pinned reader source](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/wire.rs) · [Executable field model](../../formal/ZK60Formal/ExecField.lean)

[The bridge](WireFieldReaderBridge.lean) proves both correspondences for every modeled slice and cursor. A Rust refusal is an inner `Err`. Both theorems show that the translated computation returns normally. The slice generator preserves the production reader bodies verbatim and adds two wrappers that expose the cursor alongside the result for either Rust result constructor. The field type and modulus come from the same Rust revision. [Source slicing and replay check](emit_slice.py)

## Replay

Use the D102 tool directory on an Apple-silicon Mac with Lean 4.34.1, Python 3 and `rg`. It must have the pinned Aeneas release and its bundled Charon, Rust nightly `nightly-2026-11-25-aarch64-apple-darwin`, and the patched Lean library built at `work/lean_v434` with the D102 dependencies. [Toolchain preparation and pins](../zk60_agy_d102c_spike_20261203/README.md)

```sh
bash results/zk60_wire_field_reader/replay.sh /path/to/d102-aeneas-spike
```

The script checks the binaries and the Rust slice, extracts offline under the build guard, compares both generated Lean modules byte for byte, compiles the pinned `ExecField` and checks the two proofs. It prints the axiom reports and retains guard, extraction and Lean logs in a fresh temporary directory. [Replay script](replay.sh)

Guard replay `5cf0877ec190` passed. The generated modules matched byte for byte and both theorems reported only `propext`, `Classical.choice` and `Quot.sound`. Charon used the pinned Rust nightly’s default sysroot.

The correspondence trusts the pinned Charon/Aeneas translation and the Rust-library models. The two missing library definitions are concrete models for `Option::filter` and UTF-8 copying from Rust `str` to `String`. The proof checks both error literals in Lean. This record establishes the source correspondence for the two reader entry points. The surrounding frame parser and compiled verifier are outside that result. [External models](WireFieldReader/FunsExternal.lean)
