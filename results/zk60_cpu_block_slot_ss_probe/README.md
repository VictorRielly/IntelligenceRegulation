# J v2 block slot 0 extraction probe

The pinned D102 Charon rejects the shipped CPU builder at the boxed `SC_SS` closure. This probe records the exact source boundary and the Lean target for a later correspondence check. The tool did not produce a usable extraction or a correspondence theorem.

## Shipped builder and Lean target

The production J v2 classifier selects `W16B6B_SHIELD_T128_H24_V3` in `classify.rs`. The selected profile has 128 tokens, model width 3072 padded to 4096, and commitment row width `2^14`. The real block export records block ordinal 0, layer 0, and a successful layout check. The native verification path loads `st.block_layout(k)` and calls `verify_core`, which enters the shared slot builder with the verifier side selected. The verifier uses materialized public support tables. [Production profile](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify.rs#L386) · [Block call](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify_run.rs#L1050) · [J v2 configuration export](../zk60_agy_j_config_export_20261207/j_v2_config.json)

In the native builder, slot 0 appends the equality table for the first seven challenges at coordinate 0, a private A-plane table selected by `ids.at(A_X)`, then the `Dom::D` support table on the 19-variable cube. The builder derives the A-plane offset and the reserved claim pair from `Layout`. It uses a single slice with coefficient one and the plane's own coordinate order. The closure multiplies table entries in order `2, 0, 1, 1`. This describes the source, since the extraction failed before any returned layout was compared. [Native slot source](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/argument.rs#L3061-L3071)

The installed Lean target is slot 0 of `DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut` in the J block model. `rawSlot0_u1` identifies the raw slot with `rawSsU1 0 8`. Read the offset and claim row from the numbered model and compare them to the actual `Layout` output, together with the equality draw positions, A-slice coefficient and coordinate order, public table position, and the ordered closure factors. The source-level target is an ordered descriptor comparison before folds or cube sums. [Installed J block program](../../formal/ZK60Formal/Lib/SegmentRun/JHonest/BlkHostJ.lean#L207) · [Raw slot and model equation](../../formal/ZK60Formal/BlockW16U1HostTzc.lean#L63-L97)

## Exact-source extraction attempt

The source checkout was `b2d596e35ba44de440a29a98c5d1215ea863b8bb`. The native inputs and referenced Lean model files are byte-identical to revision `a156784412119eb19ebdbed4b1b42abf9bb28bc7`. The shipped source was copied into scratch without patching. With the pinned D102 Charon bundle on `PATH` and an offline Cargo cache, the guarded command was run from `ops/zkp-mvp/gpu-metal/hashline`.

```sh
charon cargo --preset=aeneas \
  --start-from 'crate::private_block::argument::define' \
  --dest-file /path/to/scratch/HashlineSlot.llbc \
  -- --lib --no-default-features --locked --offline
```

Guard `c7d06aa48fdf` ended at exit 2. At `src/private_block/argument.rs:3071:45`, Charon reports `Type error after transformations` and `Mismatched type generics` for `Fn`. It expects `[Self, Args, Self_Clause0_Clause0_Output]` and supplies the closure type and `(&[Fp2],)` argument tuple. The source location is the `Box::new(move |v: &[Fp2]| ...)` for `SC_SS` itself. The same diagnostic occurs for other closures in the shared builder. The command produced partial LLBC; Aeneas was gated on Charon success and did not run. The probe stopped at that diagnostic, with the native builder, dependencies, and Lean model untouched.

Pinned binary SHA-256 values are `23ddd5d22805b85b8895e3d4404d8b472c22bc91ed4157aaf76bfd9d45592fc9` for `charon` and `37fcc8d9eea952d4952c1f1acbff3c9812528d91af75b87facd53a66e9dc0fc1` for `charon-driver`.
