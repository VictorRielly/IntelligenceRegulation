# J v2 installed block slot layouts

This result compares all 23 native slot graphs with the installed Lean program for each of the 26 J v2 block calibrations. The Rust capture creates the production `W16B6B_SHIELD_T128_H24_V3` shape for every published calibration, including each layer's `sh_h` and activation-group count. It supplies synthetic public table data with the installed common gate shift and records the builder's output and deterministic transcript draws. The captures contain no model weights, private inputs, or witness values. [Installed layer configuration](../../formal/ZK60Formal/RunShapeShieldU1.lean#L48) · [Native slot builder](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/slot_ir.rs#L939)

The earlier L11 corpus and `BlockDefineCheck` cover a W16R2 development rung. `BlockW16U1ExportCheck` checks the installed export's public-table values and table counts, and `verify_export_u1.py` checks manifest calibration. This result reuses L11's numeric graph records and `export_shape`'s provenance information for the production slot definitions. [Development-rung comparison](../../formal/ZK60Formal/BlockDefineCheck.lean) · [Installed public table checker](../../formal/ZK60Formal/BlockW16U1ExportCheck.lean)

`emit.py` converts the native capture to typed Lean data without supplying layouts. The Lean check reads the equivalent entry of `DefW16.progW16 (cfgU1 ...)` and compares the ordered tables, private slice positions and coefficients, claim rows and coordinates, nodes, terms, and hosted coefficients. It evaluates symbolic coefficients on the recorded head challenges and slot draws. The recorded `μ`, `ν`, `ζ`, pad-weight and `λ` origins are checked against the matching slot and draw segments, and compound challenge expressions are checked against their corresponding model symbols. The public table descriptors are compared using the existing Lean L13 builder. The check also compares `SlotS.nonzero` with the ordered draw offsets passed to `nonzero` by `define`. The scratch instrumentation records those offsets at the existing call sites and delegates to the original zero check. These comparisons concern the captured slot definitions and challenge schedules. Correspondence of the complete native block and the evaluation of all public table values are separate obligations.

`Check.lean` evaluates the comparisons for all 598 slot instances. Kernel certificates cover the 46 slot instances and calibration pins of layers 0 and 2, with three and four groups respectively. One negative case swaps the norm and square table references in a relation of slot 2, `SC_TZC`. The other omits the `ζ` check in slot 14, `SC_DZC`, while retaining both `ν` checks. The certificates and negative cases use the default kernel settings and `decide +kernel`.

## Replay

Use the pinned D102 tool directory, a built copy of the matching repository’s `formal` directory, and a Cargo cache containing the dependencies in the production lockfile.

```sh
bash results/zk60_cpu_slot_ir_all_slots/replay.sh \
  /path/to/d102-aeneas-spike /path/to/matching-checkout/formal /path/to/offline-cargo-home
```

The replay extracts the typed calibration rows from the pinned `shieldExportU1` source, runs the capture extension in a scratch copy of the pinned Rust source, compares the 52 output hashes, generates the Lean data and slot certificates, and checks their axiom reports. The factor lists, numeric values, and provenance are read from the same native graph objects. The original export's calibration rows were checked against its 26 hashed manifests by the existing verifier. [Calibration manifest verifier](../../formal/ZK60Formal/verify_export_u1.py)

Clean replay `95a867c990c1` reproduced all 52 capture hashes and passed the 598 slot comparisons, both calibration pins, both negative cases, and the audit of all 50 kernel axiom reports. The reports contain only standard Lean axioms.
