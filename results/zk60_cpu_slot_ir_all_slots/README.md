# J v2 installed block slot layouts

This result compares all 23 native slot graphs with the installed Lean program at both activation-group counts used by the 26 J v2 blocks. The Rust capture uses the production `W16B6B_SHIELD_T128_H24_V3` profile and the published calibrations for layers 0 and 2, with three and four groups respectively. The capture supplies synthetic public table data with the installed common gate shift. It reads the actual builder's output and the actual deterministic challenge draws. The captures contain no model weights, private inputs, or witness values. [Installed layer configuration](../../formal/ZK60Formal/RunShapeShieldU1.lean#L48) · [Native slot builder](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/slot_ir.rs#L939)

The earlier L11 corpus and `BlockDefineCheck` cover a W16R2 development rung. `BlockW16U1ExportCheck` checks the installed export's public-table values and table counts, and `verify_export_u1.py` checks manifest calibration. This result reuses L11's numeric graph records and `export_shape`'s provenance information for the production slot definitions. [Development-rung comparison](../../formal/ZK60Formal/BlockDefineCheck.lean) · [Installed public table checker](../../formal/ZK60Formal/BlockW16U1ExportCheck.lean)

`emit.py` converts the native capture to typed Lean data without supplying layouts. The Lean check reads the equivalent entry of `DefW16.progW16 (cfgU1 ...)` and compares the ordered tables, private slice positions and coefficients, claim rows and coordinates, nodes, terms, and hosted coefficients. It evaluates symbolic coefficients on the recorded head challenges and slot draws. The recorded `μ`, `ν`, `ζ`, pad-weight and `λ` origins are checked against the matching slot and draw segments, and compound challenge expressions are checked against their corresponding model symbols. The public table descriptors are compared using the existing Lean L13 builder. These proofs concern the captured slot definitions and challenge schedules. Correspondence of the complete native block and the evaluation of all public table values are separate obligations.

Kernel certificates cover all 46 slot instances and both layer/group pins. The negative case swaps the norm and square table references in a relation of slot 2, `SC_TZC`; the Lean comparison detects the changed graph. The checked certificates use the default kernel settings and `decide +kernel`. The existing production verifier source and Claude's 4-B test file are untouched.

## Replay

Use the pinned D102 tool directory, a built copy of the matching repository’s `formal` directory, and a Cargo cache containing the dependencies in the production lockfile.

```sh
bash results/zk60_cpu_slot_ir_all_slots/replay.sh \
  /path/to/d102-aeneas-spike /path/to/matching-checkout/formal /path/to/offline-cargo-home
```

The replay runs the capture extension in a scratch copy of the pinned Rust source, compares the four output hashes, generates the Lean data and slot certificates, and checks their axiom reports. The factor lists, numeric values, and provenance are read from the same native graph objects.

Clean replay `c4d66473052a` passed with all 46 slot records agreeing and 49 axiom reports checked, including both layer pins and the swapped-table control. The reports contain only standard Lean axioms.
