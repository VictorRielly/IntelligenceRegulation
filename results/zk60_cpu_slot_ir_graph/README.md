# J v2 production slot graphs

The CPU test `j_v2_production_slot_ir_matches_every_verifier_closure` selects the production J v2 profile through the classifier's registry and runs the existing builders at that geometry. With synthetic public data, it compares the IR evaluator and native verifier closure at 12 deterministic pseudorandom extension-field table assignments per slot for each of four activation-group counts. The installed 26-block export uses counts 3 and 4. The test covers 23 slots per count, checks the final transcript state and counter after each definition, and detects a deliberately changed `SC_SS` coefficient for each group count. The result is sampled parity evidence. The CPU-only check passed under guard `0e6e26418f63`, with 9.08 s reported by the test runner. [Production test](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/range16_tests.rs#L151) · [Installed layer configuration](../../formal/ZK60Formal/RunShapeShieldU1.lean#L48)

## Slot 0 term and table order

`emit_slot.py` translates the captured native slot-0 descriptors to Lean. The capture comes from `build_slot_ir` for the graph and the matching native `define` call for private table metadata. `observed_terms` proves the emitted graph equals `ssIr` with coefficient one, wrapper `[2]`, and inner factors `[0, 1, 1]`. `observed_slot_eq` checks the complete slot against the numbered `DefW16.progW16` entry for arbitrary layer norm constants and endpoint claim rows. It checks the equality table at position 0 over the seven draws, the A-plane at position 1 with offset 131072 and mask row 2280, and the `Dom::D` support table at position 2. The checks concern the layout before folding and summation. [Installed slot definition](../../formal/ZK60Formal/BlockW16U1HostTzc.lean#L63)

## Ordered reference validation

`ordered_loop` is a reusable result for an extracted indexed loop whose iteration can refuse. It carries the first refusal and the state produced by that iteration, so a caller can relate a partially advanced cursor or transcript to the model. `validate_refines` instantiates it for the Rust reference checker and preserves both the failed index and the count of references visited. `validates_graph` establishes the three evaluator bounds when the caller supplies the graph's reference checks in the specified order. The order follows the two reference passes in `SlotIr::is_well_formed`. Materializing that reference list from a native input is a caller obligation. The existing builder validates metadata ordinals in its own subsequent pass. The proposed native change adds one test.

## Replay

Use the pinned D102 tools, a built copy of the matching repository’s `formal` directory, and a Cargo cache containing the dependencies in the production lockfile.

```sh
bash results/zk60_cpu_slot_ir_graph/replay.sh \
  /path/to/d102-aeneas-spike /path/to/matching-checkout/formal /path/to/offline-cargo-home
```

The replay checks the evaluator dependency, runs the production oracle in a scratch copy of the pinned source with the proposed test, and checks the native output against the frozen snapshot. It also runs the reference checker fixtures, re-extracts the checker, compares the generated sources, and verifies the Lean results and axiom reports.

The clean replay passed under guard `acabbe85c01c`, including all production profile comparisons, both validator fixtures, byte-identical extraction and the Lean axiom reports. `observed_terms` uses no axioms and `observed_slot_eq` uses `propext`. The ordered-loop and validation theorems use `propext`, `Classical.choice` and `Quot.sound`.
