# J v2 slot IR evaluator correspondence

`SlotIrEval.eval_refines` connects a proposed serial Rust evaluator to `irEvalW` in the existing Lean slot model. It applies to every supplied graph whose table indices are in bounds, whose node bodies refer only to earlier nodes, and whose top-level terms refer only to existing nodes. As in the shipped evaluator, these index conditions are required before evaluation.

The Rust data contains node bodies, coefficients, table and node references, and top-level terms. It omits labels, provenance, declared degrees and device metadata. Those fields do not enter the value computed by the existing `SlotIr::eval`. The Rust evaluator retains the order of affine contributions, subterm products, node appends, wrappers, inner factors and final terms. Aeneas extracts these loops with the exact field implementation from the pinned `zkp-core/src/field.rs`. The arithmetic bridge reuses the existing D102 field proof. [Native evaluator](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/slot_ir.rs#L346) · [Lean word evaluator](../../formal/ZK60Formal/SlotW16Ir.lean#L139)

The Lean result concerns the evaluator given a graph and terminal table values. A separate check must compare the graph and ordered table descriptors emitted by the shipped builder with the installed J v2 model, and connect that graph and those values to the native verifier call.

## Replay

Use the pinned D102 extractor bundle and a built copy of the matching repository’s `formal` directory.

```sh
bash results/zk60_cpu_slot_ir_eval/replay.sh \
  /path/to/d102-aeneas-spike /path/to/matching-checkout/formal
```

The replay runs the Rust fixtures, re-extracts the evaluator, compares the frozen generated sources, checks the field and evaluator proofs, and reports the axioms used by `eval_refines`. The fixtures exercise affine and sum nodes, an earlier node used in both a body and the final term, wrapper and inner factors, constant terms, and the empty graph.

The clean replay passed under guard `78acda258570`. Both Rust fixtures passed, re-extraction was byte-identical, and the theorem uses `propext`, `Classical.choice` and `Quot.sound`.
