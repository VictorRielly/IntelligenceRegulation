# Serial slot terminal values

`SlotVerify.terminal_values_refines` connects the proposed serial Rust terminal-value kernel to `valsGo` and `selW`. Given the scheduled main and extension challenges, in-range equality slices, public tables of the exact cube length, and enough private terms, it returns the same ordered field words. It multiplies the equality-point and public-table evaluations by the product of `1 − e` over all extension draws. It consumes the supplied private terms in order and returns each private word unchanged. [Native terminal evaluation](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/argument.rs#L2334) · [Lean terminal model](../../formal/ZK60Formal/SlotW16Ir.lean#L248)

The public-table evaluator builds the plain MSB-indexed equality table in reverse coordinate order. The proof checks each doubling and the final dot product against `eqTableMsb` and `mleSumExt`. The slot caller supplies the challenges and owns the preceding sumcheck and the following polynomial and mask evaluation.

One fixture replays the recorded terminal words and challenge vector of L11 slot 5, including its 512-entry public table. A second fixture checks an equality slice at a nonzero offset, an MSB-ordered public table, interleaved private terms, and two extension draws. [Recorded fixture](../zk60_lean_l11_20261107/corpus.txt)

## Replay

Use the pinned D102 extractor bundle, the matching built `formal` directory and an offline Cargo cache.

```sh
bash results/zk60_cpu_slot_terminals/replay.sh \
  /path/to/d102-tool-directory /path/to/built-formal /path/to/offline-cargo-home
```

The replay runs the Rust fixtures, reproduces the frozen extraction and checks the terminal-value theorem and its axiom report.

Clean replay `c5a9951deb10` passed the two terminal-value fixtures, six inherited field tests and six axiom reports. The extraction reproduced byte for byte. `terminal_values_refines` uses only `propext`, `Classical.choice`, and `Quot.sound`.
