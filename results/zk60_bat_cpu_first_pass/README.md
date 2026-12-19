# Large CPU BAT width-two probe

At Rust pin `a156784412119eb19ebdbed4b1b42abf9bb28bc7`, compact block verification enters the tower replay with no external row encoder. The block BAT uses source code log 21, above the large-CPU threshold 16. This selects the bit-reversed scatter and parallel forward NTT. The probe fixes that route and covers just the first width-two stage on the prepared buffer. [Block configuration](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/block_compact.rs) · [Tower replay](../../ops/zkp-mvp/gpu-metal/wide/row_fold/native/tower.rs#L1101) · [CPU dispatch](../../ops/zkp-mvp/gpu-metal/wide/row_fold/native/bat_kernel.rs#L50)

The shipped transform applies `forward_butterflies` in place through Rayon. The proposed pass traverses complete adjacent pairs serially, producing their outputs in a fresh vector with the same supplied first twiddle. The pinned translator handles the slice reads, loop and field arithmetic with no new external models. The proof equates the extracted add, subtract and multiply to their D102 field-bridge counterparts, then checks the butterfly and every pair against `ExecField`. [Shipped NTT stage](../../ops/zkp-mvp/gpu-metal/zkp-core/src/ntt.rs#L116) · [Proposed pass](rust/src/pass.rs) · [Proof statements](BatCpuFirstPassBridge.lean)

The existing `evalRadix_spec` connects the Lean radix-two model to the natural-order transform. Extending the probe needs twiddle-table agreement, the bit-reversed scatter, the later widths and cross-tile offsets, and the correspondence to the shipped in-place schedule. The alternate encoder branch and its dispatch remain separate obligations. [Lean transform model](../../formal/ZK60Formal/Lib/SegmentRun/JHonest/TowerNtt.lean)

```sh
bash results/zk60_bat_cpu_first_pass/replay.sh /path/to/d102-aeneas-spike
```

Replay `eb52562f611a` regenerated the Lean files byte for byte, rebuilt the pinned D102 field bridge and checked both theorems with only `propext`, `Classical.choice` and `Quot.sound`. The rebuilt D102 source emits four existing simp-linter warnings. [Pinned setup](../zk60_wire_field_reader/README.md)
