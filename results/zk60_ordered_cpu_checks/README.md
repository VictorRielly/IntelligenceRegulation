# Serial ordered CPU checks probe

The compact J v2 block tower calls `verify_base` with a final rung that samples 120 positions. This enters the Rayon branch of `launch_ordered_checks`, whose threshold is 24. The shipped verifier still uses that launcher. The Rust in this directory is a proposed serial form and a probe of the live BASE ordinal check. [Block profile](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/block_compact.rs) · [BASE check](../../ops/zkp-mvp/gpu-metal/wide/row_fold/native/tower.rs#L454) · [Launcher](../../ops/zkp-mvp/gpu-metal/zkp-core/src/kernel.rs#L32)

The pinned translator handles the proposed serial loop and immutable callback directly. Lean proves that under a specified callback result for each index, the loop returns the values in index order or the earliest error. The second theorem supplies that premise for the extracted BASE ordinal callback, covering the length guard and the position comparison for all slices. Source position order and repeated ordinals are preserved. The Merkle checks, field equations, Rayon execution and callback effects beyond the modeled result are outside this correspondence. [Proof statements](OrderedCpuChecksBridge.lean)

Replay with the same pinned D102 tool directory and Lean 4.34.1 as the [wire reader replay](../zk60_wire_field_reader/README.md).

```sh
bash results/zk60_ordered_cpu_checks/replay.sh /path/to/d102-aeneas-spike
```

Replay checks the pinned binaries, extracts offline through the build guard, compares the emitted Lean files byte for byte, and audits both theorems. The result establishes a reusable proof shape for independent CPU checks with a modeled callback. Backend selection and arithmetic inside the large native kernels need their own probes.
