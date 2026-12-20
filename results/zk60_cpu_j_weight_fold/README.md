# CPU J weight fold for slot 6

The extracted Rust row fold forms the equality table in MSB order, scales
each row by its multiplier, and produces columns in stored order. For each
column it adds signed products in two i128 accumulators and reduces each
component once. The same Rust function and Lean refinement apply to the
row geometries used by slots 5, 6, 7, and 10.

`native_fold_rows` proves equality with the existing deferred-fold model
from the matrix shape, the point length, and the coefficient and weight
bounds. It checks the native index and accumulator bounds at every step.
`native_slot6_public` instantiates it at 1,024 by 4,096 using the ten
current draws in order and proves equality with table zero of the
installed slot-6 model. `BlockPublic.Valid` supplies the weight range
and multiplier bound. The loader still supplies `WeightsPlaced`,
which relates its row-major matrix and multipliers to the padded model
data. Slot 6 uses the natural row order. Slots 5 and 10 use a draw segment
starting at index 7, and slot 7 uses the segment starting at index 0.

Performance measurement for this loop is pending. The accuracy folds read
6.33 billion padded entries over 26 blocks. The record is a correctness
replay for the proposed fold.

## Replay

Use the pinned D102 tool bundle on arm64 macOS, the built Lean 4.34.1
formal tree, and a successful [routed slot replay](../zk60_cpu_j_slot_step).

```sh
bash results/zk60_cpu_j_weight_fold/replay.sh \
  D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_SLOT_REPLAY
```

The replay checks the two extraction digests and the Lean axiom
reports. The Rust fixtures compare small signed data and a synthetic
1,024 by 4,096 matrix with a direct field-arithmetic implementation,
and check the shape, weight, and multiplier refusals.

Clean replay `15cd395a2e1d` matched both extraction digests, checked
13 reports with only the three standard Lean axioms, and passed all
three Rust tests. The replay took 32 seconds under the shared resource
guard and peaked at 3.69 GiB sampled RSS.
