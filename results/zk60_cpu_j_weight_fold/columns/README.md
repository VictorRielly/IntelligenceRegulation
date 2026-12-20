# CPU J public weight tables for slots 11, 12, and 13

The native column fold returns one value per matrix row. It passes each
contiguous row to the [checked signed accumulator](../README.md) with
stride one. Lean proves the bounds of every native row slice and checks
that its integer and field-word pairs are exactly those in the existing
column-fold model.

| Slot | Matrix rows by columns | Current draw indices, half-open |
| --- | ---: | --- |
| 11 | 4,096 × 16,384 | `[7..21]` |
| 12 | 4,096 × 16,384 | `[0..14]` |
| 13 | 16,384 × 4,096 | `[7..19]` |

`native_slot11_public`, `native_slot12_public`, and `native_slot13_public`
give the installed `pubsU1` equality at index 0 for the supplied history
and full current draws. The stage provider consumes this equality.
`BlockPublic.Valid` supplies the weight and multiplier ranges.
`WeightsPlaced` supplies the loader's agreement with the padded layout
and multiplier order. Performance measurement for this loop is pending.

## Replay

Use the pinned D102 tools on arm64 macOS, a built Lean 4.34.1 formal tree,
and a successful routed slot replay.

```sh
bash results/zk60_cpu_j_weight_fold/columns/replay.sh \
  D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_SLOT_REPLAY
```

The replay checks both extraction digests and the row and column
theorems against the combined extraction. Four native fixtures exercise
signed field arithmetic, each installed draw window and shape, and
refusals for malformed geometry, weights, multipliers, and short draws.

Clean replay `34cc4532039c` matched both extraction digests, checked 25
reports with only the three standard Lean axioms, and passed all four
native tests in 50 seconds under the shared guard.
