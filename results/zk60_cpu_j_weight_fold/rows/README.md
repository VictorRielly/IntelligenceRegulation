# CPU J public weight tables for slots 5, 7, and 10

The native wrappers use the [proved row fold](../README.md). Slots 5 and
10 fold a 4,096 by 4,096 matrix against the twelve current draws beginning
at index 7. Slot 7 folds a 1,024 by 4,096 matrix against its ten current
draws. The extracted slice read agrees exactly with the model's draw
segment, including its endpoints.

`native_slot5_public`, `native_slot7_public`, and `native_slot10_public`
each prove that the returned words equal `pubsU1` at public table index 0
for the supplied history and full current draws. This is the table
equality consumed by the stage provider. `BlockPublic.Valid` supplies
the admitted weight and multiplier ranges. `WeightsPlaced` records the
loader's agreement with the padded matrix and multiplier order.

## Replay

Use the pinned D102 tools on arm64 macOS, a built Lean 4.34.1 formal tree,
and a successful routed slot replay.

```sh
bash results/zk60_cpu_j_weight_fold/rows/replay.sh \
  D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_SLOT_REPLAY
```

The replay checks both exact extraction digests and the shared row fold
against the combined extraction. Three native fixtures cover the wide
and narrow windows at the installed shapes and the short-draw refusals.

Clean replay `8347a093a58f` matched both extraction digests, checked 18
reports with only the three standard Lean axioms, and passed all three
native tests in 38 seconds under the shared guard.
