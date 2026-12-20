# CPU J arithmetic public tables

The extracted Rust loop constructs the arithmetic public tables in
native cube-index order. Lean proves the exact table returned at the
corresponding `pubsU1` slot and index for the supplied history and
draws.

| Slots | Public tables |
| --- | --- |
| 0, 1 | Width support |
| 3 | Limb support |
| 4, 17 | Causal mask |
| 14 | Both gain rows and width support |
| 15, 16 | Query and key cosine and signed sine |
| 18 | Activation group IDs and hidden support |
| 20 | Constant one |

`PublicRowPlaced` relates the relevant prefix of each loaded gain,
rotary, or group row to the model's field words. The loop computes the
same masks, support padding, strides, and sine signs as the installed
model. Performance measurement is pending.

## Replay

Use the pinned D102 tools on arm64 macOS, a built Lean 4.34.1 formal tree,
and a successful [routed step replay](../../zk60_cpu_j_slot_step).

```sh
bash results/zk60_cpu_j_public_tables/host/replay.sh \
  D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_SLOT_REPLAY
```

Three native fixtures check support and mask boundaries, padded rows,
and both rotary strides. The replay checks both extraction digests and
the exact Lean table theorems.

Clean replay `58cf701a7f61` matched both extraction digests, checked 11
reports with only the three standard Lean axioms, and passed all three
native tests in 63 seconds under the shared guard.
