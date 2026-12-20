# CPU J slot-19 public lookup tables

The extracted Rust code constructs byte, exponential, activation, and
thirteen range value columns, then the nine support gates. The byte,
exponential and range positions use the installed repetitions and
sub-plane bases. The activation column uses its group index at every
live row and the approved zero-center entry in the tail. The value
columns use the model's order of field operations in `foldWd`.

`native_slot19_public` proves that the returned list equals
`pubsU1` at slot 19 and the requested index below 25. It relates the
supplied beta and gamma to the current history and uses the stage's
group count. `LookupRowsPlaced` requires the exact exponential and
activation rows in their native layout and a zero at position 2,048
in every approved activation group.

## Replay

Use the pinned D102 tools on arm64 macOS, a built Lean 4.34.1 formal tree,
and a successful routed step replay.

```sh
bash results/zk60_cpu_j_public_tables/lookup/replay.sh \
  D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_SLOT_REPLAY
```

The replay verifies both extraction digests and checks the slot-19
table theorem. Three native fixtures cover value columns, all gate
thresholds, and refusals for invalid layout, activation centers, and
table indices.

Clean replay `fbefafd94106` matched both extraction digests, checked
seven reports with only the three standard Lean axioms, and passed all
three native tests in 32 seconds under the shared guard.
