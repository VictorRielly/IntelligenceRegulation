# CPU ordered J block slots · 4-F

The extracted Rust loop refines `jSlotsLoop` over the 23 installed entries.
It supplies the builder with the block's three header challenges and the
draw rows from earlier accepted slots. It extends that history only after
the current slot accepts. The proof compares the first refusal or the
complete accepted slot records, ordered routed records, accumulator, and
transcript. The refusal transition identifies the exact slot and returns
before any later builder call. The installed schedule selects the input
lane at slot 21 and the output lane at slot 22.

The loop invariant supplies `priorChallenges` and `priorScalars` as the
current ordinal. The recorded definition bounds then place every hosted
index within that prefix. An empty starting accumulator and the fixed
23-entry schedule supply the claimed-array and functional-array room
needed by each step. Each accepted step grows any one claim vector by at
most 32, the ordinary functionals by at most two, and the hosted
functionals by at most one. Those bounds reserve space for every remaining
slot. The same fixed schedule leaves room for the scalar and challenge
appends and the history and completed-slot vectors.

`run_layer0` fixes all 23 certified layer-zero geometries and the deployed
`jPkR lrV2` block parameters for runs whose reached builder calls
succeed and return the measured projections. The general
`run_refines` theorem also covers builder refusals on the actual draws.

The run supplies the hash adapter and the counter range at each reached
slot. A single block-entry reserve of 819 increments can discharge the
counter conditions by accounting for 426 definition draws, 23 slot
challenges, and 370 sumcheck challenges. The current theorem takes the
individual counter conditions as inputs. The initial history contains
the three header challenges and an empty draw list.

In shipped `run_fork.rs`, `verify_one_fork` gets the block layout and
calls `decode_compact_fork`. In `run_fork_wire.rs`, that decoder reads
exactly `lay.n_slots()` proofs using the rounds, degree, and terminal
counts at each ordinal, and calls `validate_compact_fork` before
verification. The validator checks the proof count and each proof's
dimensions against the same layout. The verifier's
`argument_with_inner` in `argument.rs` iterates the trusted shape's
ordinals. The evidence wrapper represents that schedule explicitly as
the entry vector `shieldEntries`, including the definition draw counts.

## Replay

Run the [routed-slot replay](../zk60_cpu_j_slot_step/README.md) and
[captured-instance replay](../zk60_cpu_j_slot_instances/README.md)
before this record. Pass their printed evidence directories and the same
D102 tools and built formal tree.

```sh
bash results/zk60_cpu_j_slots_loop/replay.sh \
  D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_REPLAY_DIRECTORY INSTANCES_REPLAY_DIRECTORY
```

The replay runs the 22 native tests, regenerates and compares the exact
Lean extraction, and compiles and audits the loop proofs. The loop
fixtures exercise all 23 slots and verify that rejection at slot 4 keeps
the completed history at four entries and prevents the slot 5 call.
