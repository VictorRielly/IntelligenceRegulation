# Captured routed J slots · 4-E2

These three theorems instantiate the routed-step refinement with the
compact layer-zero capture, the shipped schedule and the installed
`jPkR` parameters. Slots 21 and 22 emit exactly one input and output record
respectively when accepted. Slot 20 emits no record. All three instances
carry the native compact geometry through the endpoint projection to
the installed `jSlotStep`, including its exact first refusal or complete
accepted result.

The machine bounds come from the verified capture and the fixed
schedule. The hypotheses describe a successful native builder return
with the recorded projections, its agreement with the model on the actual
draws, the hash adapter, and the incoming run capacity. The instance keeps
these conditions explicit in the theorem signature.

## Replay

Run the [whole-slot replay](../zk60_cpu_slot_whole_step/README.md) and
[routed-slot replay](../zk60_cpu_j_slot_step/README.md) first. Each prints
its evidence directory. Supply both directories to the instance replay
with the same D102 tools and built formal tree.

```sh
bash results/zk60_cpu_j_slot_instances/replay.sh \
  D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY SHARED_REPLAY_DIRECTORY ROUTED_REPLAY_DIRECTORY
```

The script checks the capture hashes and routed extraction against the
pinned records and regenerates the geometry certificates. It compiles the
installed instances and verifies their axiom reports.
