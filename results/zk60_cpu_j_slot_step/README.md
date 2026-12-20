# CPU routed J slot · 4-E2

The extracted routed slot refines the installed Lean `jSlotStep`. The slot
keeps the builder's successful definition after the transcript draws and
uses it for the route check, shared verification, and terminal walk.
`BuilderAgreesOnDraws` states the adapter relation for the words returned
by this invocation's extracted draw loop.

The route check happens before the schedule checks. For an active lane on
slot 21 or 22, the private-table subsequence must contain exactly one table
of that lane and none of the other lane. The shared verifier retains its
order of refusals. After verification, each private table consumes its
own term. The selected table emits a record with its single data slice,
cube log, scaled coefficient, point, mask coefficient, and terminal
value. Each remaining table pushes the ordinary claim at that table's
commitment. The step compares the first refusal or all accepted fields,
including the slot record, accumulator, ordered records, and transcript.

`SlotRoutedStep.step_refines` compares the extracted step with the Lean
transition at matching native block parameters. `output_project` uses
the already certified endpoint projection to transfer that equality to
the installed block parameters, whose lists route every endpoint
definition. `installedRoutesMatch` gives both native route flags for each
installed block. The native adapter still needs the definition, geometry,
and capacity evidence at the shared-step boundary. Census validation and
insertion consume the emitted record list at the stage boundary.

## Replay

Run on the D102 macOS arm64 toolchain with the built Lean 4.34.1 formal tree
and the offline Cargo cache used for the preceding slot records.

```sh
bash results/zk60_cpu_j_slot_step/replay.sh \
  D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY OFFLINE_CARGO_HOME
```

The replay checks the pinned shared proof sources and extraction tools,
regenerates both exact Lean files, and checks the proof chain and axiom
reports. Native fixtures exercise selected slot 21, an ordinary slot 20,
a route refusal before the schedule check, and a malformed record refusal
after verification. The duplicate-claim control adds the selected
terminal to the ordinary accumulator and must fail the selected-slot
fixture.
