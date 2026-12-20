# CPU serial slot step · 4-E1 composition

The extracted Rust `slot_step::step` refines the Lean block verifier's
`slotStep`. The builder adapter is an input to the theorem.
`BuilderAgrees` uses `DefinitionMatches` to state that the adapter returns the
same definition or refusal as `P.define` on the same slot, history, and
transcript draws. Its data relation covers the ordinal, dimensions, table order
and contents, claim table metadata, hosted coefficients, kind, and the
interpretation of the polynomial by the captured IR. The deployed Rust
builder's proof of this relation is separate work.

`SlotVerify.Whole.step_refines` compares the exact extracted result, including
the model's first refusal, or the complete accepted slot record, updated
accumulator, and final transcript. The proof runs the definition draws, checks
the scheduled ordinal, private table count and hosted kind, walks the private
shapes and public lengths, and calls the previously checked serial core and
accumulator. The accumulator updates include the ordered ordinary and reserved
claim parts, sum and evaluation functionals, separate host functionals, and
challenge and scalar appends. The core theorem supplies the verifier's stopping
transcript. The model's whole-step refusal contains its reason.

`BuiltDefinition` restricts the geometry and capacity requirements to the
actual successful native builder return and its corresponding Lean definition.
`step_refines_captured` obtains the static bounds from the recorded geometry of
that return. It derives the counter after the definition draws, the number of
terminal words, the split of the challenge vector, and capacity for challenge
and scalar appends. `RunRoom` carries the incoming transcript space, previous
slot counts, and spare room in the current claim and functional vectors.

## Captures

The previously pinned production capture covers all 26 block calibrations.
This replay re-creates its 52 original layout files and separately adds size
and index evidence. Lean checks 46 certificates for the two layers that have
kernel proofs, layers 0 and 2, with all 23 slots in each. For each slot it checks
the verifier geometry, accumulator offsets and dimensions, kind, scheduled
shape, and terminal count. The three whole-step instances in
`SlotWholeExamples.lean` use layer 0 slots 0, 3, and 2 for private, standalone,
and host respectively. Those instances fix the native schedule, exact draw
and terminal counts, and the installed model's block parameters with the
shipped endpoint row log. Their capture interface requires a successful builder
return with the recorded projections on this run, alongside builder and hash
agreement and the incoming run bounds.

The compact native capture uses 14 for the A/H row log and 12 for the endpoint
row log. This evidence models the shared, ordinary claim update with those
sizes. The installed J route decision and ordered block loop are subsequent
refinements.

## Replay

Run on the D102 macOS arm64 toolchain with the built Lean 4.34.1 formal tree
and an offline Cargo cache containing the pinned native crate dependencies.

```sh
bash results/zk60_cpu_slot_whole_step/replay.sh \
  D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY OFFLINE_CARGO_HOME
```

The guarded replay checks the pinned sources and tool binaries, regenerates
the layout observations, runs the 17 native Rust tests, compares both exact
extraction outputs, and checks the complete Lean proof chain and its axiom
reports.
