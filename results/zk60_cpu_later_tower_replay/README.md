# Serial W2 and W3 tower replay

`TowerLater.replay_later_refines` relates the proposed native transition to
`replayR lrV2` for every represented proof and both outcomes. A successful
transition carries the complete next batch and the stated bound on child
transcript draws. The `replay_to_base` fixture uses different data roots for
W2 and W3 and checks the resulting weights, target, and counter.

`TowerLater.installed_later_chain_refines` composes the two transitions at
`laterChainR lrV2` with a BASE continuation that matches `verifyBaseR`. The
proof uses the checked first rung's bound of 628 draws, followed by at most
319 and 278, leaving room for the 31 draws in BASE. The verifier's hash
interfaces and installed transition shapes enter as explicit hypotheses.

`TowerContext.child_parent_refines` checks the child context derived from
the parent digest and W3/W4 geometry. `TowerContext.absorb_terminal_refines`
checks the final outer absorbs of the child's state and draw count.
`TowerFold.first_at_bound_batch_refines` connects a batch with certified
source terms to the first native replay and retains the child's draw bound.
The raw wire decoder and the complete native tower are separate endpoints.

## Replay

Use the successful evidence directories for the published Merkle
authentication, CPU NTT driver, all-stages NTT, single NTT stage and first
tower replay. The later replay verifies the prerequisite's original
extraction digests and Lean source bytes, reuses its compiled proof
modules, extracts the new Rust entry points, then rebuilds and audits the
later proof modules. The two generated Rust declaration files normalize
only absolute dependency paths in source comments.

```sh
bash replay.sh D102_TOOLS BUILT_FORMAL OFFLINE_CARGO_HOME \
  AUTH_REPLAY NTT_DRIVER_REPLAY NTT_ALL_STAGES_REPLAY NTT_STAGE_STEP_REPLAY FIRST_REPLAY
```
