# First tower scalar replay

`TowerFold.replay_scalar_refines` relates the extracted Rust adapter to the
first tower's scalar computation. The relation covers the accepted transcript
and target, message and geometry refusals, the source and mask roots, the
ordered round challenges, and the resulting transcript. The transcript starts
with the parent digest and a fresh counter.

`TowerFold.native_installed_scalar` fixes the first rung geometry and consumes
the accepted source claim batch shape already returned by `ClaimBind`. The
counter bound follows from the installed seven-round geometry. Hash evaluation
uses the existing `HashAgrees` interface.

The adapter corresponds to `Geometry::transcript` and the scalar part of
`Geometry::replay_first` in the pinned native verifier and the row-fold scalar
functions listed in `PINS.json`. The checked endpoint is the scalar result and
transcript before the W2 binding and ordered old-column positions.

Run the offline replay with the pinned extraction tools, built model tree, and
cached Cargo registry.

```sh
bash replay.sh D102_TOOLS BUILT_FORMAL OFFLINE_CARGO_HOME
```

The replay rebuilds the adapter and runs two native fixtures. It checks the
extracted Lean files against their byte pins, checks the proof modules and
axiom reports, and replaces two Rust operations independently to confirm that
the corresponding Lean proofs reject those changes.
