# Native BASE verifier correspondence

This record connects the proposed serial Rust BASE check to the installed
`verifyBaseR lrV2` model. The final receipt in `EVIDENCE.json` identifies the
fresh extraction, native fixtures, Lean compilation and functional regression
controls that were checked together.

`SlotVerify.TowerBase.verify_refines` gives the exact observed result, including
refusal, for every represented batch and proof. Its inputs are an abstract
hash implementation satisfying the existing `HashAgrees` interface, the
configured data/mask key pins, the named 64-bit platform, code log at most 32,
width/pad bounds at most `2^32`, and local transcript-counter room. Startup
itself establishes the W4 role, row counts and batch-width checks; these are
not acceptance assumptions in the final theorem. Fixed deployed-configuration
pins and the enclosing fresh-child counter bound belong to their caller.

The proof covers the original geometry and canonical-word guards, all four
startup absorbs, the one-draw zero policy, both message absorbs, ordered index
sampling, the terminal dot product, both authenticated two-word columns at
every sampled position, and the original generator response. Repeated
positions remain in their original order. The published salted/keyed
`authenticateR lrV2` correspondence is reused unchanged.

The generator proof preserves zip-dot length, coefficient order, the native
evaluation point and the pad factor. Arithmetic remains the existing field
implementation. All printed proof closures use only `propext`,
`Classical.choice` and `Quot.sound`, or subsets.

The eleven native fixtures include a small keyed-BLAKE3 zero-column example
with valid paths, separate data/mask keys, equality to an independently
replayed transcript and refusal of a modified column. Additional explicitly
non-cryptographic mock fixtures check early refusals, original repeated
positions, both paths and the 31 BASE counter increments at 120 positions.
These are functional fixtures; they do not certify a deployed production
proof or establish performance. Two source mutations must be rejected by the
intended correspondence theorems: a changed root label and returning the
incoming transcript instead of the final transcript.

Replay with the pinned translator bundle, an already-built formal checkout,
a successful `zk60_cpu_mask_columns` replay, and its offline Cargo cache:

```sh
bash replay.sh D102_TOOLS BUILT_FORMAL MASK_COLUMNS_REPLAY CARGO_CACHE
```

The runner checks source/tool/model pins, freshly extracts the Rust, rebuilds
the complete listed Lean closure, and checks both regression controls under
the shared resource guard. It does not run a timing experiment. This component
does not close the main-opening decoder, later-rung join, configuration pins,
or the whole block verifier.
