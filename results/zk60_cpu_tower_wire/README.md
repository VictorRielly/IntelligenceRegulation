# Native main-opening decoder correspondence

`SlotVerify.TowerWire.decode_refines` connects the serial native
`tower_wire.decode` to the installed `decodeTower` with
`LeafRuleProver.firstDecodeR lrV2`. The equation includes refusals and preserves
all returned fields. It accepts every represented input wire at the stated
public geometry; it does not assume that parsing or verification succeeds.

The proof covers both version strings, little-endian length framing, canonical
base and extension words, folds, the shared ordered first-position header,
compact A/H payload extents, both original expansion calls, the interleaved
native A/H column reader, the two later-rung readers, the complete BASE packet,
and every trailing-byte guard. Repeated positions remain ordered and repeated.
The paired reader is related to the model's two-list parse without assuming
that the returned lists already match. Allocation bounds come from actual
successful byte cuts and represented input-slice capacity.

The remaining inputs are the existing `HashAgrees` interface, the named 64-bit
platform, exact public native/model geometry pins, supported depths at most 30,
and public first-column capacity bounds. First A/H depths must agree. The
public geometry facts are discharged by the installed configuration in the
caller. The hash implementation itself is not proved by this record. The
final result does not add a caller premise about positions, successful reads,
ordered lists, payload lengths, or an accepted proof.

The native source is a serial adapter of the pinned `FirstWire::decode`,
`get_fold`, `read_body`, `TowerWire::decode`, `LaterWire::read`, and `read_base`
paths identified by `reference-pins.json`. It reuses the published compact
expansion proof and concrete string adapter. The replay rejects unproved
axioms and accepts only `propext`, `Classical.choice`, `Quot.sound`, or subsets.

The ten native fixtures exercise field order, repeated positions, canonical
refusals, payload extents, each truncated prefix, both version strings and
trailing-byte refusals. A small keyed-BLAKE3 first-opening fixture checks valid
expansion with repeated positions; these fixtures do not establish production
proof validity or throughput. Two deliberately incorrect implementations must
fail the corresponding Lean equations: swapping extension-word coordinates
and swapping the returned A/H column fields.

Run the pinned fresh replay with the translator bundle, a built formal
checkout, a successful mask-column replay, and its offline Cargo cache:

```sh
bash replay.sh D102_TOOLS BUILT_FORMAL MASK_COLUMNS_REPLAY CARGO_CACHE
```

The runner checks tool, reference-source, model and prerequisite pins, runs the
ten native fixtures, freshly extracts the decoder and unchanged frame-reader
prerequisite, rebuilds the complete listed Lean closure, and checks both
functional regression controls. All work is serial under the shared resource
guard. The terminal receipt is recorded in `EVIDENCE.json` after completion.
This decoder correspondence does not close the later verifier join, installed
configuration proofs, whole-block verifier or a performance claim.
