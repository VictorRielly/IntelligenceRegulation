# Proposed serial CPU forward NTT driver

The proposed Rust driver takes a dense row of exactly `2^log` field
coefficients in natural order. It returns the same number of polynomial
evaluations in natural order, at the powers of the forward root.
`CpuNttDriver.proposed_forward_evaluates` proves this for canonical
inputs when `log ≤ max_log ≤ 32` and `max_log < usize::BITS`.

The driver uses the checked bit-reversed slot calculation, forward
twiddle construction, and general-width butterfly bodies. It reads the
dense source in bit-reversed order, merges every adjacent pair of groups
into a fresh buffer at each width, then reads the sole final group.
`proposed_forward_refines` checks that the extracted loop maintains
the same width, number of groups, and group contents as the Lean
iteration. The evaluation claim uses `CpuNttAllStages.forward_evaluates`.

The canonical-input condition means every coefficient word is below the
field modulus. Successful reads by the checked `wire.rs::Reader::fp`
supply this bound and reject out-of-range words. Direct construction of
the public `Fp(u64)` newtype needs the same bound from its caller.
For a lane assembled from sparse decoded terms, preparation starts from
canonical words and uses `Fp.add_canon` for the accumulated coefficients.
The dense-driver theorem takes that prepared row as input.
[Checked field reader](../zk60_wire_field_reader/README.md)

The released CPU path selects extension-field lanes, scatters sparse
entries, and updates the row in place under Rayon. Connecting it to
this proof requires accounting for the caller's lane and scratch
preparation, proving the equivalent disjoint in-place group writes,
and matching the fused tile-local stages and ordered cross-tile
schedule.

## Replay

```sh
bash results/zk60_cpu_ntt_driver/replay.sh /path/to/d102-aeneas-spike /path/to/built/formal
```

The replay verifies the formal-model sources and toolchain pins, rebuilds
the Lean model, runs the Rust examples, regenerates the Lean driver
byte for byte, and audits both driver theorem axiom reports under the
shared guard. The Rust checks cover a four-point row, an eight-point
row using a larger twiddle table, and a singleton.

For a negative control, change `groups[2 * j + 1]` to
`groups[2 * j]` at [driver.rs](rust/src/driver.rs#L23).
The four- and eight-point outputs then differ from their expected
values, and the Lean merge-loop proof rejects the changed group read.
