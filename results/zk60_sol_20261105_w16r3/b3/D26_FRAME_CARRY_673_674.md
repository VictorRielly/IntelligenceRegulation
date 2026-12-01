# D26 frame carry, opening roster and release positions

Lean now runs the next public slot definition from the previous
verified carry and live transcript. A matching local result passes
the complete accumulator, transcript and serialized slot bytes to
the next slot. The frame closes M with the live terms first and the
hosted Gamma terms last. The regular H opening appends one value-zero
sum claim. A split B3 helper contributes paired real and imaginary
slices for all three physical pieces to that same claim.
[Lean proof](D26FrameCarry673.lean) · [Formal certificate](D26_FRAME_CARRY_673.json)

The sealed IN frame holds the sole tokens claim and forwards its
outgoing boundary claims. Each block verifies the previous outgoing
claims before the current incoming claims and carries the tokens
claim unchanged. OUT checks that last boundary and its output
endpoint before opening the sealed input with `[tokens, selector]`.
The sealed structural guard checks the half bit, reserved rows and
point tails. Lean proves that reversing an accepted pair fails the
half-bit guard. The common PCS guard still checks that there are
exactly two column groups.

Those assembled lists feed the checked native M and regular PCS
readers. The proof collects Merkle requests at the exact ordered
positions reached by those readers, including repeated positions.
It drops the entire sample list on refusal. A successful candidate
passes that list to the ideal release gate. Under the reached field
and sampled-column agreement, authenticated mint and shared public
query-history premises, the two runs have the same release and
adaptive observation.

The retained replay covers 34 frames, 992 ordered M functionals
and 103 regular openings containing 5,934 claims. It reproduces
the grouped challenge order of those claims, one last H sum per
frame, 33 boundary closes and one final sealed input opening.
The sampled tape contains 37,400 opening occurrences in verifier
order. Controls reject a missing or reversed sealed half, and the
equal-tail case in the wider bucket. This replay joins prior
authenticated field and path checks on the same bytes rather than
running the matrix or PCS arithmetic again.
[Replay certificate](D26_FRAME_CARRY_674.json)

The remaining obligation is to instantiate the paired definition,
field, path and history premises for arbitrary admitted native
receipts across the full run, including the hash and deployment
boundary. The new theorem uses a common final frame judge. The
retained audit checks the native trailer positions, but the theorem
does not itself translate every native decoder and trailer.
[B3 source and carry](D26_B3_SOURCE_671_672.md) ·
[Native PCS reader](D26_PCS_VERIFY_657_658.md) ·
[Ideal release gate](D26PublicRelease629.lean)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_frame_carry673.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_frame_carry674.py
```
