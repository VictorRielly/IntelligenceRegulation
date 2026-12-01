# D26 typed terminal values at the reached verifier

The four changed sealed-token arms now run through the constructed
slot plan rather than requiring an opaque terminal callback. Lean
checks that the plan passes its structural guards under the public
shape and route conditions. An accepted sumcheck prefix supplies the
main point and exact terminal count. The checked scan then consumes
all the terms in construction order. Canonical terminal inputs give
canonical table reads, so the typed graph has the **same Fp2 word**
as the direct Rust formula, not just the same decoded field element.
[Lean proof](D26TypedReach669.lean) · [Formal certificate](D26_TYPED_REACH_669.json)

When field transport supplies equal scalar, round and terminal fields
from canonical records at a common reached state, the sealed-arm
readers satisfy `CheckedPair.slot`. The typed and direct paths,
even with different A26 modes, return the same full carry. This
includes the transcript, recovered M evaluation and claims. The
IO-s route has exactly one held input claim at the sealed owner's
row width and does not add it to the ordinary OUT accumulator.

For B3, Lean proves that a physical forest scan agrees with the
ordered scans of its contiguous local ranges, including early
refusal and the private cursor. Each source-shaped local range can
carry a typed graph, which the forest evaluates on that range's
value slice and combines with the corresponding inverse lift.
This composition theorem is parametric in the local graphs.

The replay fills those ranges with the exact retained public folds
and private terminal words, compiling the source-derived FZC
recipes into sparse graphs. It independently reconstructs 32
physical B3 terminal values from 96 local graphs. The aligned
product shift is 16 on the retained profile. Using the base scale
instead changes every forest terminal, as does omitting the lift.
The four sealed-arm values reproduce separately. In total the
replay records 36 exact terminal words and their recovered M
evaluations using the accepted sumcheck final values.
[Replay certificate](D26_TYPED_REACH_670.json)

This run reads the pinned public activation calibration vectors
and group IDs, not matrix weights. It does not recontract the
trained matrices, independently repeat the M/PCS opening checks,
or establish that the entire two-world transport exists. The next
join is to derive the concrete B3 graph correspondence in Lean,
thread matching carries into the reached M and PCS readers, and
then use the public-release gate on those reached runs.
[Constructor extents](D26_NATIVE_EXTENTS_667_668.md) ·
[Earlier full terminal and M check](D26_TRAINED_TERMINALS_570.json) ·
[Public release gate](D26PublicRelease629.lean)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_typed_reach669.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_typed_reach670.py
```
