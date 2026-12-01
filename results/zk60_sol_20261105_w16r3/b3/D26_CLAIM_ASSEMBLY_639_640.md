# D26 native slot claims and deferred routing

The block and token claim builders now share a checked constructor.
The row width, private-table descriptor and main and extension
challenges determine the data slices, reserved pair, column points
and coefficients. The masked terminal supplies the claim value only.
Lean proves that every emitted part has the same column key as its
reserved pair when the source slice geometry is aligned. This covers
the explicit row-width override used for the deferred selector.
[Lean proof](D26ClaimAssembly639.lean) ·
[Claim assembly certificate](D26_CLAIM_ASSEMBLY_639.json)

The slot model skips public tables and expands a B3 virtual table into
its restricted descriptors in native order. With the exact terminal
count, it consumes a word for every private descriptor and preserves
that order. Per-commitment routing preserves the claim parts, and the
deferred route holds the last input claim. The pinned OUT source
restricts that route to a vacant holder and exactly one input claim.
IN likewise retains exactly one token-half claim. OUT opens the
original input owner with the token claim first and selector second.
[Carried boundary and endpoint order](D26_FRAME_STATE_613_616.md)

For two slots with the same normalized descriptors and challenges,
the grouping guard and opener draw schedule agree even if the masked
terminal values differ. This supplies the earlier part-key premise
from the source-shaped constructor. It does not assert equality of
the values that the arithmetic verifier checks.
[Native claim weights and guard](D26_NATIVE_CLAIMS_637_638.md)

The retained replay reconstructed 5,900 emitted claims with 19,284
parts in 689 slots across 34 frames. It expanded 32 B3 fanouts into
96 restricted claims. Changing every masked terminal value in this
reconstruction changed only the emitted claim values. The separate
H sum claims accounted for the other 34 claims. Both deferred
endpoint halves used the original input owner's row geometry.
[Source and replay certificate](D26_SOURCE_CLAIMS_640.json)

The descriptor schedules were reconstructed for the retained receipt.
Arbitrary native executions still need a proof that their builders
produce the same normalized descriptors at corresponding admitted
prefixes and that the field transports preserve the required terminal
values. The deployed observer and concrete BLAKE3 comparison remain
open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_claim_assembly639.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_source_claims640.py
```
