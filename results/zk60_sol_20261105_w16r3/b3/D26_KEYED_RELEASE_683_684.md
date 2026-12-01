# D26 keyed path calls into ideal release

The corrected wire verifier now has a bridge to the ideal release model.
A leaf call uses the leaf key and a message containing the column digest
followed by the salt. A node call uses the node key and the left and
right child digests.
Lean checks both directions of this codec when the two keys differ.
It also proves that the distinct column key is outside the path namespace,
even when a column's byte length equals a path preimage's length.
[Lean proof](D26KeyedRelease683.lean) · [Formal certificate](D26_KEYED_RELEASE_683.json)

The ideal checker reads the exact leaf and bottom-up node addresses from
the decoded receipt columns, including repeated occurrences. When those
addresses have their recorded labels, the ideal check returns the same
batch or refuses at the same root mismatch as the native fold. The check
needs no labels beyond those in the opening and its queried path calls. Encoding the
ideal batches reproduces the corrected verifier's keyed path tape,
excluding one column call per occurrence, when the frame keys match
the run's checked profile.

Raw registration and query commands project to the typed namespace.
A mint in the checking frame's history prefix supplies the exact label
for that call. Projecting a shared raw query plan preserves order and
repeated addresses. Given clean projected histories and the reached slot
transport, the corrected verifier has the same ideal release and adaptive
Merkle observation on both sides. Authenticated paths with the required support
do publish when the external commit is true. A refused candidate leaves
the earlier public cache alone.

The retained replay joined 569,216 keyed leaf and node calls across
34 frames to 271,138 distinct typed addresses. It checked child order and
the root from each decoded sibling sequence, preserved all repeated calls,
and excluded 37,400 column calls. The controls cover equal preimage bytes
under different keys, other hash namespaces, malformed path lengths and
mixed query order.
[Replay certificate](D26_KEYED_RELEASE_684.json)

This replays the retained verifier, not a raw log of all private registrations
or live service queries. The required raw mint prefixes, clean projected
histories and shared external query plan are still premises in the formal
comparison. Paired private slot transport for arbitrary admitted runs,
the deployed gate, and the concrete BLAKE3 comparison remain open.
[Corrected decoded opening runner](D26_WIRE_OPEN_681_682.md) ·
[Ideal cache projection](D26_PUBLIC_RELEASE_629_630.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_keyed_release683.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_keyed_release684.py
```
