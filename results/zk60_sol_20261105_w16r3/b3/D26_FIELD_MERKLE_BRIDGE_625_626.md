# D26 sampled fields and ideal Merkle release

The adaptive body no longer needs to assume equality of complete opening
records. With the same entering transcript, field messages, and ideal
positional salt and label tape, it is enough for the serialized column
values to match at the indices actually selected. The selected salt and
the bottom-up sibling labels then agree. This supplies the local reader
premise for both regular PCS and M openings. No equality of unsampled
column values or their leaf addresses is needed.
[Lean proof](D26OpeningBridge625.lean) · [Axiom check](D26_OPENING_BRIDGE_625.json)

The same premise gives equality of ordered genuine verifier openings and
of their leaf and ancestor call batches, keeping each repeated occurrence.
The worlds can have different private mint catalogs. If each world has
minted its own tree and agrees with its own comparison oracle, both
verifiers return that same batch. The external commit gate is separate.
[Private verification and staging](D26_PRIVATE_VERIFICATION_595_598.md)

The retained T128 check joined the body replay and the verifier on the
same 34 pinned frames. It matched the ordered index and authentication
digests at all 137 openings. A root-down bit walk recovered the same
siblings and sides as the verifier's bottom-up index walk on all 37,400
leaf requests and 531,816 ancestor steps. The 386 repeated occurrences
kept equal value, salt and path bytes. An altered repeated value and
a reordered occurrence were both refused by the join's controls.
The final frame included the carried B tree and checked the deferred
input after the output tree. The separate regular field audit joined on
role, order and sample counts for 103 openings and 450,888 fold checks.
[Retained occurrence certificate](D26_OCCURRENCE_JOIN_626.json) ·
[Regular field audit](D26_REGULAR_OPENINGS_579.json)

This joins opening agreement to verification in the ideal model. It
does not yet derive equal serialized fields and sampled values at every
reached native prefix, establish the required mint premises there, or
show that the deployed observer and concrete BLAKE3 realize the ideal
comparison. The retained receipt checks are evidence for the recorded
geometry and order, not an all-witness proof.
[Reachable-prefix proof](D26_REACHABLE_BODY_623_624.md) ·
[Ideal first-conflict comparison](D26_DEFERRED_MERKLE_588_594.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_opening_bridge625.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_occurrence_join626.py
```
