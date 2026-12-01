# D26 reachable prefixes and native frame schedule

Lean now restricts the receipt-selected tape permutation to an equivalence
of the accepted fibers using only the prefixes reached in each direction.
For a proposed receipt, an execution that emits it must have a matching
execution on the translated tape. The inverse check starts from the other
side’s accepted execution. Taken together, those checks give exact receipt
membership. Unreachable transcript states and private refusal sites of
executions outside the proposed receipt’s fiber are irrelevant to this
argument. Four declarations compiled using the preceding local body and
frame proofs. [Lean statements](D26ReachableBody623.lean) ·
[Axiom check](D26_REACHABLE_BODY_623.json)

An offline interpreter also checked all 34 frames of the retained T128
receipt against their selected replies. It lowered the body into setup
absorbs and draws, slots, M openings, regular openings, and wire writes.
The distinction matters at the roots. H precedes M in the wire, while the
transcript absorbs M and draws the setup challenges before it absorbs H.
The interpreter checked the complete input of each of 358,773 body and
clone requests. The original run header contributes the remaining seven
requests in the earlier 358,780-request audit. The replay matched all
191,517 live draws and 37,400 selected positions, the per-frame transcript
state and wire digest, and the final deferred input opening.
[Body schedule certificate](D26_BODY_SCHEDULE_624.json) ·
[Earlier fixed-reply audit](D26_FIXED_RESPONSE_553.json)

The replay rejected a changed slot scalar, a changed position-tag reply,
and a missing or extra trailer reply. It used the previously pinned inputs
to the geometry calculation, since the historical audit also referenced a
decision log that has changed. It compared the reconstructed outputs with
the full archived replay. The native check covers this retained receipt.
For the formal privacy result, the field and ideal Merkle transports still
need to establish the two reachable-prefix premises for arbitrary admitted
witnesses. The deployed observer and the concrete hash comparison remain open.
[Local message audit](D26_LOCAL_MESSAGES_617_620.md) ·
[Field and receipt transport](D26_JOINT_RECEIPT_TRANSPORT_577_587.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_reachable_body623.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_body_schedule624.py
```
