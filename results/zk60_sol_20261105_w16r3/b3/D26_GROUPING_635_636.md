# D26 native claim grouping and weight order

Lean now connects the public column keys to the grouping order used by
the native PCS guard and opener. Groups appear in first-encounter order.
Each group contains exactly the claims with its key, in their original
order. Changing private claim payloads while keeping the ordered keys
does not change group widths or the draw schedule. This establishes the
ordering from a common list of native keys instead of taking a common
group partition as a separate premise. [Lean proof](D26Grouping635.lean) ·
[Eight checked declarations](D26_GROUPING_635.json)

The guard clone and opener both draw one lambda per member in group
order, then one proximity weight per row. The proof identifies the
concatenation with one transcript prefix, including the ordered oracle
addresses, replies and post-state. Separately, multiplying the row
weights by each lambda before folding gives the same result as weighting
the member folds afterwards. That identity applies to every message and
pad coordinate and connects the native combined weights to the prior
canonical field wire projection.
[Canonical field wire proof](D26_NATIVE_FIELD_WIRE_631_632.md)

The source-linked replay recovered the partitions in all 103 regular
openings of the 34 retained T128 frames. It matched 5,934 member weights
in 1,511 ordered groups and 146,195 proximity draws. The guard clone
and live opener agreed on all 152,129 prefix addresses and replies, and
the subsequent absorbed field-vector digests matched their wire bytes.
Each of the 34 H openings ended with a singleton empty-tail sum group.
The replay also preserved claim order at the 33 seams and at the
deferred input. Controls exercised 364 small key lists and rejected a
missing guard reply. [Source and replay certificate](D26_GROUP_DRAWS_636.json)

The proof takes the native column keys and each member's row weights
as inputs. It does not derive them from arbitrary admitted native
witnesses or establish the full CFS and adaptive receipt
correspondence. Deployment and the concrete BLAKE3 comparison remain
separate. [Public key and guard evidence](D26_PUBLIC_FIELD_GUARDS_599_603.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_grouping635.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_group_draws636.py
```
