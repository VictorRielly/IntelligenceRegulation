# D26 positional owner registrations for paired M openings

The Lean proof compiles a roster of complete level-order Merkle catalogs
into keyed registration batches. Given the positional correspondence
of a decoded path, membership in the roster supplies its registrations
by the relevant owner deadline. The compiler covers current owners,
predecessor boundaries, and statement commitments prepared in the
prelude. A registration-only history is clean exactly when its
addresses are distinct and absent from the prior private and public
tables. Shared position salts and labels make the two worlds'
combined ideal catalog a function even when their private column
digests differ. Under matching rooted footprints and public output,
the compiled catalogs give the same staged observation.
[Lean proof](D26OwnedCatalog701.lean) · [Formal certificate](D26_OWNED_CATALOG_701.json)

The executable replay constructs complete ideal M registration batches
for both modeled field tapes from step 700. For each of 34 owners it
encodes all 4,096 columns, computes the native keyed column digests,
and uses the actual retained labels and salts on the disclosed
frontier. Hidden position labels are assigned in the ideal model.
The histories each have 278,494 registrations. They differ at
130,811 unopened leaf addresses, but both reproduce the archive's
same 113,152 ordered path lookups and 44,763 released addresses.
Their mints are present before verification. The modeled publication
cache stays unchanged until commit, and both histories then expose the
same path entries. Removing a sampled mint refuses, while querying a
hidden address in advance falls outside the clean coupling.
[Replay certificate](D26_OWNED_CATALOG_702.json) · [Fitted M fields](D26_PAIRED_MASK_699_700.md) ·
[Retained owner deadlines](D26_TRAIL_RELEASE_695_696.md)

This checks constructed ideal histories, not captured producer or
service logs. The full producer-facing regular PCS catalogs are not
constructed in the replay. It uses the already verified regular
opening context from the retained receipt. The shared oracle on
hidden inputs is not a claim about real BLAKE3. Complete admitted
private witnesses and deployment are still open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_owned_catalog701.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_owned_catalog702.py
```
