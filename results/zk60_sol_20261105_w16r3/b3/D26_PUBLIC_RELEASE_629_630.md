# D26 public cache through receipt publication

Lean now connects the two staged verifier histories to the same public
receipt and oracle cache. The histories can register different private
addresses. If they start with the same public cache and make the same
external queries with shared fresh candidates during staging, their
public caches agree before publication. Matching sampled field values
and shared positional tapes then give the same ordered verifier batch
across the receipt's trees. The modeled verifier uses the two clean
registration histories. [Proof](D26PublicRelease629.lean) ·
[Ten checked declarations](D26_PUBLIC_RELEASE_629.json)

On successful publication, an already-public answer keeps its value.
For a released address not yet public, the first positional label in
the batch wins. Further releases at that address keep the same cached
answer. The table formula needs only address presence in the private
table and does not use the label stored there. It therefore still holds
if an earlier collision changed that stored label. This is a fact about
the shadow cache, not agreement with the real oracle after a conflict.
A refused verification or a closed publication gate leaves the public
cache unchanged. [Private registration premises](D26_MINT_HISTORY_627_628.md)

From the same receipt outcome and cache, a client driven by prior
replies makes the same subsequent queries, sees the same replies,
and ends with the same public cache when its fresh candidates are shared.
Private conflict flags can differ without appearing in this shadow
projection. The earlier first-conflict argument is still what limits
the comparison with the real oracle. [First-conflict proof](D26_DEFERRED_MERKLE_588_594.md)

The executable check covered 171,882 bounded cache and release cases,
each followed by five adaptive queries. It included repeated releases,
stale private labels, and different hidden conflict flags. Removing a
required mint or changing the first release label changed the visible
result. Two separate synthetic filesystem attempts also published the
same 36 allowlisted files through the existing local gate while keeping
different owner and diagnostic files private. A late failure and missing
status returned the same refusal without changing either earlier receipt.
[Finite and filesystem certificate](D26_PUBLIC_PROJECTION_630.json)

This is the ideal observation step and a local gate control, not a
deployed privacy claim. Arbitrary native field and command correspondence,
the deployed worker and transport boundary, and the concrete BLAKE3
comparison remain open. [Local native boundary evidence](D26_PRIVATE_VERIFICATION_595_598.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_public_release629.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_public_projection630.py
```
