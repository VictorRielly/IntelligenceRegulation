# D26 publication from the accepted opening trail

The compiled wire runner now supplies the rooted path evidence used by
the publication model. Acceptance of a block or endpoint is enough to
derive the root of every reached column path, using the registered
evaluator's vector-width law. The release theorem no longer takes
path-root equality as a separate premise for an accepted candidate.
[Lean proof](D26TrailRelease695.lean) · [Formal certificate](D26_TRAIL_RELEASE_695.json)

The owner sets the required mint epoch. M, A and H use the current
frame. A boundary opening uses the previous accepted frame's owner.
Both statement endpoints use the prelude. Given a clean raw history
whose owner prefixes contain the exact keyed labels, those mints supply
the publication model's support. A successful candidate publishes its
output only when the external commit is true. These history conditions
are premises, not claims that the service recorded the required mints.

Fourteen Lean declarations cover accepted roots, owner timing and
observational equality. Two accepted candidates can have different wire
inputs, private traces, traversal order and repetitions. With the same
released value, the same set of typed path addresses, compatible clean
histories and the same external query plan and commit, the modeled public
cache and subsequent adaptive observations agree. Every path label is
computed by the common keyed hash, so the address set determines the
first published label. If the released value is the raw receipt, equality
of that value is still a premise. The theorem does not construct a
coupling that supplies these equalities across private executions.

The replay joined all 137 openings in the 34 continuously verified frames
to the prior exact keyed replay. It recovered 569,216 ordered leaf and
node calls at 271,138 distinct addresses and excluded all 37,400 column
calls. The epoch inventory includes 34 M owners, 68 current A/H owners,
33 predecessor boundary owners and two statement owners. The controls
reject a boundary label first registered in the checking frame, a
statement label not registered in the prelude, and wrong or missing
labels. A reordered and repeated release packet has the same footprint.
Late refusal and an absent external commit leave the prior cache intact.
[Replay and epoch inventory](D26_TRAIL_RELEASE_696.json) · [Continuous closure](D26_CONTINUOUS_CLOSE_693_694.md)

The inventory records required support reconstructed from the retained
receipt. It is not a full producer mint log or a record of actual
external queries. The controls exercise the model. Real history
provenance, the distinct-witness coupling, the deployed publication gate
and concrete BLAKE3 comparison remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_trail_release695.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_trail_release696.py
```
