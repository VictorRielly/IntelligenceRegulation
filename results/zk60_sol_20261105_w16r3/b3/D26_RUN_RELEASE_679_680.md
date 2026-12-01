# D26 whole-run sample tape and ideal release

The rooted verifier now produces one ordered sample tape across IN, all
blocks and OUT. Each batch is produced by the opening readers at their
reached transcript states. It carries the frame index and retains repeated
occurrences. A batch survives only if its decoded body and live trailer
commit. A wrong frame count, a refusal in any frame, or a failed final
candidate discards the entire tape, including previously accepted frames.
Lean proves that the tape's receipt projection is exactly the rooted
verifier result in both worlds.
[Lean proof](D26RunRelease679.lean) · [Formal certificate](D26_RUN_RELEASE_679.json)

For release, each history prefix supports just the leaf and ancestor calls
actually reached by its frame. The full mint catalog suffices, but the
proof does not require mint evidence for unseen positions. Under the
clean-history and reached transport premises, both runs reconstruct the
same ordered path batch. With the same prior public query plan they then
produce the same ideal receipt and cache, and an adaptive client sees
the same subsequent result. The external commit is still required.

The retained audit replays keyed leaf and node folds from the authenticated
receipt bytes. It reconstructs 37,400 ordered samples and 569,216 path
calls over 271,138 distinct addresses across 34 frames. It matches the
sample order to the rooted frame evidence, including repeats and the
last sealed-input opening. It attributes the observed path support to the
source mint schedule, including the two endpoints prepared before IN and
the previous-frame B owners. The late-refusal, uncommitted, missing-path
and future-mint controls do not release the tape.
[Replay certificate](D26_RUN_RELEASE_680.json)

The replay reconstructs the verifier's path calls and labels on one
retained receipt. It is not a raw capture of the prover's private
registration log or of external service queries. The theorem still needs
the paired native slot and opening evidence and clean histories for each
admitted execution. The deployed publication boundary and the concrete
BLAKE3 comparison remain separate obligations.
[Rooted frame proof](D26_FRAME_ROOT_677_678.md) ·
[Mint schedule](D26_MINT_HISTORY_627_628.md) ·
[Ideal public projection](D26_PUBLIC_RELEASE_629_630.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_run_release679.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_run_release680.py
```
