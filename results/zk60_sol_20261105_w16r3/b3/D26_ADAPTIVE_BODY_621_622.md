# D26 adaptive proof-body composition

The new Lean module composes the checked slot, mask and regular-opening
message rules along a public instruction schedule. Each side can supply
its next message after seeing the live transcript. On a regular or
mask opening, only the records at the transcript-selected positions
need agree. A matched refusal carries the same site even when its
private diagnostic differs. On success, the frame constructor receives
the same body bytes and live post-state, so it produces the same
staged frame and carried state for a common next boundary owner.
[Adaptive body proof](D26AdaptiveBody621.lean) ·
[Opening message proof](D26OpeningMessages617.lean) ·
[Carried frame proof](D26FrameState614.lean)

The offline checker compiled four new declarations and pinned the
existing 689-slot and 137-opening audit, plus its 34-frame and 33-seam
counterpart. These counts describe the retained native audit. The new
composition applies where local agreement has been shown. Establishing
that agreement at every admitted native prefix under the joint field
and ideal Merkle translations remains open, along with the deployed
observer and concrete-hash comparison.
[Certificate](D26_ADAPTIVE_BODY_622.json) ·
[Retained messages and framing](D26_LOCAL_MESSAGES_617_620.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_adaptive_body621.py
```
