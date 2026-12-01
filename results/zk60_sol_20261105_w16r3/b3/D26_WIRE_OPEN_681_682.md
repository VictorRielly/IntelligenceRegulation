# D26 decoded opening witnesses and M slot-count correction

The wire-backed verifier now passes the M and regular PCS packets decoded
from the receipt straight to the executable checks. The packets supply
the original field vectors, indices, column words, salts and siblings.
The carried claim plan supplies their order and owners. A block still
checks against the predecessor B root, and OUT uses the two distinct
statement endpoint roots. There is no separately supplied opening record
that the verifier might accept in place of the decoded bytes.
[Lean proof](D26WireOpen681.lean) · [Formal certificate](D26_WIRE_OPEN_681.json)

**Correction to the earlier rooted adapter.** In steps 677 and 679, the
rooted schedule used the wire column height where the executable M
checker expects the physical slot count. The decoder's height is correct.
It is twice the slot count plus four. Using the height as the count
applies that formula twice and rejects canonical nonempty M columns.
Step 681 proves this mismatch and uses the slot count in the replacement
runner. The earlier formal certificates remain archived, but do not
establish native acceptance for their old schedule. Their retained wire,
root and path replays did not use that mistaken count.

Successful M and PCS checks determine the exact reached index sequence
and live post-opening transcript, subject to the native counter and
geometry bounds. Each accepted column's keyed digest, salted leaf and
bottom-up node calls are computed from that column alone. Lean proves
that the path fold reaches the expected root. The replacement frame
runner uses these decoded closures and commits only after the live
trailer check. With reached paired slot transport and a common receipt,
both runs return the same whole-run candidate and ordered opening tape.

The retained replay lowered 34 M and 103 PCS packets on 34 frames. It
matched all 37,400 selected occurrences to the authenticated paths.
All 34 frames refuse the legacy width. A noncanonical field word and a
reordered column selection are refused by the additional controls. The
audit joins existing native arithmetic and authentication evidence on the
same bytes without rerunning the native prover or PCS arithmetic.
[Replay certificate](D26_WIRE_OPEN_682.json)

The paired slot transport and public verifier context still have to be
instantiated for arbitrary admitted runs. The next join is from the
corrected wire runner's keyed path tape to the clean mint/query histories
and ideal release theorem. The deployed publication boundary and concrete
BLAKE3 comparison remain separate.
[Prior rooted runner](D26_FRAME_ROOT_677_678.md) ·
[Prior ideal release](D26_RUN_RELEASE_679_680.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_wire_open681.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_wire_open682.py
```
