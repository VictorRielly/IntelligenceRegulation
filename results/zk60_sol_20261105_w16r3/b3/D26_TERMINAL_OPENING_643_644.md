# D26 terminal equality from the regular opening transport

The regular and H opening laws preserve each claim's clear row vector
before the protocol combines members with batching coefficients. This is
stronger than preserving the batched vector. Apply the column weights to
one member vector and it gives that member's masked terminal. The same
tape equivalence that preserves the sampled columns and proximity vector
therefore preserves the member terminal. For H it also preserves the
separate zero-sum view, even though the ordinary H evaluations can read
the amended zero-sum rows. [Lean proof](D26TerminalOpening643.lean) ·
[Formal certificate](D26_TERMINAL_OPENING_643.json)

The Lean bridge uses the native claim constructor and column stencil.
It derives the reserved-pair read from the same tail, including the
within-row offset for subrows. It then reads the ordinary and H opening
views as native ungrouped row folds under the stated row partition and
weight equations. Together with the recurrence proof, equality of those
folds gives equality of the actual canonical terminal words whenever the
native evaluators read the stated matrices.
[Terminal recurrence](D26_NATIVE_TERMINALS_641_642.md) ·
[Earlier tape and sample proof](D26_JOINT_RECEIPT_TRANSPORT_577_587.md)

The pinned-source audit evaluated two synthetic matrices at each of the
5,900 retained sites in 34 frames. It covered 19,284 parts, including
851 subrow sites and 5,049 whole-row or multirow sites. A nonzero
correction to the reserved pair preserved each ungrouped vector and
reproduced the terminal through the native recurrence. A two-member
control kept the batched vector fixed while changing both member values.
[Source and executable certificate](D26_TERMINAL_OPENING_644.json)

The audit does not recover private rows or simulate an entire paired
receipt. The remaining native proof must derive these row partitions,
weights, and evaluator reads for arbitrary admitted builders, and join
them to the CFS round and host equations, M transport, and acceptance.
Deployment and the concrete BLAKE3 comparison remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_terminal_opening643.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_terminal_opening644.py
```
