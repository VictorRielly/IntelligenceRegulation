# D26 typed terminal expressions and B2 equality lowering

A structural test on the terminal expression now justifies the two B2
weight placements. Each top-level term must have exactly one selected
equality in its wrapper and none in its inner factors or shared nodes.
Lean proves that scaling the selected equality words therefore produces
the same canonical Fp2 value as weighting the family result once. This
includes the zero-weight case. The scan-level proof also keeps the
ordered private words, the remaining cursor and any refusal unchanged.
[Lean proof](D26NativeIr665.lean) · [Formal certificate](D26_NATIVE_IR_665.json)

The typed public-factor test discharges the zero-endpoint premise of the
extension-round recurrence. For the ordinary CFS round, affine folded
table cells and the expression's computed degree bound suffice to recover
the same polynomial from the verifier's stored samples. The four sealed
token arms are represented by three explicit graphs. Their degree is at
most three, and they vanish when their public mask value is zero. The
signed output Boolean graph is deliberately excluded from B2 equality
lowering because it also has a term independent of the equality input.

The retained replay checks all 689 physical slots in 34 frames. Each
structural degree fits the header, with strict slack in seven slots.
Every slot vanishes at its public-zero endpoint. The audit checks 1,472
block family expressions and 320 family-mode cases covering the 160
weighted B2 families in both lowering modes. It separately checks all four
changed sealed token arms. Synthetic controls fail on a missing public
factor, a missing or duplicate selected equality and a degree overflow.
[Source and replay certificate](D26_NATIVE_IR_666.json)

The replay uses source-derived recipes with arbitrary public coefficients
at the retained shapes. It pins the Rust weight-placement, terminal and
sealed token arms, and the same raw frames as the previous exact audit.
It reads no model matrices, performs no trained recontraction and does
not establish correspondence for every admitted Rust builder input.
The next join starts at `b3_features::pieces` and `B::for_f_piece`.
The three public piece prefixes determine the local table log, row
alignment and equality suffix before the table reader runs. Lift those
facts through `B::finish`, do the corresponding cursor check for the
sealed token accessors, and then attach the typed expressions to the
reached verifier and release gate.
[Previous physical plan join](D26_NATIVE_PLAN_663_664.md) ·
[Exact trained terminal evidence](D26_TRAINED_TERMINALS_570.json)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_ir665.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_ir666.py
```
