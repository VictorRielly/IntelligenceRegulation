# D26 native point registers in the corrected wire runner

Block families can now derive their shared challenge points from the
reached transcript. Each block starts with empty registers. A logical
family draws its inputs, publishes its points, then resolves the registers
it uses before the next family draws. A lookup checks the logical producer,
not the physical slot number, so the rule applies inside a fused B2 slot.
The next physical slot receives the updated registers only when the
current one verifies. The family builder receives immutable point scopes
and cannot replace the live transcript.
[Lean proof](D26PointCarry687.lean) · [Formal certificate](D26_POINT_CARRY_687.json)

The key and value matmuls reuse the query matmul's token-row point. The
output projection later overwrites that scratch register with its own
row, so it cannot stand in for the original key or value coordinates.
The gate and up projections share a different row point. The score
publishes head, token and token axes in draw order. The value product
publishes token, head and head dimension, which is different from draw
order. Domain hosts and B3 pieces use the points published by their
matching logical families.

Fifteen Lean declarations check register provenance, dimensions, the
shared row constructions and the carried slot result. The registered
block runner feeds the corrected decoded M and PCS jobs, keyed opening
tape and frame commit. IN and OUT still use the checked 685 endpoint
runner. Under a shared supplied family program and canonical receipt,
the two modes return the same optional receipt and opening tape.

The retained replay derives all 736 logical block definitions' point
scopes across 32 frames. It traces 512 writes and 1,024 scoped uses back
to exact definition draws. It checks 416 final register values against
the independent table recipe. Controls cover missing producers, the
overwritten query row, a truncated query draw and the value axis order.
[Replay certificate](D26_POINT_CARRY_688.json)

This supplies the earlier point registers, not the full logical family
payloads. The scripts, admitted model data and family payload builders
remain inputs to the general runner. The replay does not recompute all
model-dependent tables, prove two distinct private receipts, or capture
external mint and query histories. Deployment remains open.
[Prior slot schedule](D26_SCHEDULE_PAIR_685_686.md) · [Corrected wire verifier](D26_WIRE_OPEN_681_682.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_point_carry687.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_point_carry688.py
```
