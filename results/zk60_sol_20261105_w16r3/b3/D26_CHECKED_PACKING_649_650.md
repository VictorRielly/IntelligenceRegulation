# D26 checked opening geometry and retained owner packing

The public key guard alone does not establish valid slice geometry. A
shifted whole-row slice can have the expected key and still fail the
assertion in the opening kernel. The checked model retains that
distinction. A successful grouping checks part arity, row bounds,
whole-row alignment, subrow windows, and equality of part keys.
Applied to native claim-constructor output, those checks imply the
evaluator's layout, given the builder's nonempty data slice list.
[Lean proof](D26CheckedPacking649.lean) ·
[Formal certificate](D26_CHECKED_PACKING_649.json)

The owner supplies the message words to both the slot evaluator and
the opening fold. Message and pad buffers have separate strides, and
the fold joins them at the same column boundary as the field matrix.
Eight Lean declarations include the offset bounds and the native
column fold identity. Together with the checked geometry, equality of
the transported ungrouped member vectors now gives canonical terminal
equality directly on the two full retained owners.
[Evaluator bridge](D26_NATIVE_EVALUATOR_647_648.md)

The source replay checked all 103 retained regular openings and 22,452
claim parts, including 2,553 subrow parts. It compared 614 representative
message and pad columns across the host chunk boundaries, totaling
877,144 modeled word reads. It also followed the retained ownership
through the carried boundaries and both sealed-input half claims. Two
negative controls had well-defined public keys but failed physical
indexing, one shifted whole row and one crossing subrow.
[Source and replay certificate](D26_CHECKED_PACKING_650.json)

The retained proof used a CPU build. A device-only path can retain only
a partial host shadow, so the same-owner proof must use its complete
logical device message or a separate correspondence theorem. No GPU
arithmetic was checked here. Shared builder descriptors, the CFS/M
chain and whole-run acceptance still need the native proof. Deployment
and concrete BLAKE3 remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_checked_packing649.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_checked_packing650.py
```
