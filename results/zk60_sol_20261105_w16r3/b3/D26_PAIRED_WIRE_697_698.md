# D26 paired slot wire at exact native terminals

The conditional CFS transport now produces the same native slot record on
both sides. The proof constructs the canonical scalar, evaluates every
round at the verifier's native nodes, and emits the ordered terminal
words. It derives equality of the scalar and round nodes rather than
requiring equal received wire fields. Equal ungrouped PCS member vectors
give the ordered terminal word equality when both words read the
corresponding native claims. The theorem allows different initial sums
and round coefficients and preserves the ordered M functional values.
The same reached verifier consumes the two records identically,
including its routed claims, mask rows, transcript, and refusals, even
when the closure mode changes. This last comparison fixes the reached
public definition and incoming carry.
[Lean proof](D26PairedWire697.lean) · [Formal certificate](D26_PAIRED_WIRE_697.json)

The replay recomputed the exact native terminal polynomials from the
retained trained statement and verifier, then built different per-slot
polynomial backgrounds and fit a reversible CFS correction at every
reached challenge. It regenerated all 689 scalars and 41,974 native round
nodes across 10,741 rounds on all 34 frames. In both modeled conditions,
the target slot bytes and all 992 ordered M values matched the retained
receipt. This compared 777,008 slot bytes, including 5,900 terminal
words taken from the receipt. The exact
source-ledger replay rechecked the 8,704 M column occurrences. Reusing the
wrong condition's correction changed round bytes in 33 frames, and moving
one terminal closure changed the independently derived M target in every
frame.
[Replay certificate](D26_PAIRED_WIRE_698.json) ·
[Exact verifier source ledger](D26_MASK_LEDGER_691_692.md)

The constructed polynomial backgrounds are per-slot models, not two
globally consistent native witnesses or fresh receipts. Matching
terminal claims and honest source round identities across arbitrary
admitted witnesses is still needed. The next algebraic join must serialize
the transported CFS coefficient tape into exactly the row inventory
consumed by M, then transport the M pads and carry that result into the
complete receipt fibre. Neither the deployed observer nor raw mint or
query provenance is established here.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_paired_wire697.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_paired_wire698.py
```
