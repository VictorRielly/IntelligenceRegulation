# D26 slot-sourced mask opening check

The corrected wire runner's M opening takes its sum target from the
accepted slots. The target is not seeded from the opening's own `q`
coefficients. The reached sumcheck supplies `fin` and the mask multiplier
`c`. The source terminal expression supplies `P`. Each evaluation row
then has value `(fin − P) / c`. Standalone sum rows precede their slot's
evaluation row, and host sum rows come last. A host sum row retains the
earlier private slots' identities and coefficient-scaled weights.
[Lean proof](D26MaskLedger691.lean) · [Formal certificate](D26_MASK_LEDGER_691.json)

The Lean proof traces an emitted row back to its actual prefix check,
table scan and host resolution. It gathers those rows across registered
block slots, projects the native theta-weighted sum, and connects the
result to the decoded M reader with the physical slot count. A wrong
sum target refuses at the first M check. The theorem uses the supplied
checked source family programs and does not prove all of them derive
from arbitrary admitted private executions.

The replay complements the earlier guarded 570 audit. It regenerates
the terminal polynomials using the retained source recipes and a
single-row integer evaluator for the trained public arrays. For all
224 matrix slots, a direct two-point contraction matches the separately
folded 690 result, terminal product and mask residue. It derives the 992
ordered functional values and weights from 689 slots and 10,741 decoded
sumcheck rounds. Those functionals drive the corrected M reader on all
34 frames, including all 8,704 ordered column occurrences. The reader
checks authentication and both M equations and reaches the recorded
next transcript state in every frame. The earlier 656 replay used the
prior audited `q` sum and verified the rest of this same window.
[Fresh replay](D26_MASK_LEDGER_692.json) · [Prior audited terminals](D26_TRAINED_TERMINALS_570.json) · [Prior M reader](D26_MASK_VERIFY_655_656.md)

Changing a slot value or moving the deferred host rows changes the
early sum decision. Changing a host weight while keeping the summed
values unchanged passes the sum gate but fails the authenticated
column product. None of these refusals returns a post-state. The
replay covers the retained receipt without a fresh native proving or
verification process. The existing regular PCS audits remain separate.
The next join is to feed the emitted regular claims into those checks
starting at this exact M post-state. General private witness transport,
actual mint and query histories, and deployment remain open.
[Prior regular opening audit](D26_REGULAR_OPENINGS_579.json)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_mask_ledger691.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_mask_ledger692.py
```
