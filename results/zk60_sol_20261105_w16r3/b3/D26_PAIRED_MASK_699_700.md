# D26 paired native mask opening fields

One equivalence now transports the regular and CFS tapes through the
native M pad tape at the same reached challenges. The proof builds
canonical coefficient rows in the native order (constant, product
coefficient, then powers by round), proves that the native decoder
recovers the input tape, and derives the complete Gamma and evaluation
ledger from the source's initial-sum and host equations. It preserves
the actual slot records, every ordered M functional and its weights,
the full M product and proximity polynomials, and the sampled column
words. Those equalities feed the native checked reader when the two
executions have common rooted path support at the sampled positions.
[Lean proof](D26PairedMask699.lean) · [Formal certificate](D26_PAIRED_MASK_699.json)

The replay builds an absolute field preimage of the retained M packet
for each of the two modeled CFS tapes from step 698. It fits the
retained coset samples by changing only the reserved A pads. A
polynomial vanishing on the fixed message positions leaves the
canonical CFS prefix and zero tail untouched. The replay computes B
from the full product polynomial, verifies its required zero sum, and
computes U from the full proximity polynomial. Both modeled
executions reproduce the exact archived coefficients and sampled
columns, including repeated sample indices in their original order.
Across all 34 frames, both fits reproduce 4,284,416 field-packet bytes,
including 69,632 polynomial words and 8,704 ordered columns at 8,453
distinct frame-local positions. Reusing the old pads with a changed
CFS prefix changes sampled words on every frame.
[Replay certificate](D26_PAIRED_MASK_700.json) · [Paired slot records](D26_PAIRED_WIRE_697_698.md)

The two fits are constructed at already reached challenges and use
per-slot polynomial models. They do not recover either original
producer tape, regenerate commitment roots or paths, or construct
two complete admitted private witnesses. Native regular opening
transport and the M result must next be assembled into the same
whole-receipt fibre, with common rooted support and authenticated
registration timing. Concrete BLAKE3, the deployed gate, and actual
service-side histories remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_paired_mask699.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_paired_mask700.py
```
