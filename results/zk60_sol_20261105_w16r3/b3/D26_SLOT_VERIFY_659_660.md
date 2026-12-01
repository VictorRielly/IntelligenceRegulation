# D26 checked slot and joined verifier body

The native slot check after public definition and batching now has a
typed reader. It reconstructs the hosted claim, checks the ordered
sumcheck rows, and refuses zero CFS or degenerate extension challenges.
Lean proves that a successful slot emits the canonical native proof
words and leaves exactly the body's live transcript. It also connects
the verifier's recovered mask word to the field evaluation used by M.
Equal masked coefficient polynomials give equal canonical round
records at the native sample nodes. Canonical scalars and terminals
then give the same full slot record.
[Lean proof](D26SlotVerify659.lean) · [Formal certificate](D26_SLOT_VERIFY_659.json)

The checked slot, M, and regular PCS readers now compose in the same
receipt-selected acceptance theorem. If tape transport supplies the
local witness in each direction on the path emitting a proposed
receipt, the accepted fibers are equivalent. On uniform finite
tapes, this gives the same distribution of accepted receipts and of
the single visible refusal. Different receipts can use different
tape bijections. The theorem does not require matching private
diagnostics or unreachable states.
[Checked M](D26_MASK_VERIFY_655_656.md) ·
[Checked regular PCS](D26_PCS_VERIFY_657_658.md)

The replay re-executes the hosted claims and sumcheck tests of all
689 slots in the 34 retained T128 frames. It checks 24,238 transcript
requests, 10,741 rounds, 41,974 canonical node words, and the wire
positions of 5,900 masked terminals. An independent coefficient
evaluation agrees with the verifier at both the nodes and the live
challenge. Each slot reaches the next native read. The last slot
reaches its checked M window, and the last checked PCS read reaches
the recorded frame post-state. The replay uses the earlier exact
terminal and opening certificates for the same pinned bytes. It
does not reconstruct the trained terminal closures a second time.
[Replay certificate](D26_SLOT_VERIFY_660.json) ·
[Exact terminal evidence](D26_TRAINED_TERMINALS_570.json)

Eight adapter controls each at ingress, the first transformer block,
and egress confirm that refusals expose no successful slot state. The
zero mask and degenerate extension controls inject the corresponding
field condition into the local check. The others change the plan,
term count, hosted reference, round count, row length, or row sum.
The malformed hosted reference is an internal plan fault in the model,
not a proof input the native wire can select.

The remaining obligation is to derive the per-read premises for
arbitrary admitted native builders, including B3 restricted tables
and fanout closures, and connect that result to the actual release
observer and shared hash history. This is a conditional observation
theorem and an accepted-trace replay, not deployment or a concrete
BLAKE3 privacy comparison.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_slot_verify659.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_slot_verify660.py
```
