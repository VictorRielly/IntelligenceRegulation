# D26 native terminal closure and A26 evaluator equivalence

The checked verifier now has a terminal closure for normalized block
and token plans. Equality and scaled equality read their declared
point slices. Full public tables read the main cube and B3 local
public tables read the suffix. A private table takes the next
masked terminal word. A B3 fanout folds its consecutive restricted
words with the source prefix selectors computed at the virtual
descriptor's point.
[Lean proof](D26NativeClosure661.lean)

Lean proves that the optimized A26 split returns the same canonical
word as a flat MSB-first evaluation. The parallel reduction can
combine the same row words in any order or grouping, including empty
workers. On a plan with positive sumcheck degree, the slot reader
derives the length and canonicity of its terminal point from the
actual sumcheck prefix. Switching A26 on or off preserves the
normalized slot verdict, reconstructed M value and transcript state.
[Formal certificate](D26_NATIVE_CLOSURE_661.json)

The successful scan uses exactly the same descriptor order and words
as the opening claim builder. Public tables contribute no private
claims. Only the constituent sites of a virtual table enter the
queue. Each queued claim keeps its serialized term, and the deferred
token input selection takes the same claim from this queue using the
route's row width.
[Prior claim assembly](D26_CLAIM_ASSEMBLY_639_640.md)

On the 34 retained frames, the replay checked the order of 5,900
masked terminals in 689 slots. It used real challenge points, private
terms and source-derived block recipes. It evaluated both public
paths on sparse probe tables across 1,376 full and 64 suffix table
occurrences. All 64 suffix occurrences detected reading the wrong
cube. All 32 B3 fanouts, comprising 96 terms, detected both reversal
and omission of a constituent term. The two token frames checked
their native private cursor and 17 public-path probes at their
actual main-point dimensions. The token verifier itself uses the flat
path.
[Replay certificate](D26_NATIVE_CLOSURE_662.json)

These probes do not read the trained public matrices again. The
earlier exact terminal and M audit covers the same pinned frame bytes.
The formal result assumes the normalized tables, descriptors, and
family polynomial supplied to the slot. It does not yet derive
them from every admitted Rust plan or instantiate the whole adaptive
tape correspondence and release theorem. No native proof was
regenerated and no deployment claim is made.
[Exact trained terminal evidence](D26_TRAINED_TERMINALS_570.json) ·
[Checked slot and body join](D26_SLOT_VERIFY_659_660.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_closure661.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_closure662.py
```
