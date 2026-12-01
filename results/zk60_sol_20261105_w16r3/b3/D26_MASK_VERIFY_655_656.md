# D26 native M verifier read

The sampled M view now reaches a checked body instruction. The Lean
adapter builds the native opening record from the canonical product
and proximity words and the actual fields at the transcript-selected
columns. It takes each salt and bottom-up path from the shared
position tape. Equality at the selected occurrences is sufficient.
There is no equality premise for unsampled columns. If the functional
records and the entering tagged transcript also agree, the executable
M checks return matched reads, including when both refuse.
[Lean proof](D26MaskVerify655.lean) · [Formal certificate](D26_MASK_VERIFY_655.json)

The adapter proves the native byte preimage for every absorb and
squeeze in the M prefix. It identifies the theta reply and the
ordered proximity coefficients, then matches the 64 index draws to
the body's 256 indices without dropping repeats. If the native-word
verifier accepts, its returned transcript is the same state that
the body passes to the next instruction. The proof assumes a bounded
counter and uses the same hash function on both sides. The prior
coefficient and tape transport provides the field equalities the
adapter consumes.
[M coefficient and tape transport](D26_NATIVE_M_653_654.md)

The replay runs the source-shaped M verifier across all 34 pinned
T128 frames. It checks 3,724 complete transcript requests, ordered index words,
each sampled column's keyed path, and both field equations at all
8,704 column occurrences, including 251 repeated occurrences.
Each accepted M state is the one observed
at the next native read. The exact combined value in the early
product-sum check is taken from the earlier exact-terminal audit,
which checked that value against the same pinned frame. The replay
does not run the trained terminal evaluator again.
[Replay certificate](D26_MASK_VERIFY_656.json) ·
[Exact terminal audit](D26_TRAINED_TERMINALS_570.json)

Ten controls each at ingress, the first block, and egress verify the
first refusal and expose no successful post-state. They cover
polynomial lengths, the combined sum, column count, index and extent,
path length and authentication, product, and proximity. The last
two inject a wrong field evaluation after the transcript draws to
isolate those branches. The path test also injects both field faults
and confirms authentication fails first.

This closes the local M read under the stated field and shared-label
premises. It does not prove that every admitted native builder reaches
those premises, or that all other reads and the complete acceptance
and refusal observations match. Deployment and the concrete BLAKE3
privacy comparison remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_mask_verify655.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_mask_verify656.py
```
