# D26 checked regular PCS verifier read

The regular PCS verifier now feeds the same checked body model as M.
For claims with nonempty, agreeing part keys, Lean proves that the native
admission grouping and the live PCS grouping yield the same ordered
cohort widths. Both groupers preserve first occurrence. The clone guard
therefore checks the live opener's member draws and proximity pair,
but its result is an error or Unit, never a new live state. The live
opener starts at the entering state again. The transcript proof also
covers a sample count that does not fill its last four-word draw.
[Lean proof](D26PcsVerify657.lean) · [Formal certificate](D26_PCS_VERIFY_657.json)

Canonical group and proximity bytes determine the exact native words.
For matching claim records and these matching clear vectors, it is
enough that the two executions agree on the sampled column occurrences
and the shared ideal positional salt, path and root. The checked read
returns matched results, including when admission or PCS verification
refuses. An accepted read has the native verifier's live post-state.
This proof does not require equality of unsampled columns.
[Prior M verifier read](D26_MASK_VERIFY_655_656.md)

The replay starts at the checked M state and follows all 103 regular
openings in the 34 retained T128 frames, ending at the deferred input
opening. It reconstructs 152,129 paired clone and live draws, checks
the determinant and the absence of zero member
coefficients, and binds every absorbed clear vector and sampled column
to the earlier checks on those same bytes. The guard's post-state
cannot substitute for the live entry in any of the 103 openings.
The live trace contains 160,917 requests and 28,696 ordered sampled
column occurrences.
The replay also rehashes the first path of every opening and verifies
that a changed sibling fails. Twenty-three scripted controls cover
early zero coefficients, dependent proximity weights and proximity
row bounds.
[Replay certificate](D26_PCS_VERIFY_658.json) ·
[Earlier arithmetic certificate](D26_REGULAR_OPENINGS_579.json) ·
[Earlier Merkle certificate](D26_TRAINED_MERKLE_540.json)

The replay joins the earlier field and Merkle verdicts to the same
frame and cursor. It does not rerun the full PCS field arithmetic.
The Rust verifier computes column checks in parallel and surfaces the
first returned error in list order. This work matches values and
outcomes, not timing or interleaving. The rest of the native run still
needs a proof that arbitrary admitted builders reach the shared claim
and opening premises, and that the full acceptance and refusal fibers
match at the release boundary. Deployment and the concrete BLAKE3
privacy comparison remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_pcs_verify657.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_pcs_verify658.py
```
