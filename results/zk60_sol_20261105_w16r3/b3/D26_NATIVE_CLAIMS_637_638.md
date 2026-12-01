# D26 sparse guard and dense native claim weights

The native masking guard reads only the row weights it needs, while
the PCS builds a dense row vector. Lean now proves that both compute
the same canonical `Fp2` words for each part and for each complete
claim. The result covers a subrow, a whole-row or multirow evaluation,
an empty-point sum, and zero weights outside the slice. It connects
the executable guard and PCS models, which previously exposed
separate row-weight interfaces. [Lean proof](D26NativeClaim637.lean) ·
[Five checked declarations](D26_NATIVE_CLAIM_637.json)

The grouping guard, including its refusal of mixed part keys, factors
through the ordered native keys of each part. Given the same ordered
keys for two lists of nonempty claims, one successful group guard
gives both native openers the same group counts. With the same
entering transcript they also draw the same ordered member and
proximity replies. The result is for the grouping guard, not a claim
that every arithmetic admission or determinant guard succeeds.
[Earlier ordered grouping and fold proof](D26_GROUPING_635_636.md)

An independent sparse expansion reconstructed the weights from the
retained claims across all 34 T128 frames and 103 regular openings.
It compared 50,069,145 part-row weights and 13,454,195 complete
claim-row weights. The retained receipt contained 22,452 parts in
5,934 claims, including 3,168 whole-row sum parts. A small control
also covered the empty-point subrow branch, which did not occur in
the retained receipt, and rejected a claim with mixed part keys.
[Source and row comparison certificate](D26_CLAIM_WEIGHTS_638.json)

The proof starts with canonical, structurally admitted parts and an
equal public part-key signature. It does not yet prove that arbitrary
native witnesses construct those parts from matching transcript
prefixes. The full native command correspondence, deployed observer
and concrete BLAKE3 comparison remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_claim637.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_claim_weights638.py
```
