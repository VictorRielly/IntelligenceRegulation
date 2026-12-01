# Held-out W16R3 Merkle disclosure

The independent audit rebuilt all 137 commitment roots from the 34 freshly verified frames of the held-out Llama 3 8B T128 receipt. It read the public receipt only and used the pinned BLAKE3 worker with the typed wire layout from the source census. It authenticated 34 A, 34 H, 34 M, 33 interstage B and two endpoint commitments. It checked repeated openings byte for byte, reconciled siblings with recomputed children, and matched each B root carried from the preceding stage and each endpoint root in the statement. A second run reproduced the certificate. [Receipt validation](D78_TRAINED_8B_EXACT_DRAW_VALIDATION_502.md) [Reproduction](audit_trained_merkle_disclosure506.py) [Machine-readable certificate](D78_TRAINED_MERKLE_DISCLOSURE_506.json)

| Count | Held-out receipt |
|---|---:|
| Leaf positions | 3,387,392 |
| Inner-node positions | 3,387,255 |
| Column requests | 37,400 |
| Distinct opened columns and salts | 36,982 |
| Repeated column requests | 418 |
| Unreleased leaf salts | 3,350,410 |
| Disclosed roots of maximal unopened subtrees | 197,200 |
| Inner-node positions whose child pairs can be reconstructed | 234,045 |
| Remaining inner-node positions | 3,153,210 |

The opened leaves and maximal unopened subtrees partition each tree. The digest of a frontier subtree is visible, while the receipt supplies no child pair for an internal node at that frontier. For a tree of depth $d$ with $Q$ requests, at most $\sum_{j=0}^{d-1}\min(2^j,Q)$ inner positions can lie on an opened path. Summing this cap for the typed commitments gives 265,223 for any index choices at this shape. The cap comes from the source geometry and applies independently of the observed 234,045. [Source draw census](D78_TRAINED_8B_WHOLE_RUN_DRAW_CENSUS_488.md)

## Conditional ideal-oracle budget

Use the shadow experiment from 410 with independent uniform leaf salts and digest labels, fresh owners for all three streams, independent leaf and node oracles, a shared column oracle, and complete receipt release at the prescribed times. The address and label accounting uses all $L=3{,}387{,}392$ leaf positions and $D=6{,}774{,}647$ leaf and inner positions per attempt. For $R$ attempts, allow at most $q$ external queries to each of the leaf and node oracles over the entire experiment. If the first premature query to a hidden address guesses an independent unreleased salt or child label, those two terms total at most $RDq/2^{256}$. Accidental equality between tree labels and external outputs at distinct addresses contributes at most $2RDq/2^{256}$. Salt-pair and digest-pair collisions give the remaining terms. [Shadow experiment](D78_COMPACT_ADAPTIVE_LIFT_410.md)

$$
\frac{\binom{RL}{2}+\binom{RD}{2}+3RDq}{2^{256}}
\;\le\;R\,2^{-147},\qquad R,q\le 2^{64}.
$$

Lean checked the arithmetic for a single world. Charging both real-to-shadow hops gives $R\,2^{-146}$ for these terms. The audit authenticates the public Merkle geometry of one complete native receipt. The ideal bound still requires the hidden-address independence and first-conflict argument under the service's exact release, refusal and oracle semantics. The full accepted field law and a concrete BLAKE3 reduction remain open. [Lean arithmetic](TrainedMerkleBudget507.lean) [Axiom audit](TrainedMerkleBudget507.log) [Ideal generator accounting](D78_TRAINED_IDEAL_GENERATOR_ADDRESSES_504.md)
