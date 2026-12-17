# Salted SUV input binding

This packet discharges the binding input requested by the coordinator for the SUV production-readiness assembly. The base is `777305035` on `claude/seal-red`. The implementation adds `JRunSoundClosure/AstBindS.lean` on `astra/seal-bind`.

`AstBindS.jDeployedSUV_binding` proves `Binding (classifyModelP R) (jDeployedShieldProtocolSUV ...) εsTarget` for every query budget, with the deployed salted radius-768 input opening. Its inputs are the protocol construction parameters and their existing run-validity proofs. It adds no binding, soundness, freshness, or privacy assumption.

The deterministic step intersects the two opening sets and applies the existing row-code uniqueness theorem. A fixed-column reduction reuses `PlaneCommit.atCol` and `SaltedMerkleEnc.merkle_binding`, charging `q + 2 * (depth + 1)` queries. The union bound charges all `N` columns, then fits the existing target bound. At J, the radius premise is `2 * 768 + 256 + 256 ≤ 2048`, and the tree depth is 11. Refused statements are excluded by the opening definition. The output side uses the protocol's unit hidden output.

The fixture uses a one-column plane with two distinct admissible values. The same binding event has a concrete member and positive random-oracle probability, and its proved upper bound is strictly below one. Increasing the fixture radius violates the code-distance premise.

The single-file check `astra-suv-bind-c6`, guard `83a442f51550`, passed with child and guard exit zero. The binding theorem and non-vacuity witness depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The full gate `astra-suv-bind-g1` passed. Its output SHA-256 is `475ebf3298eb25f5bbfa5986b9fb2ca316a7b952ccbbe1975fcc1b8a74445e2c`. The source SHA-256 is `1aceed35f7aaf3895184cd6eb695a45ca1e03becad5f2cb4e371c9f43524382d`.

NONVACUITY OK: 1371 owned, typed witnesses. AXIOMS OK: 2104 modules, 63687 declarations, only propext / Classical.choice / Quot.sound. The declaration and J4/J5 corpus checks passed. Two absent raw W16 fixture inputs and the advisory stage were skipped under the established gate configuration.

Integration is pending. The coordinator reviews the packet before the reduction lane merges it and supplies the binding field to the seal. Completeness, knowledge soundness, and privacy have their own outstanding lane inputs.
