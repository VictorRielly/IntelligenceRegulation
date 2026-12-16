# Deployed tower parameters for the joint privacy witness

Branch: `astra/seal-params`. Assigned base: `0aa44b4eb`; gated privacy delivery through `9f41dc523` is merged. The required origin main line was already contained.

`JPrivacy/AstParams.lean` supplies the challenge records and mandatory Piece C interfaces for `B1HidJoint.JDeployedB1WitnessSJ`. It constructs both deployed four-rung towers on `shdP_K`, with base coset shift 7, the executable row bits, row-major switch layouts and the exact filler counts. `towerDomain_eq_code` identifies each domain point with the executable `evalPt`. The constructors propagate each rung's `batWeight` through the next layout and construct the unmasked rounds with `tabRounds`; universal coset and honesty proofs have no caller assumptions.

`chain_coins_eq` proves equality of the entire coin type for arbitrary parameters at any fixed tower geometry. Each layout bijection forces its filler count, and induction identifies all remaining factors. `astJoint_coins_eq` and `astBlk_coins_eq` directly provide the witness's hJc/hBc type equalities, rather than only equal cardinalities.

The interface also provides endpoint opening counts 256 on all five tables, per-segment counts 256, and host coefficients matching `shdSegHosts`. The non-vacuity witness constructs both deployed towers at concrete draws and proves that replacing the source domain with zero violates the coset condition. No probability bound changes.

Consumer names are in `ZK60.Lib.SegmentRun.JPrivacy.AstParams`: `JointTowerDraws`, `BlkTowerDraws`, `HostDraws`, `astJointRung`, `astJointTail`, `astBlkRung`, `astBlkTail`, `astJoint_coset`, `astJoint_honest`, `astBlk_coset`, `astBlk_honest`, `astJoint_coins_eq`, `astBlk_coins_eq`, `astKs`, `astQs`, `astHostCoeffs`. The records are decoupled from the model's answer-vector indices. Constructing them from the actual model remains with the assembly lane. Optional tower claim identities are not part of this checkpoint.

This closes the assigned parameter interface only. The planned all-input model is superseded by the admissible-only lift below. The two-level decomposition, restricted final witness W and block-soundness hF remain with their assigned owners; no final protocol seal is claimed.

## Validation

Focused check `astra-open-params-c3` PASS, guard `40fd4486b92e`: 3 seconds, 3.94 GiB, zero diagnostics, all 16 printed public theorems use only the standard three axioms. Development c1 had three elaboration errors; c2 passed with one style warning; c3 corrects that warning.

Full `astra-open-params-g1` PASS: 2,242 source modules without placeholders, 1,425 owned typed non-vacuity witnesses, main axiom audit 2,158 modules / 66,460 declarations, standard three only. The additional J4/J5 audits passed (64 / 140 declarations). Two existing raw-corpus inputs were absent and their checks were skipped, not passed.

Gate output SHA-256: `dc13a5bd6adbd88c1b13db826a05ee9ba2c59773f2cb040bd1215188efa73f1e`.

Gated module SHA-256: `0ea4c65f27857e54e307127f0d7fc6114bd6c557ed57a89c45ec6cf38f20eb66`. The module and root import were frozen through the gate and checked against their pre-gate hashes before commit. Root imports are committed separately. The gate receipt and focused-check logs are retained in the untracked drafts directory.



## Admissible-only joint-model lift

The coordinator accepted the independent refusal-model review and assigned the remap lemma on this branch. `JPrivacy/AstAdmJoint.lean` provides `oneStep_of_admModelJ` and `zk_within_target_of_admShapeJ`. Both use the unchanged `B1HidJoint.fs_stepJ`; the model's input is the admissible subtype. The actual protocol handles refused inputs directly through constant refusal and the stand-in's preservation of admissibility. The proof covers an empty admissible subtype without adding a nonemptiness premise.

The generic joint error, cardinality denominators, count budgets, and numerical target conclusion are unchanged. The concrete deployed protocol already proves the two generic protocol conditions; no new final caller premise is introduced. The original all-input witness is unchanged. The privacy owner constructs a new restricted witness and its deployed theorem, and the bridge owner adapts the final seal in a new file.

The non-vacuity fixture has four Boolean-pair inputs, including two admitted and two refused inputs, and a hidden query indexed by a uniform eight-way coin. Its singleton hit has probability 1/8 and the post-receipt one-query error evaluates to 1/4. The fixture instantiates the remap's protocol and counting premises. A failure control changes the refused branch to reveal the second input bit and proves that constant refusal then fails.

Focused `astra-open-admjoint-c8` PASS, guard `ea8e870f8127`: 3 seconds, 4.12 GiB, zero diagnostics. Full `astra-open-admjoint-g1` PASS: 2,243 source modules, 1,426 owned typed non-vacuity witnesses, 2,159 main axiom-scope modules / 66,468 declarations, standard three axioms only. J4/J5 audits passed (64 / 140 declarations). The same two archived raw-corpus inputs were absent and skipped; the advisory stage was disabled by the coordinator wrapper. Source and root hashes were frozen throughout the gate. The independent review and exact generic interface are retained in the untracked drafts directory. This checkpoint does not construct the final deployed witness or claim the protocol seal.

Gate output SHA-256: `a3678f36e37b333775984909996dba488cdf905c75f7a102ae88b78bf1565178`. New module SHA-256: `38ce6bf0de4613236650848788a703347f0872670987ea9097764b5e56d80a4b` (400 lines). The new declaration-name scan found no collisions outside the module, excluding the required namespace-owned non-vacuity names.
