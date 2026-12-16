# Deployed tower parameters for the joint privacy witness

Branch: `astra/seal-params`. Assigned base: `0aa44b4eb`; gated privacy delivery through `9f41dc523` is merged. The required origin main line was already contained.

`JPrivacy/AstParams.lean` supplies the challenge records and mandatory Piece C interfaces for `B1HidJoint.JDeployedB1WitnessSJ`. It constructs both deployed four-rung towers on `shdP_K`, with base coset shift 7, the executable row bits, row-major switch layouts and the exact filler counts. `towerDomain_eq_code` identifies each domain point with the executable `evalPt`. The constructors propagate each rung's `batWeight` through the next layout and construct the unmasked rounds with `tabRounds`; universal coset and honesty proofs have no caller assumptions.

`chain_coins_eq` proves equality of the entire coin type for arbitrary parameters at any fixed tower geometry. Each layout bijection forces its filler count, and induction identifies all remaining factors. `astJoint_coins_eq` and `astBlk_coins_eq` directly provide the witness's hJc/hBc type equalities, rather than only equal cardinalities.

The interface also provides endpoint opening counts 256 on all five tables, per-segment counts 256, and host coefficients matching `shdSegHosts`. The non-vacuity witness constructs both deployed towers at concrete draws and proves that replacing the source domain with zero violates the coset condition. No probability bound changes.

Consumer names are in `ZK60.Lib.SegmentRun.JPrivacy.AstParams`: `JointTowerDraws`, `BlkTowerDraws`, `HostDraws`, `astJointRung`, `astJointTail`, `astBlkRung`, `astBlkTail`, `astJoint_coset`, `astJoint_honest`, `astBlk_coset`, `astBlk_honest`, `astJoint_coins_eq`, `astBlk_coins_eq`, `astKs`, `astQs`, `astHostCoeffs`. The records are decoupled from the model's answer-vector indices. Constructing them from the actual model remains with the assembly lane. Optional tower claim identities are not part of this checkpoint.

This closes the assigned parameter interface only. The all-input model, two-level decomposition, final witness W and block-soundness hF remain with their assigned owners; no final protocol seal is claimed.

## Validation

Focused check `astra-open-params-c3` PASS, guard `40fd4486b92e`: 3 seconds, 3.94 GiB, zero diagnostics, all 16 printed public theorems use only the standard three axioms. Development c1 had three elaboration errors; c2 passed with one style warning; c3 corrects that warning.

Full `astra-open-params-g1` PASS: 2,242 source modules without placeholders, 1,425 owned typed non-vacuity witnesses, main axiom audit 2,158 modules / 66,460 declarations, standard three only. The additional J4/J5 audits passed (64 / 140 declarations). Two existing raw-corpus inputs were absent and their checks were skipped, not passed.

Gate output SHA-256: `dc13a5bd6adbd88c1b13db826a05ee9ba2c59773f2cb040bd1215188efa73f1e`.

Gated module SHA-256: `0ea4c65f27857e54e307127f0d7fc6114bd6c557ed57a89c45ec6cf38f20eb66`. The module and root import were frozen through the gate and checked against their pre-gate hashes before commit. Root imports are committed separately. The gate receipt and focused-check logs are retained in the untracked drafts directory.

