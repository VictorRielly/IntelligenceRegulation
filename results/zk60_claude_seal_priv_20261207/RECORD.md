# Privacy lane record: discharging `JDeployedInterleavedDagData` at profile J

Branch `claude/seal-priv`, base `aafaeb40c`. Ruling D108 (2026-12-07): profile J (`w16b6j-dev-v1`) is not sealed;
the premises of the conditional assembly must be discharged. This lane takes audit item 4 / step 6
(`results/zk60_claude_seal_audit_20261207/README.md`): construct `W : JDeployedInterleavedDagData` at J.

Paths below are under `formal/ZK60Formal/` unless they start with `results/`.

## 1. Inventory (step 1)

`JDeployedInterleavedDagData` (`Lib/SegmentRun/JPrivacy/JDeployedSeal.lean:213-252`) has the same fields as
`JDeployedDagFSWitness` (`JDeployedProductionReady.lean:61-107`) with `ord := jStageInterleavedOrder`.
`jDeployed_verdictWitness_of_dag` turns it into `JVerdictNativeFSWitness` (`ShieldProtocolBridge.lean:149-217`),
which `jVerdictNativeFS_zkL_and_sem_d63` uses for `ZeroKnowledgeL` / `SemanticHidingL`.

| Field | What it asks | Gated lemmas that prove it or part of it | Status at J |
|---|---|---|---|
| `pOC`, `hrun`, `hbd` | an oracle computation equal to the deployed `prove`, at most `jZKShape.qp` questions | none for the prover; `JHonest/RetainedFrontierOC.lean` covers verifier-side expand/decode only | unproved; feasible only with a memoizing OC (the prover re-runs its verifier: `ProverTower.proveLater` calls `replay`, `produceJointTower` calls `jointVerifyX`) |
| `FM`, `hk`, `hP` | an `FSModel` with exactly `jZKShape.pts = 243,629,886` points whose `prove` is the deployed `prove` for every oracle | none; only the 7-point toy `foldTower2Model` (`J194TreeMerkleGraphBridge.lean:937`) | unproved. `jZKShape.chain = 225,280` is a cap (`Schedule.lean:221-235`, `jChainCap`), not the prover's transcript count, so an exact-`k` model must pad with dummy chain points |
| `hnone_out` | inadmissible inputs give `(none, .error ())` for every value vector | `jDeployed_inadmissible_refuses` (`WireVerifyHEndpointBridge.lean`) for `prove` | follows from a suitable `FM.out`; design choice |
| `ks`, `qs`, `hc` | opening counts, per-segment Level-2 query counts, host coefficients | none pinned to J | free parameters; must match the deployed prover (audit item 5, configuration unpinned) |
| `D1` | `JNativeL1Data` for every value vector and verdict (`NativeSourceAndTrace.lean:191-220`) | the law lemmas that consume it: `jNativeL1_law_eq`, `jNativeTwoLevel_law_eq`, `jExec54_boundaryTower_sharedSourceFill_law_eq`, `jBlockTowerV2_sharedSourceFill_law_eq` | no instance anywhere. Open question: `rJ tJ rB tB` are `RungAt` / `ChainAt` values, "a tower at one set of challenges" (`B6bTowerChain.lean:111-128`), fixed for all value vectors, while the deployed tower's challenges vary with the values |
| `D2` | `ShdSegL2Data` per segment | generic consumers in `HonestShieldU1ZKProgView.lean`, `HonestShieldZKProgInst.lean` | no J instance |
| `build`, `hdecomp_some` | the receipt is `build` of the Level-1/Level-2 views of `cs.1` | none | **obstructed**, finding 3 |
| `dagSpec` | `J194DagModelSpec (FM W) (hk W) jStageInterleavedOrder x H` for all `x`, `H` | counts: `jScheduleOrder_card_leaf/node/chain`, `jNodeId_card_eq`, `jScheduledPt_card_eq`, `jNodeLeft_ne_jNodeRight`, the interleaving order lemmas; upgrade `J194DagModelSpec.toCausalFSSpec` | **obstructed**, findings 1 and 2 |

`J194DagModelSpec` (`J194TreeMerkleGraphBridge.lean:794-843`):

| Field | Status at J |
|---|---|
| `depFin`, `hdepSub`, `mDep`, `hmDep : 2 * mDep ≤ jZKShape.pts`, `hdepCard` | **obstructed**, finding 1 |
| `hleaf` (leaf query exposes `jLeafSalt`; earlier points and `depFin` independent of it) | plausible: the leaf query is `saltLeaf (colDigest col) salt` = `(tag.leaf, digest ‖ salt)` (`ExecMerkle.lean:55-58`, `JHonest/ProverCommit.lean:100-101`); salt = bytes 32..63 |
| `hnode` (node query exposes both children; left child unread before) | plausible: `nodeQ l r = (tag.node, l ‖ r)` (`ExecMerkle.lean:123`) |
| `hchain` (chain query exposes a value no earlier point reads) | **obstructed**, finding 2 |
| `hhidden` (every non-visible point is a leaf whose salt does not change `out`) | plausible if `vis` covers all nodes and transcript points |
| leaf / node / chain counts | proved |

Already proved and reusable: `jFullSalted_hpi` (uniform first projection), `jPointCountSpec_hrK / hrKc / hrKU`
(budget ratios), `jFullSalted_joint_salts_exact` / `_block_salts_exact` / `_endpointM_salts_exact` (salt installation),
`jDeployed_installed_substrate_sealed` (custody, packs, masks), `jPrivacyBudget_le_d63`, `jDeployed_leaksAtMost`.

## 2. Findings (steps 2-5 stopped)

Steps 2-5 need `J194DagModelSpec` and `hdecomp_some` at the deployed prover. Three requirements conflict with the
prover's shape. The general statements are proved in
`Lib/SegmentRun/JPrivacy/JDagWitnessObstructions.lean`; the step from them to the deployed prover is a paper
argument from the cited code (not machine-checked).

### Finding 1: the dependence set must be small, but the prover hashes challenge-dependent columns

- Proved: `fsModel_mem_dep_of_sensitive` (`FSModel.sep` forces every oracle input a point reads into the
  value-independent `FSModel.dep x c`); `jCausalFSSpec_dep_card_obstruction` (more than `jZKShape.pts / 2` distinct
  such inputs empty `JCausalFSSpec`); `j194DagModelSpec_empty_of_causal`. Fixture `toyDep_forced`: one point that
  hashes a column whose content is a previous value forces all `2^256` inputs `(2, t)` into `dep`.
- Deployed shape: `ProverTower.proveLater` and `produceJointTower` fold with Fiat–Shamir challenges
  (`ProverFold.proveMaskedFold`), carry the folded data into the next rung (`ProverCommit.switchPack`,
  `ProverCommit.lean:128-134`) and commit it with `colDigest H tag column` per position (`commitRowsWith`,
  `ProverCommit.lean:100-101`). The column bytes vary with the challenge (over `Fp2`, about `2^128` values), so
  `dep` must contain about `2^128` inputs per column, far above `mDep ≤ 121,814,943`. Making the column hashes
  programmed points instead is excluded by the counts: one `W2` tree has `2^18 = 262,144` columns, more than the
  whole chain budget `225,280`, and leaf/node classes must expose salts / child values.

### Finding 2: chain points must expose a fresh value, but the run reads one transcript state twice

- Proved: `exposed_index_eq`, `no_fresh_exposure_of_fork`, `jCausalFSSpec_fork_obstruction` (if a later point's
  input is a function of one value `v p` and an earlier point is sensitive to `v p`, `JCausalFSSpec` is empty).
  Fixture `toyFork_noFreshExposure`; control `toyFree_freshExposure` (without the fork the exposure exists).
- Deployed shape: `WireRun.emitBlock` (`JHonest/WireRun.lean:24-35`) computes `posTag H before.transcript`
  (squeezes of a clone, `ExecBlockVerify.lean:413-417`) and also `jStageAbsC H bdig k before.transcript` (absorbs of
  the public block digest, `JRunInst.lean:105-107`). Both inputs are functions of `before.transcript.state` alone
  (plus constants), and `start` is written into the frame, so both are programmed points. Whichever comes second
  has no fresh exposure. The same pattern recurs with `posTag H ending`.

### Finding 3: the decomposition ignores the tower salts, but the receipt opens them

- Proved: `fsModel_prove_const` (at a constant oracle the honest chain is constant), `fsModel_saltBlind_of_factor`,
  `jDeployedDagFSWitness_constOracle_saltBlind`, `jDeployedDag_constOracle_saltBlind`: under the premise, the
  deployed receipt at every constant oracle is identical for two coin draws that agree on `cs.1`, i.e. it never
  depends on the tower salts `cs.2`. `jDeployedDag_empty_of_saltExposed`: the named fact
  `JDeployedConstOracleSaltExposed` refutes both `JDeployedDagFSWitness` and `JDeployedInterleavedDagData`.
  Fixture `toySalt_noFactor`.
- Deployed shape: `hdecomp_some` feeds `build` only `cs.1.1` and `cs.1.2 s`; the tower salts are `cs.2`
  (`JFullSaltedCoins = JCompleteIdealCoins × JTowerSaltCoins`, installed by `jInstallTowerSalts`). The opened tower
  columns carry their salts (`ProverCommit.opening`, `ProverCommit.lean:112-117`; `ProverTower.encBody`, which
  writes `p.salt`). `JDeployedConstOracleSaltExposed` holds if the deployed prover accepts at some constant oracle
  (all Merkle and transcript checks are consistent there); that is expected but not proved here.

## 3. Options for the coordinator

1. **Restate the privacy spec (Lean only, large).** (a) Let the dependence set depend on the values below each
   point and bound collisions per point (needs a variant of `FSModel`, whose `dep` is value-independent in
   `ZKW16Step.lean`, and a re-proof of Lemma U `FSModel.unprog_count` and the counting bridge); (b) relax chain
   freshness to "fresh, or format-separated from every earlier reader" (squeeze and absorb messages are distinct by
   `decodeLink`, `ExecTranscript.lean`); (c) let `build` read the opened tower salts (uniform coins, independent of
   the input). Estimated weeks; every new structure needs an instance plan at J.
2. **Change the protocol (Rust and Lean, D80 rules).** One-query salted leaves `H(salt ‖ column)` remove the
   separate column hash (finding 1); taking `posTag` from the main transcript instead of a clone removes the fork
   (finding 2). Finding 3 is a spec defect and needs option 1(c) in any case.
3. **Keep the conditional assembly and state it as such**, which D108 and D63 do not allow for production.

My recommendation: 1(c) now (small and clearly right), and a ruling between 1(a)+(b) and 2 before more proof work
on `FM` / `dagSpec`.

## 4. Gates and commits

- `spriv-c1`: check failed (one `Function.update_self` elaboration), fixed. `spriv-c2`: check passed.
- `spriv-g1`: `zk lean` PASSED (1298 source modules, axioms OK). Commit `43d008b2a` (file + this record).
- `spriv-g2`: root import of `JDagWitnessObstructions`, in its own commit.

## 5. Plan (next session)

1. After the ruling: if 1(c), add a salt-aware decomposition structure and its upgrade to
   `JVerdictNativeFSWitness` (new file), with a fixture.
2. Settle the open `rJ tJ rB tB` question (fixed challenges in the Level-1 views versus value-dependent challenges).
3. Prove `JDeployedConstOracleSaltExposed` or find the guard that refuses at constant oracles.
