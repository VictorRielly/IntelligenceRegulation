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

## 5. Plan after session 1 (done or superseded in session 2, section 6)

1. 1(c) salt-aware decomposition: done (`SaltAwareHiding.lean`, `JDeployedSaltDagWitness.lean`).
2. The `rJ tJ rB tB` question: settled, a fourth obstruction (6.3); restated with challenge-indexed views.
3. `JDeployedConstOracleSaltExposed`: no longer needed (6.2).

## 6. Session 2 (coordinator direction: 1(c) with challenge-indexed views, then 1(b); no work on `FM` or `dep`)

New files under `Lib/SegmentRun/JPrivacy/`: `SaltAwareHiding.lean`, `RelaxedChainSpec.lean`,
`JDeployedSaltDagWitness.lean`. No existing file changed.

### 6.1 1(c): `build` reads the opened salts; leakage unchanged

- `saltPublish_law_eq`, `saltPublish_hHV`: if a view's law does not depend on the input, neither does the law of
  (view, salt), when the salt is uniform and independent of the view's coins. In the interfaces this is exactly
  `hπ` (coins project uniformly onto `(Level-1 × Level-2) × Salt`) plus the shape of `hdecomp_some` (the salt enters
  `build` directly, not through the input). Nothing else is needed.
- Fixtures: `toyPad_saltPublish_law_eq` (independent salt: equal laws); `toyPad_correlatedSalt_law_ne` and
  `toyPad_correlatedSalt_mass` (publishing the pad's own coin as "salt": the bad point `(true, false)` has mass `1/2`
  for one input and `0` for the other), so the independence premise is load-bearing.
- `JVerdictNativeFSSaltWitness` (twin of `JVerdictNativeFSWitness`) and its `_hHV`, `_zeroKnowledge`,
  `_zkL_and_sem_tight`, `_zkL_and_sem_d63`, `_ideal_and_seeded`: same conclusions, same budget, **same leakage
  `jPublishedLeak R geom`**. The leakage function does not change: the salts are coins, not a function of the input,
  and the simulator samples them itself. No finding for Victor here. `jVerdictNativeFSWitness_toSalt`: the old
  witness is the special case `Salt := Unit`.
- Deployed twin `JDeployedDagFSSaltWitness` (+ `JDeployedInterleavedDagSaltData`): `build` reads `cs.2`
  (`JTowerSaltCoins`); `toVerdictSaltWitness` uses `π := jSaltCoinsEquiv` (a coin equivalence, so `hπ` is
  `map_uniform_equiv`); `jDeployed_zkL_and_sem_d63_of_saltDag`, `jDeployed_productionReadyL_of_saltDag`,
  `jDeployed_d105_productionReadyL_of_saltDag` restate the two `ProductionReadyL` assemblies with the twin.
  `jDeployedDagFSWitness_toSalt`, `JDeployedInterleavedDagData.toSaltData`: old premise implies new.

### 6.2 `JDeployedConstOracleSaltExposed`: not proved, not refuted, no longer needed

With `build` reading `cs.2` the salt-blindness argument (finding 3) does not apply to the twin; `toySalt_saltAware`
shows the salt-printing toy prover (no salt-blind factorization, `toySalt_noFactor`) has a salt-aware one. Proving
the deployed statement would need (i) a constant oracle `d₀` at which `WireVerify.shieldReceipt` returns `.ok`, i.e.
no refusal site of `InstalledCover28Sealed.sealedSiteFires` fires when every squeeze returns `d₀` (the bad sets
depend on earlier challenges, all equal to one value here, so a union bound does not give it), and (ii) a lemma that
the `.ok` frames contain an opened tower salt from `cs.2` (`ProverCommit.opening`, `ProverTower.encBody`). Neither
exists; I did not pursue them.

### 6.3 The open question: yes, a fourth obstruction (fixed tower challenges)

- `rJ : JJointFirstRung` is `RungAt shdP_K …` (`Lib/SegmentRun/JPrivacy/Level1View.lean:140-155`), "one folded
  rung at one set of challenges" (`B6bTowerChain.lean:111`); its `P : LaterPub` holds the opened positions `s`, the
  batching draw `eps`, the fold point `rho`, the BAT draws (`B6bTowerHiding.lean:327-347`).
- The old premise fixes `rJ tJ rB tB` for every value vector `v` (`JDeployedProductionReady.lean:91`,
  `JDeployedSeal.lean:244`: `D1 W v verdict : JNativeL1Data … rJ tJ rB tB`), and they also index the protocol.
- The deployed prover draws the positions from the transcript after the next root:
  `JHonest/ProverTower.lean:60` (`bound.challengeIndices H T.src.checks T.src.domain`) and `:143`
  (`beforeCols.challengeIndices`), so they vary with `v`.
- Lean: `no_build_of_view_collision` (general), `toyFixedChallenge_noFactor` (a view opening a padded word at the
  fixed position `0` does not determine the opening at position `1`), control `toyIndexedChallenge_factor`. At the
  deployed prover the step from these to "`hdecomp_some` fails" is a paper argument (an opening at a drawn position
  outside the fixed `s` is not a function of the fixed-position view).
- Restatement (done, no protocol change): `rJv tJv rBv tBv` are functions of `(W, v)`; `D1`, `D2`, `build`, `π`
  are indexed by `v`. The coin types depend only on the shapes and the fill sizes `fl` (`towerChainFl`,
  `towerChainCoins_eq_of_fl`), so the coin space and the protocol keep their fixed parameters; the fields
  `hJc`, `hBc` (coin types equal) are the only link. **Instance plan at J:** take the protocol's `rJ tJ rB tB`
  with the deployed `fl` values; for each `v`, build `rJv W v` from the challenges the transcript draws at `v` with
  the same `fl`, and discharge `hJc`, `hBc` by `towerChainCoins_eq_of_fl` (fill sizes are shape constants).
  `JNativeL1Data`'s `ChainAt.Coset` / `Honest` premises must then hold at the drawn challenges, which holds off the
  completeness bad set (distinct positions outside the roots of unity); that is a premise to discharge with `D1`.

### 6.4 1(b): chain freshness relaxed to "fresh, or always a different query"

- `JCausalFSSpecR` / `J194DagModelSpecR`: per earlier point, either it does not read the exposed value, or its query
  differs from the chain point's for every draw. `jCausalFSSpecR_hpairs` re-proves the pair bound (the second branch
  has an empty collision set), `jCausalFSSpecR_hdep`, `JCausalFSSpecR.toPointCountSpec`,
  `J194DagModelSpecR.toCausalFSSpecR`; `jCausalFSSpec_toRelaxed`, `j194DagModelSpec_toRelaxed`: old implies new.
  `JDeployedDagFSSaltWitness.dagSpec` uses `J194DagModelSpecR`.
- Fixtures: the toy fork (`toyFork_noFreshExposure` under the strict rule) meets the relaxed rule
  (`toyFork_relaxedExposure`); the same-query fork does not (`toySame_noRelaxedExposure`), and its pair collides on
  every draw (`toySame_hpairs_fails`).
- Instance obligations this leaves for the deployed `FM`: (i) for the posTag fork, the squeeze input is 47 bytes and
  the absorb input at least 48 (`ExecTranscript.lean`, `squeezeMsg` / `absorbMsg`; Rust
  `private_block/hash_domain_tests.rs:51-53`), so a length lemma gives "always distinct"; (ii) block `k`'s end tag and
  block `k + 1`'s start tag make the identical query and must be one point of the model.

### 6.5 Sizes for Victor (rough; Lean line counts are estimates from the files named)

**Option 1 (Lean restatement only).**
- 1(c) + challenge-indexed views: done this session (~870 lines in 2 files).
- 1(b): spec done this session (~490 lines). Remaining inside the `FM` / `dagSpec` instance: the 47-vs-48-byte
  length lemma and the end/start-tag merge, ~150-300 lines.
- 1(a) (value-dependent dependence set): a variant of `FSModel` whose `dep` reads the values below each point;
  re-prove Lemma U (`FSModel.unprog_count`, `ZKW16Step.lean`, 442 lines, and the `apBad_card` hybrid it calls in
  `ZKHybrid.lean` / `ZKW16Hyb.lean`) and twins of `zk_within_target_of_shape` (`ZKW16Shape.lean`) and the counting
  bridge (`JPointCountingBridge`, `CausalFSCollisionBridge`, the DAG spec). Estimate 1,500-2,500 new lines in 5-7
  files. Risk: the hybrid argument must stay valid when the set of unprogrammed queries depends on earlier answers
  (adaptivity); this is a mathematical question, not only Lean work. Weeks.

**Option 2 (protocol change, finding 1 only).** One salted leaf query `H(salt ‖ column)` instead of
`H(H(column) ‖ salt)` (Rust `zkp-core/src/pcs.rs:711` `salt_leaf`, `:725` `salt_leaf_keyed`; 11 occurrences of
`salt_leaf(` in `zkp-core/src` and `hashline/src`, definition included).
- Rust: the leaf hash in the committer and every verifier path, tests, golden vectors: ~200-500 lines. New profile
  version (receipts not compatible with `w16b6j-dev-v1`).
- Receipt: same fields (the opened column and salt are already sent); the leaf digests change; size unchanged; one
  hash fewer per committed column for the prover.
- Lean: `ExecMerkle.lean` (`saltLeaf`, `colDigest`), `JHonest/ProverCommit.lean:100-101`, the verifier model, the
  J7 Merkle extraction lemmas and the J8 completeness wiring that cite the leaf encoding: ~1,000-2,000 lines touched
  in ~15-25 files (not counted file by file).
- The posTag fork needs no protocol change under 1(b). Findings 3 and 4 need the restatements of 6.1 and 6.3 under
  either option (done).

### 6.6 Gates and commits (session 2)

- `spriv-c3`..`spriv-c12`: single-file checks; `spriv-b1`..`spriv-b3`: module builds; axioms of the main new
  declarations: `propext`, `Classical.choice`, `Quot.sound` only.
- `spriv-g3`: `zk lean` PASSED (1301 source modules, axioms OK). Commit `3d67dd37e` (the three files, unchanged
  since the gate: hashes checked, `git diff 3d67dd37e` on them empty).
- Root imports of the three files: `spriv-g4` and `spriv-g5` gated an unchanged root (my edit had not applied; not
  counted); `spriv-g6` PASSED (1301 source modules, axioms OK), commit `356caabc6`.

## 7. Plan (next session)

1. After Victor's ruling on finding 1 (option 1(a) or option 2): either the value-dependent `FSModel` variant and
   Lemma U re-proof, or the Lean model of the one-query salted leaf.
2. Then the `FM` / `dagSpec` instance with `J194DagModelSpecR`: the 47-vs-48-byte length lemma for the posTag pair,
   and the merged end/start tag point.
3. `D1` at the drawn challenges: `ChainAt.Coset` / `Honest` at transcript challenges (completeness bad set).

## 8. Session 3 (D109: Profile J v2, one salted leaf query)

Merged `origin/perf/zk-batch-optimizations` (`baf37554c`) and `agy/salted-leaf-j2` (`a385931ca`) at `feb7e3ede`.

### 8.1 Step 1: inventory and route

- Exact inventory by a Lean metaprogram over the environment (not grep): the constants reachable from
  `jDeployedShieldProtocol` whose value reaches `saltLeaf`, `colDigest`, `MerkleEnc.leafDigest` or `merkleEncB`:
  138 constants in 36 modules, about 1,300 source lines of definitions. Both the prover's commits (tower
  `commitRowsWith`, endpoint `HonestOpen.leafAt/rootOf/pathOf`, the input plane root `honestRoot`) and the verifier the
  prover re-runs (`B6bTowerExec.authenticate`/`replay`/`towerVerify`/`jointVerify`, `ExecOpening.pcsVerify`,
  `ExecOpeningM.maskVerify`, `RetainedFrontier.payloadLeaf`, `WireVerify.verifyReceipt`, the stage and block
  verifier parameters) are on it, and so is `JDeployedConfig` (its `localReadyAt` names `shieldPlan`).
- Sizes: (a) generic restatement plus v1 equality bridges ~3,000-4,000 lines; (b) new-file twins ~1,400-1,800 lines;
  (c) simulation: no oracle transform exists (a 32-byte digest cannot carry the column bytes; a run-dependent
  transform is circular through the Fiat–Shamir challenges), so a whole-run relational proof, >= 3,000 lines.
- Chosen: (b), written generic in one `LeafRule` (bytes-level leaf; `lrV1`, `lrV2`; `colLeafR_v1`/`_v2` and
  `verifyColumnR_v1`/`_v2` are `rfl` to the existing and Neon's definitions) and in the tags (`Role → MTag`, so the v2
  tower leaf and node keys enter through `ShieldInstance.towerTags`).

### 8.2 The spine twin (new files under `Lib/SegmentRun/JPrivacy/`)

- `LeafRuleExec.lean`: leaf rules; PCS/mask verifiers; stage/block verifier parameters (`{ original with field :=
  twin }`); B6b tower verifiers; `towerStepR`, `jBlockTowerR`.
- `LeafRuleProver.lean`: honest openers and backends; retained-frontier reader/writer (`payloadLeafR` hashes the raw
  column bytes); tower commit and provers; `BlockFirstWire` encode/decode; `TowerBackend`.
- `LeafRuleRun.lean`: frame writers/readers, `planStepR`, `LocalReadyR`, `driveR`, `ownedBlockProveR`, producer,
  `shieldConfigR`, `algorithmsR` (reuses `ConcreteSlots.slotData`, so the J8 FINDING 6 correction of
  `committedMaskWords` is inherited), `verifyReceiptR`, `shieldReceiptR`, `receiptFromAdmissibleR`.
- `DeployedV2.lean`: `jInstallSourcePads` / `jInstallFullSaltedDrawsS` (source pads from the coins), the salted plane
  root `honestRootS` and opening `PlaneCommit.OpensS`, `JDeployedConfigR`, **`jDeployedShieldProtocolS`**,
  `jDeployedS_leaksAtMost`, `jDeployedS_inadmissible_refuses`.
- `DeployedV2Witness.lean`: `JDeployedDagFSSaltWitnessS` (the v2 premise), `toVerdictSaltWitness`,
  **`jDeployedS_zkL_and_sem_d63`**, `JDeployedInterleavedDagSaltDataS`.

### 8.3 Source pads (coordinator question, session 3)

- Rust: fresh per proof. `CommittedSource` draws its RS pads, `pads.resize_with(pad_len, || coins.base())`
  (`ops/zkp-mvp/gpu-metal/wide/row_fold/native.rs:898`, `:951`); `Coins::base` is rejection-sampled uniform `Fp`
  (`:369-375`); `Coins::from_os` per proof (`:366`; callers `hashline/src/private_block/joint_boundary.rs:611`, `:642`,
  `block_compact.rs:129`).
- Lean v1 model: fixed across proofs. `jDeployedShieldProtocol.prove` installs `jInstallFullSaltedDraws dBase cs`
  (`JPrivacy/WireVerifyHEndpointBridge.lean:264`); neither `jInstallTowerSalts` (`FullSaltedCoinsCountBridge.lean:452`)
  nor `jInstallFullL1Draws` (`IdealFullTowerDrawsBridge.lean:143-152`) sets `joint.sourcePads` or `compact k`
  `aPads`/`hPads`, which `TowerBackend.jointCommit` (`:40`) and `NativeWiring.commitA/H` (`:143`, `:147`) read.
- The privacy chain treats them as uniform coins: the first rung's `LaterCoins` row pads (`B6bTowerHiding.lean:350`,
  component `.1`) are sampled in `JFullSaltedCoins` but never installed. FINDING posted; accepted (coordinator
  09:02:00Z). Fixed at v2 by `jInstallSourcePads`. Open sub-point: the coin pads are `shdP_K`-valued while the Rust
  pads are base-field words; the installer takes the base coordinate of `ofK` (uniform), so `D1`'s view must read the
  same base coordinate (to settle when `D1`/`build` are constructed).

### 8.4 Steps 2 and 3 (bounded lemmas, `V2ChainFacts.lean`)

- Obstruction 1 gone: `toySaltedPt_sep_empty` (the v2 salted-leaf toy point is separated by `dep = ∅`; the v1 toy
  forces `(2, t)` into any separating `dep`); deployed leaf layer: Neon's `saltedLeafLayerPProg_spec` (`DepIn ∅`);
  `jZKShape_dep_zero` (`mDep = 0` meets `2 * mDep ≤ pts`).
- `squeezeInput_length` (47), `absorbInput_length_ge` (48), `squeezeQ_ne_absorbQ` (any keys, any states): the posTag
  fork meets the "always different" branch of `JCausalFSSpecR`.
- `emitBlockR_ok_transcript`, `emitBlockR_end_eq_next_start`: block `k`'s end tag and block `k + 1`'s start tag are
  the same `posTag` query (one model point).
- `jCausalFSSpecR_hpairs` at J needs the deployed `FM` (not built).

### 8.5 Final theorem at J v2 (conditional) and its premise list

`DeployedV2Witness.jDeployedS_zkL_and_sem_d63 (geom) (W : JDeployedDagFSSaltWitnessS Lq hL20 R hR hWeights hIn hOut cfg
dBase rJ tJ rB tB) : ZeroKnowledgeL (classifyModelP R) (jDeployedShieldProtocolS …) (jPublishedLeak R geom) εzkTarget ∧
SemanticHidingL … (fun q => εzkTarget q 1)`. Premises (fields of `W`), none constructed: `pOC`, `hrun`, `hbd`
(step 4); `FM`, `hk`, `hP`, `hnone_out`, `dagSpec` (step 2 at the deployed prover: the exact 243,629,886-point
model); `rJv tJv rBv tBv`, `hJc`, `hBc`, `ks`, `qs`, `hc`, `D1`, `D2`, `build`, `hdecomp_some` (step 5). Plus the
interleaved order `hord` for `JDeployedInterleavedDagSaltDataS`.

### 8.6 Gate (session 3)

- Builds `spriv-b4`..`spriv-b13`; checks `spriv-c13`..`spriv-c17` were the spine metaprogram (scratch file, outside
  the tree).
- `spriv-g7`: `zk lean` PASSED (1311 source modules; 494 non-vacuity witnesses; AXIOMS OK 1226 modules / 45936
  declarations, standard axioms only). Gate log SHA-256 `12a31294dc304857f39d124569ffafdf71d9353ac31d0acf43892c46c109717c`.
  The six files were hashed before the gate and re-checked after it (unchanged). Commit `96667aaff`.
- Root imports: `spriv-g8` and `spriv-g9` gated an unchanged root (my edit had not applied; not counted);
  `spriv-g10` PASSED (1311 modules, AXIOMS OK; log SHA-256
  `15bad8f0b914d2d77d344a32101e9143fde16419f39e26b992ae643ea4fd073e`), commit `538a5b5f1`.

### 8.7 Plan (next session)

1. `pOC` on `jDeployedShieldProtocolS` (step 4; shared with J8's hFresh): a memoizing query-logging OC of the
   leaf-generic spine, cursor by cursor (28 sites). Estimated large (every spine function needs an OC twin and a
   `run` lemma): several thousand lines; to be sized before starting.
2. `FM` (step 2 at the deployed prover): blocked on 1; its `out` must memoize the prover's re-verification.
3. `D1`'s view must read the base coordinate of the source-pad coins, as `jInstallSourcePads` does.
