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

## 9. Session 4 (S fixes from the faithfulness review, then the sizing)

Merged `claude/seal-j8` (J8's in-place model correction of `ConcreteSlots.committedMaskWords`, 754fd428f) at
`e134b44c3`, no conflict. S inherits it: `LeafRuleRun.algorithmsR` calls `ConcreteSlots.slotData` directly (`inSlot`,
`outSlot`, `blockSlot`), and `slotData` reads `committedMaskWords` (`ConcreteSlots.lean:83`); no copy exists.

### 9.1 The four fixes

1. Gate of the tip `e134b44c3`: `spriv-g11` was cut off by the session restart (guard `exit=143`, not a failure);
   `spriv-g12` PASSED (1346 source modules, AXIOMS OK; log SHA-256
   `c4f8a1c9167ecac93f7a53ff36e7d71f5fcfa4ae5b57198bd82978d02673cd23`).
2. First-rung source pads. The coin pads are `shdP_K`-valued; the run installs their base coordinate
   (`jInstallSourcePads`). `map_uniform_ofK_c0`: that coordinate is a uniform base-field word (the Rust `Coins::base`
   law). The decomposition problem (the coordinator's point: the next rung carries `rowFold L (base pads)`, which is not a
   function of a view that reads the full `shdP_K` pads) is solved without changing the coin type: the v2 premise gains
   a coin re-parametrization `σ : JFullSaltedCoins ≃ JFullSaltedCoins` read by `hdecomp_some`, and the upgrade uses
   `π := σ.trans jSaltCoinsEquiv` (any bijection keeps `hπ`). Construction plan for `σ` (step 5): keep the first-rung
   coins and shear the tail-chain coins by `s(δ)`, where `δ = carryCells(0, i·im(pads))` is the difference between the
   model's and the deployed carried cells (a function of the first-rung pads only) and `s` is the tail chain's data
   shift (`view_tail(T + δ, c) = view_tail(T, c + s(δ))`, the shift the existing chain hiding proof is built on). Then
   the model view at `σ cs` has the deployed tail view, and its first-rung columns have the deployed columns as their
   base coordinate, provided the first-rung data are base-valued on the (base-field) domain: an obligation on
   `D1.buildJ`/`buildB`. The existing Level-1 law lemmas are reused unchanged; no coin type changes, so no lane's
   convergence target moves.
3. Keys: `DeployedV2Keys.lean` (literals derived with an independent BLAKE3 that reproduces both profiles pinned in
   `hashtag.rs`'s tests): stage profile `.../private-block-shieldstral-3b-t128-lh24-w16b6b/3` (all four keys; the run
   transcript key `cfg.key`), the seven `.../b6b-wide-opening-dev-only/2/<role>` tower tags, `blockKey` = the v1
   opening profile's transcript key (`native/tower.rs` `context`, `native/source.rs` outer anchor), `jointKey` = the
   joint opening profile's (`native/tower/joint.rs`). `KeyedSep` (keyed, leaf key ≠ node key) holds for the stage
   tag and all seven role tags (`decide` on the byte lists). S now takes `cfg : JDeployedConfigS`, which extends
   `JDeployedConfigR lrV2` with `hkeys : JV2KeysPinned P₀ key` (edited in place in my own `DeployedV2.lean`; the
   witness and the new files follow).
4. `LeafRuleV1Eq.lean` (607 lines, written by a helper agent under my brief, checked by me): one lemma
   `fooR_eqV1 : fooR lrV1 = foo` per twin, bottom-up (`delta`, `rw` of the sub-twin lemmas, `rfl` over non-recursive
   unfolding only); `colsCheckR`, `mColsCheckR`, `writeGroupsR` by induction. Top level: `verifyReceiptHR_eqV1`,
   `verifyReceiptR_eqV1`, `shieldPlanR_eqV1`, `planStepR_eqV1`, and `receiptFromAdmissibleR_eqV1` (with the converter
   `localReadyV1` from `WireRun.LocalReady` data). `DeployedV2Complete.lean`: `jDeployedS_prove_ok_verifies` (twin of
   `jDeployed_prove_ok_verifies`: published v2 receipts verify, verdict, 28 segments, both commitments open; the salted
   input root opens by `honestInS_opens`/`climbS_eq`), and `map_uniform_ofK_c0`. Axioms of the top-level
   declarations: `propext`, `Classical.choice`, `Quot.sound` (check `spriv-c21`).

Minor items from the review: `toySaltedPt_sep_empty` (8.4) is a toy and proves nothing about the deployed leaf; the
deployed fact is Neon's `saltedLeafLayerPProg_spec` (`DepIn ∅`) applied to S's commit, to be stated with the OC model.
`jDeployedS_leaksAtMost` holds by definition (`⟨id, rfl⟩`). `emitBlockR_end_eq_next_start` is about the frame's
`posTag H ending`; the next block starts from `after`, whose transcript is `ending` (the `after` literal in
`emitBlockR`), to be stated explicitly with the OC model.

### 9.2 Sizing note: steps 2 and 4 (the exact model and `pOC`)

Measured input (check `spriv-c18`, a metaprogram over the environment, scratch file outside the tree): from
`jDeployedShieldProtocolS` 3,286 ZK60 definitions are reachable (9,972 source lines, `prove` and `verify` together);
**357 of them take an oracle argument (a function into `Dig`), 2,227 source lines in 62 modules** (largest:
the three `LeafRule*` spine files 894 lines, `B6bTowerExec` 138, `B6bFirstExec` 85, `JRunStage` 84). Every one of
these on the prover's path needs an `OC` twin, a `run` lemma and a `Bounded` lemma for `pOC`.

Two facts fix the floor. (i) `pOC`/`hrun`/`hbd` are needed by every route: the standard hybrid over the `R` proof
requests (`zeroKnowledge_of_oneStep`) runs the other honest proofs as oracle computations, so their queries must be
counted. (ii) At v2 the dependence set is empty (`jZKShape_dep_zero`, Neon's `DepIn ∅`), so an `FSModel` can be
derived from `pOC` generically (memoize repeated queries; the `i`-th point is the `i`-th distinct query along the
answers `v`), and `hP` follows from `hrun`. The open question is only how the per-point facts (`hK`, `hKc`, `hU`, the
visible points) are proved.

| Route | What it needs beyond `pOC` | New lines (estimate) | Mathematical risk |
|---|---|---|---|
| (a) direct, exact `ord` (243,629,886 points, `J194DagModelSpecR`) | generic memo OC → `FSModel` (800-1,200); the exact schedule theorem: the `i`-th distinct query on EVERY path (refusal paths included, padded with dummy leaf/node/chain points) is `ord.symm i`'s point, and every query of the prover's re-run verifier is a memo hit (4,000-7,000); `hleaf/hnode/hchain/hhidden` and `vp` (every visible query recomputable from the receipt and the answers) (2,000-4,000) | `pOC` 5,000-8,000; total **11,000-19,000** | low-medium: the statements are right; risk is the path-dependence of the schedule (refusals at arbitrary answers) and the exact 194-tree inventory |
| (b1) exposure-based counting, no fixed schedule | generic memo OC → `FSModel` (800-1,200); a generic lemma "each point exposes a fresh uniform 256-bit value (salt, child digest, chain value) that no earlier point reads, or is always a different query" ⇒ `hK`, `hKc`, `hU` directly, bypassing `JScheduleOrder` and the exact counts (700-1,300); `ZKShape` reshaped (`chain := chain + nodes`, `nodes := 0`: `δprog` becomes `pts·2^-256`; still fits `a = 29, b = 29, c = 28`, so the conclusion stays at `εzkTarget`); per-site exposure and visibility facts, carried by tagging each OC query with its kind (2,000-3,500) | `pOC` 5,000-8,000; total **8,500-14,000** | medium: which coordinate a point exposes may depend on earlier answers; needs a conditioning argument in the generic lemma |
| (b2) lazily-sampled oracle, new simulation proof | a new ROM game-hopping framework replacing the `FSModel` hybrid (3,000-5,000), per-site facts (2,000-3,500) | **10,000-16,000** | high: adaptive programming, the same question as option 1(a) of section 6.5 |
| (b3) per-block composition (26 blocks + stages) | a generic FS-segment composition theorem (1,500-2,500), five segment models (input, output, block, joint, endpoint) (5,000-8,000); `pOC` assembled from segment OCs | **10,000-15,000** | medium; it shortens step 5 but not the ROM part |

Common risk for step 5 under every route: `hHV`/`hdecomp_some` are asked at every FIXED answer vector `v`. If the
prover's refusal at some `v` depends on the private input (rather than on `v` and public data alone), the
decomposition is false at those `v`, and the premise needs an "except a bad set of answers" form charged to the budget
(J8's refusal bound would feed it). Not yet checked at the deployed prover.

Recommendation: (b1). It shares `pOC` with J8's `hFresh` (the same query-logging OC up to each cursor), removes the exact
enumeration, and keeps the approved statement and target. Every route is above 6,000 lines, so this is a decision for
Victor (section 9.3); per the brief no route is started.

### 9.3 FOR VICTOR (decision needed): the route to the exact privacy model

In plain words. Proving zero knowledge for J v2 needs a step-by-step "query log" model of the whole prover (every hash
it asks), whichever route is taken: about 5,000-8,000 Lean lines on its own (357 prover and verifier definitions touch the
hash, 2,227 source lines). On top of that:
- (a) the exact model with all 243,629,886 hash points in a fixed order: about 11,000-19,000 lines in total;
- (b1, recommended) count the risk point by point ("each hash input contains a fresh random value nobody saw
  before") without fixing the order or the exact counts: about 8,500-14,000 lines; same approved statement and error
  target;
- (b2) a new simulation proof style: 10,000-16,000 lines, highest mathematical risk;
- (b3) a block-by-block composition: 10,000-15,000 lines.
All exceed the 6,000-line threshold. The query-log model is also what J8's `hFresh` needs, so it is shared work.

### 9.4 Plan (after the ruling)

1. The query-log `OC` of the v2 spine (`pOC`), cursor by cursor, tagged by query kind; post its interface on the log
   for J8's `hFresh`.
2. Route (b1) or the route ruled: generic memo OC → `FSModel`, the exposure lemma, the reshaped shape.
3. Step 5: `D1`, `D2`, `build`, `hdecomp_some` at the drawn challenges, with `σ` the tail-chain shear (9.1 item 2) and
   the base-valued first-rung data; check whether refusal at fixed answers depends on private data (9.2).

### 9.5 Gates and commits (session 4)

- `spriv-g12` PASSED on the tip `e134b44c3` (fix 1). Checks `spriv-c18` (spine metaprogram, 9.2), `spriv-c19`/`c20`
  (keys), `spriv-c21` (axioms); builds `spriv-b14`..`b18`; the helper's checks `spriv-v1-c1`..`c3`.
- `spriv-g13` PASSED (1349 source modules; AXIOMS OK 1264 modules / 46751 declarations; log SHA-256
  `e82a68978a6c28fa89f9ee1f31540e287ed9ce92f3dbdd1cf953d910b29f61e1`); the five files hashed before the gate and
  unchanged after it. Commit `99e291026`.
- Root imports: `spriv-g14` PASSED (log SHA-256 `014a8d18e1f432b6be0b5a0b1896cd9bbe54ad3872f86d6e5ada26ab73bf466a`),
  commit `ea9eebc06`.

## 10. Session 5 (the shared query-log model `pOC` on S, bottom-up)

Merged `claude/seal-j8` (`3f6f0048b`, which carries `claude/seal-tow`) at the session start; main line already merged.

### 10.1 `jointKey` (coordinator item 1)

The joint tower's child transcript is keyed at `ops/zkp-mvp/gpu-metal/wide/row_fold/native/tower/joint.rs:13`
(`JOINT_OPENING = "hashline-zk-mr1/b6b-joint-classifier-boundary-opening-dev-only/1"`) and `:120-121`
(`HashTag::for_profile(JOINT_OPENING)`, `Transcript::new_tagged(JOINT_OPENING.as_bytes(), *tag.transcript_key()...)`); the
key is `blake3::derive_key(CTX_TRANSCRIPT, profile)` (`ops/zkp-mvp/gpu-metal/zkp-core/src/hashtag.rs:95`). Recomputed
with an independent pure-Python BLAKE3 (checked on the empty-input test vector): `c541b56b…f76fc083`, equal to
`DeployedV2Keys.jJointOpeningTranscript`. The pinned value matches.

### 10.2 Design of `pOC`

- Every twin is an `OC (QB L) Dig _` asking `liftH`-shaped queries (J7's convention), with a `_run` lemma (value equal to
  the spine function under `liftH G`, on every input) and a `_bounded` lemma. J7's verifier primitives are reused
  unchanged (`jcSqOC`, `jcAbOC`, `jcChVecOC`, `jcChIdxOC`, `jcNewOC`, `jOpsOC`).
- The computation may share work the definitional prover repeats: a tree is computed once and every opening is read
  from its stored levels (`readRoot_treeLevels`, `readPath_treeLevels`: the stored root/path ARE `Complete.treeRoot` /
  `treePath`). Without this the endpoint openings (`pathOfR` recomputes sibling subtrees) would cost about a whole tree
  per opened column and break `jZKShape.qp`.
- Leaf rule generic: `QLTree.LeafOC lr L` (instances `lrV2OC`, one query; `lrV1OC`, two).
- Two Lean lessons (posted): (i) a concrete-size OC must be `@[irreducible]` (elaborating a `Bounded` lemma at the
  input plane evaluated its `2^11` leaves: whnf timeout); (ii) pass budgets explicitly to `OC.Bounded.bind`
  (`(t := …) (q := …)`), never let a literal budget be unified against `?t + ?q`.
- The log interface for every route and for J8: the log at `G` is `OC.queries G A`; `QLBase.mem_queries_bind`,
  `qlPos_bind` (the second part's queries start at position `|queries G A|`), `queries_bind_prefix`. J8's per-site
  OCs are prefixes of `pOC` composed with the site's in-cursor transcript.

### 10.3 Pieces gated this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content | Gate | Commit |
|---|---|---|---|---|
| `QLBase.lean` | 305 | `obind`, `ebind`, `ocMap`, `ocMapO`, `ocFoldl`, `AllRet` + `bounded_bind_dep`, `hq`, the log interface | spriv-g15 | `d8b4811c5` |
| `QLTree.lean` | 258 | `treeLevelsOC` (= `ProverCommit.treeLevels`), `readRoot`/`readPath` = honest root/path, `LeafOC` | spriv-g15 | `d8b4811c5` |
| `QLStart.lean` | 226 | `planeRootOC` (= `honestRootS`), `clsStartOC` (= `clsStart`, 9 queries), `jStartOC` (S's prefix: statement and `dT0S`), its log | spriv-g16 | `d3875ab01` |
| `QLCommit.lean` | 240 | `commitRowsWithOC` (= `commitRowsWithR lr`), `commitSourceOC`, `jointCommitOC`, `commitAOC`, `commitHOC` | spriv-g17 | `167672d04` |
| `QLOpen.lean` | 271 | `tableTreeOC` (root/path = `rootOfR`/`pathOfR lr`), `rhosOC`, `absorbVecsOC`, `pcsProveOC`, `pcsFromOC` (= `pcsFromR lr`) | spriv-g18 | `8e3f3ae42` |
| `QLMask.lean` | 160 | `maskProveOC` (= `maskProveR lr`), `maskFromOC` (= `maskFromR lr`) | spriv-g19 | `bbfcd5772` |

Gates: spriv-g15 PASSED (1372 modules, AXIOMS OK), g16 (1373), g17 (1374), g18 (1375), g19 (1376; AXIOMS OK 1291 modules / 47517 declarations; log SHA-256 `cb9798be7bd31c178d29714a0b21e787a47eb90e72a5c1800c049b8f39ff78be`), all standard axioms only.
Builds `spriv-b19`..`b43`, checks `spriv-c22` (spine DAG metaprogram, scratch) .. `c30` (isolation experiments, scratch).

### 10.4 Lines done, lines left, revised estimate

Done: 1,460 lines (6 files). Left, by layer (estimates; the spine DAG of check `spriv-c22`, 351 oracle-typed
definitions, plus the functions that take a `ShieldInstance`/`Plan`/`NativeConfig` carrying `H`, which that count misses):

| Layer | Spine definitions | Estimate |
|---|---|---|
| tower provers: `proveMaskedFold`, `makeRounds`, `proveLaterR`, `proveSuffixR`, `proveBaseLineR`, `firstEncodeR`, `packR`/`expandR`, `produceBlockTowerR`, `produceJointTowerR`, `jointOpenR`, `blockOpenersR` | ~30 | 1,500-2,000 |
| stage provers: `HonestClassify.scProve`/`slotProve` family, `jStSlotProve`, `OwnedSlot`, `OwnedSchedule`, `OwnedEndpoints.inc/outc`, `ownedBlockProveR` | ~35 | 1,200-1,800 |
| wire encoders and emitters: `writeGroupsR`, `groupPackR`, `packMaskR`, `encodeInstalledJIn/JBlockR`, `writeJOutFrameR`, `emitJInR`, `emitBlockR`, `emitJOutR` | ~15 | 600-900 |
| producer and driver: `start`, `planStepR`, `driveR`, `produceTraceR`, `shieldTraceR`, per-cursor prefixes for J8 | ~10 | 300-500 |
| the verifier the prover re-runs at `lrV2`: `verifyReceiptR` (`runStepsR`, the v2 decoders `expandR`/`groupReadR`/`decodeInstalledJ*R`, `jIncVerify`, `jOutcVerify`, `jBlockSteps`, `jointVerifyXR`, `jBlockTowerR`) | ~120 | 1,500-2,500 (J7's v1 twins reusable where leaf-free) |
| top level: `pOC`, `hrun`, `hbd` at J (closed per-tree counts against `jZKShape.qp = 365,332,542`) | — | 300-600 |

Left: about 5,400-8,300 lines. Revised total: about 6,900-9,800 (the original 5,000-8,000 did not count the verifier
re-run's v2 decoders and the `H`-carrying structure functions). Risk for `hbd`: the definitional prover repeats work
(endpoint roots recomputed in `pcsFromR`, block A/H sources recommitted in `blockOpen`); `pOC` shares what it can within
one cursor step, and the closed count must be checked against `qp` (slack about `121.7M` after the v2 leaf).

### 10.5 Plan (next session)

1. Tower provers (`QLTower*`), then the block and endpoint stage provers, then the emitters and the driver; post the
   per-cursor prefix interface to J8 as soon as `driveR`'s OC is gated.
2. The verifier re-run at `lrV2` (reuse J7's twins; leaf-generic decoders).
3. `pOC`/`hrun`/`hbd` at J; then the J8 interface post (top-level gated).

## 11. Session 6 (tower provers; budget check; non-vacuity hygiene)

Merged `origin/perf/zk-batch-optimizations` (`43febdd6b`, D110 entry only) at the session start.

### 11.1 Pieces written this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content |
|---|---|---|
| `QLAuth.lean` | ~530 | the verifier the tower prover re-runs, at any `LeafOC`: `authOC` (= `authenticateR lr`, `bd + codeLog`), `laterColsOC`, `replayOC` (= `replayR lr`, `replayB`), `baseColsOC`, `verifyBaseOC` (= `verifyBaseR lr`, `baseB`), `laterChainOC` (= `laterChainR lr`, `chainB`); leaf-free pieces are J7's `TermPrim`/`TermRung` |
| `QLFold.lean` | ~280 | `makeRoundOC`, `makeRoundsOC` (exactly `n` words on every answer), `replayFoldOC`, `proveMaskedFoldOC` (= `ProverFold.proveMaskedFold` given the rung prefix as an OC; budget prefix + `4·rowVars`); `bind_congrO`, `obind_bounded_dep`, `allRet_obind` |
| `QLTowerP.lean` | ~340 | `laterStartOC`, `afterSwitchOC`, `proveLaterOC` (= `proveLaterR lr`, `laterPB`), `proveBaseLineOC` (= `proveBaseLineR lr`, `basePB`), `proveSuffixOC` (= `proveSuffixR lr`, `suffixPB`) |

Lean lesson (posted with the gate line): a `Bounded` statement over an OC whose head unfolds to an `if` on field
arithmetic (`makeRound`'s sum check) times out at `whnf` in the elaborator's implicit-lambda `whnfForall`, even with a
`sorry` body. Fix: `@[irreducible]` on such OCs, `by_cases` before `unfold`, `generalize` the heavy argument before
`exact`. Run lemmas: `bind_congrO` (continuations agree pointwise) instead of `cases` on long terms, after
`dsimp only` to remove the twin's `let`s.

### 11.2 Budget check (coordinator item, Neon's point 1)

`jZKShape.qp = 2·leaves + nodes + chain + 256 = 365,332,542`. At v2 a leaf is one query, so committing each of the
194 trees ONCE costs `leaves + nodes = 243,404,606`, leaving `121,927,936` for everything else.

Extra queries of `pOC` beyond one commitment per tree (upper estimates from the schedule's shapes):
- re-run verifications of each block tower (inner `replayOC`/`verifyBaseOC`, `produceBlockTowerR`'s final
  `towerVerifyR`, `ownedBlockProveR`'s `towerStepR`, the final `verifyReceiptR` in `publish`): about 4 passes of
  (1,048 opened columns: `2·275·22 + 138·19 + 120·16 + 240·17 = 20,722` leaf+path queries, frontier re-expansion
  about 13K, transcript about 2.5K) = about 145K per block, 3.8M for 26 blocks; joint tower about 90K;
- M-group and endpoint openings re-verified about 3 times: about 0.36M; the M tables and endpoint trees if a twin
  recomputes them (`maskRootOfR` and `maskFromR`; `endpointFromR` for roots and openings): about 0.64M;
- transcript chain: prover plus up to 4 re-verifications, at most `5 · 225,280 = 1.13M`; fold re-reads negligible.

Total about 249.4M (6M of extras; even 3x that, 261M) against 365.3M: **fits, slack at least 104M (28%)**.

Condition: each block's A and H trees (depth 21, 2,097,152 leaves) must be committed ONCE. The definitional prover
commits them twice (`algorithmsR.blockRoots` for the header roots, and again in `blockOpen`'s `getSources` for the
tower opener; same `ms`, same `bga`), costing `26 · 2 · 4,194,303 = 218,103,756` extra: 461.5M, over `qp`. The
query-log model therefore computes the A and H trees once per block and hands the stored trees to the opener (the
`run` lemma compares values only; both calls are on equal arguments). This is a design constraint on the stage
provers (next item), not a finding.

### 11.3 Non-vacuity hygiene (coordinator item, Neon's point 2)

The J10 audit classes `premises _ := True` as TRIVIAL. All 15 of my files with that form now have a real premise
(the fixture pinned, or a refusal guard: `s.rows ≤ 1` in `QLFold`, `d.oracle.shape = ncShpA` in `QLTowerP`) and a
failure control in `honestAccepts` (added where missing: `DeployedV2` length `≠ 5`, `DeployedV2Complete` a one-sibling
climb ends at the zero digest, `LeafRuleV1Eq` the v1 and v2 leaves differ): DeployedV2, DeployedV2Complete, LeafRuleExec, LeafRuleProver, LeafRuleRun,
LeafRuleV1Eq, QLBase, QLTree, QLStart, QLCommit, QLOpen, QLMask, QLAuth, QLFold, QLTowerP.

### 11.4 Model correction to S: the block alpha refusal (coordinator ruling after the privacy-b1 finding)

The deployed block prover refuses (`ZERO_DENOMINATOR`) when the block LogUp `α` equals any table entry
(`hashline/src/private_block/protocol.rs`, `table_helper` and `range_table_helper`; the periodic shortcut inverts only
the first `U8_LEN` entries of a table all of whose entries repeat them, so the refused set is the same). S did not.
New file `LeafRuleRunC.lean` (the uncorrected twins and the `LeafRuleV1Eq` equalities are unchanged):
- `tabBadAt Ly Pb (β, γ, α)`: `∃ t : Fin 16, ∃ i : Fin 2^14, foldWd β γ (tabTupU1 Pb nG t i) = α` (the 16 `export_u1`
  table columns that `cTabU1` reads at every cube point, padded entries included, in the code's fold); `jBlkTabBad Rp k`
  at the layer and public data `shdU1_Pk0R` uses; `shieldBad P k := jBlkTabBad P.statement k`;
- `ownedBlockProveRC lr H bad`: `ownedBlockProveR`'s body with `if bad k bga then .error ...` right after `jBga`, before
  the H commitment (where the deployed prover builds the helper columns); `ownedBlockProveRC_noBad`: with no bad value
  it is `ownedBlockProveR` (at every leaf rule; v1 had the same gap);
- `makePlanRC`, `produceTraceRC`, `planRC`, `traceRC`, `shieldPlanRC`, `shieldTraceRC`, `shieldReceiptRC`,
  `receiptFromAdmissibleRC`. `DeployedV2`: `JDeployedConfigR.localReadyAt` is over `shieldPlanRC`, and
  `jDeployedShieldProtocolS.prove` calls `receiptFromAdmissibleRC`. `DeployedV2Complete`: `shieldReceiptRC_accepts`,
  `receiptFromAdmissibleRC_accepts` (renamed from the R versions).
- Cross-check for J8 (not proved here): J8's charged set `blkU1AlphaBadSet` folds the ACTIVE entries in `K`; the
  refused set folds all `2^14` entries in `Fp2`. They agree when `fold`/`foldWd` agree under `toK` and the padded entries
  repeat active ones (bytes and exp `i % 256`, range `i % supW`, ACT padding = group-0 entry 2048, active iff `nG ≥ 1`);
  at `nG = 0` the refused set has at most one more value, still `≤ 2^17`.
- pOC: the block stage OC must test `shieldBad` after the draws and stop before the H commitment (fewer queries on the
  refused branch; the budget of 11.2 is unaffected).

### 11.5 Gates and commits (session 6)

- Builds `spriv-b44`..`b53`, checks `spriv-c31`..`c33` (scratch files outside the tree).
- `spriv-g20` PASSED (1379 source modules, AXIOMS OK; log SHA-256
  `306e37bbd1121913bde32fed5191bd5999e68b3fe9f80171f0cc37c5e961bc3c`); the 15 files hashed before the gate, unchanged
  after it. Commit `2b1dc6e0c` (QLAuth, QLFold, QLTowerP, and the non-vacuity edits).
- `spriv-g21`: the S correction (LeafRuleRunC, DeployedV2, DeployedV2Complete) and the root import lines of
  LeafRuleRunC and the nine QL files (not root-imported before; the gate builds every file regardless). Result and
  commits in the log entry "S CORRECTED (block alpha refusal)".

### 11.6 Lines done, lines left, revised estimate

Done this session: 1,154 lines of pOC (QLAuth 533, QLFold 280, QLTowerP 341) plus the 285-line S correction; pOC so
far 2,614 lines in 9 files. Left (estimates):
- first rung and tower producers: `oldColsOC`, `firstBlockReplayOC` (port of J7 `BridgeH/First`, leaf-generic),
  `srcColsOC`, `firstJointOC`, `jointVerifyXOC`, the retained-frontier writer/reader `packR`/`expandR` OCs,
  `firstEncodeOC`/`firstDecodeOC`, `towerVerifyOC`, `produceBlockTowerOC`, `produceJointTowerOC` (A/H trees passed in,
  committed once): 1,300-1,800;
- stage provers (block stage with the corrected refusal and A/H/M sharing, IN-C/OUT-C endpoints, slots): 1,200-1,800;
- emitters and driver with per-cursor prefixes for J8 (header absorbs, block alpha squeezes): 600-1,000;
- the final receipt verifier at v2 (`verifyReceiptR`, decoders): 1,500-2,500 (J7's v1 twins reusable where leaf-free);
- top-level `pOC`/`hrun`/`hbd` with the closed count against `qp`: 300-600.
Left about 4,900-7,700; revised total about 7,500-10,300 (the S correction and the A/H sharing add a little).

### 11.7 Plan (next session)

1. `QLFirst` (first-rung verifiers at any leaf rule), then the frontier writer/reader OCs, then `produceBlockTowerOC`
   and `produceJointTowerOC` taking the committed A/H (and J) sources.
2. The block stage OC on `ownedBlockProveRC` (refusal before the H commitment; A, H, M trees once), then IN-C/OUT-C.
3. Emitters, driver, per-cursor prefixes; post the J8 interface; the verifier re-run; top-level `pOC`.

### 11.8 Addendum: part 9 (`QLFirst.lean`, 312 lines)

`oldColsOC` (= `oldColsR lr`, `oldB bd G` per column) and `firstBlockReplayOC` (= `firstBlockReplayR lr`, budget
`firstRepB bd G`): the J7 `BridgeH/First` computations with the leaf generic (`QLAuth.authOC`). Gate `spriv-g22`; commit
and root import line in the log entry. pOC so far 2,926 lines in 10 files; left about 4,600-7,400 (item 1 of 11.7 now
starts at `srcColsOC`/`firstJointOC` and the frontier writer/reader OCs).

## 12. Session 7 (joint verifier, frontier, first-rung wire, tower producers)

Merged `origin/perf/zk-batch-optimizations` at the session start (merge commit `6fe69ec63`; D109 already merged).

### 12.1 Pieces written this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content |
|---|---|---|
| `QLJoint.lean` | 498 | `bindJOC` (`bindJoint` on EVERY input: J7's `bindJointOC` without its 54-site guard; budget `bindJB sites`), `srcColsOC` (= `srcColsR lr`), `firstJointOC` (= `firstJointR lr`, any joint geometry; `firstJB bd s`, 7,167 at J v2), `absTermOC`, `jointVerifyXOC` (= `jointVerifyXR lr`; `jointVB`) |
| `QLFront.lean` | 432 | the retained frontier at any leaf rule: `payloadLeafOC`, `readInitOC`, `readParentsOC`/`readLevelOC`/`readLevelsOC`, `expandOCR` (= `expandR lr`), `packOCR` (= `packR lr`); budget `(bd + depth) * count` (J8's `expandOC` is v1-only) |
| `QLFirstW.lean` | 306 | `firstEncodeOC` (= `firstEncodeR lr`), `firstDecodeOC` (= `firstDecodeR lr`), both `firstWB bd G`; `towerVerifyOC` (= `towerVerifyR lr` at `firstBlockR lr`; `towerVB`) |
| `QLTowerB.lean` | 405 | `blockStartOC`, `jointStartOC`; `produceBlockTowerOC` (= `produceBlockTowerR lr`; `blockPB`), `produceJointTowerOC` (= `produceJointTowerR lr`; `jointPB`) |

Every `_run` lemma holds on every input (no premise); every budget is closed in the shapes and claim counts.
The A/H sharing (§11.2) is by construction: the producers take the committed `a h : Committed` (stored tree levels) as
inputs, read old-column openings from them with no query, and never recommit A or H. The block stage OC (next) must
commit A and H once and pass the stored trees here.

Coins: the new files take `TowerCoins` as an input and read no `JFullSaltedCoins` field, so the σ ruling (A) or (B)
(coordinator, 13:11Z) does not touch them. `QLStart.jStartOC` (gated, session 5) takes `JFullSaltedCoins` as a whole;
if (B) changes that type, only its signature follows.

### 12.2 Gates and commits (session 7)

- Builds `spriv-b54`, `b55`; checks `spriv-c34`..`c40`.
- `spriv-g23` PASSED (AXIOMS OK; log SHA-256 `d83cf313b8ee7c07f99d2830f92ff3ebbc03fbd1dc96f346b7ab6ecb3f02a504`); the
  four files and the root file hashed before the gate, unchanged after it. Commits `693da1613` (the four files) and
  `fce5bcf92` (root import lines); `git diff 693da1613 -- <files>` empty.
- Name scan: `firstJointOC`, `firstJointOC_run`, `firstJointOC_bounded` also exist in `JTowerSound.FirstJointJCov`
  (the v1, `sJ`-specific twins), in a different namespace; no clash (only explicit names are opened). Every other new
  name is unique in the tree.

### 12.3 Lines done, lines left, revised estimate

pOC so far 4,567 lines in 14 files (item 1 of §11.7 done: 1,641 lines against the 1,300-1,800 estimate). Left:
- block stage OC on `ownedBlockProveRC` (refusal before the H commitment; A, H, M trees once; hands A/H to
  `produceBlockTowerOC`), IN-C/OUT-C endpoints, slots: 1,200-1,800;
- emitters and driver with per-cursor prefixes for J8 (28 cursor sites, 8 header absorbs, 26 block alpha squeezes),
  incl. `nativeRootR`/`packOutR` OCs for OUT-C: 700-1,100;
- the receipt verifier re-run at v2 (`verifyReceiptR`, the v2 decoders): 1,200-2,000 (QLJoint/QLFirstW/QLFront now
  cover the tower and frontier parts);
- top-level `pOC`/`hrun`/`hbd` with the closed count against `qp = 365,332,542`: 300-600.
Left about 3,400-5,500; revised total about 8,000-10,100.

### 12.4 Plan (next session)

1. Block stage OC (`ownedBlockProveRC`): commit A once, draw, test `shieldBad`, stop before H on a bad value, commit H
   once, M, then `produceBlockTowerOC` on the stored A/H. Then IN-C/OUT-C and slots.
2. Emitters, driver, per-cursor prefixes; post the J8 interface on the log.
3. Verifier re-run at v2; top-level `pOC`/`hrun`/`hbd` with the closed budget.

### 12.5 Addendum: coordinator items after the session report

- Agent names in comments (J10 audit, PII_OR_AGENT_LEAK): comment-only rewording in DeployedV2 (lines 9, 98),
  JDagWitnessObstructions (26: the record path, now "the privacy lane record"), LeafRuleExec (71, 81), LeafRuleProver
  (10), QLStart (4), V2ChainFacts (9): "Neon's X" now reads "the D109 X". Gate `spriv-g24` PASSED (AXIOMS OK; log SHA-256
  `7ce7b20b5aeca962e9754196ce35421e2808445bd982ade53bdcf0471bbd911a`); commit `7363653c0`.
  A scan of all my JPrivacy files finds no other agent name.
- IN-C/OUT-C alpha order: the Rust refuses right after the draws, before any H data is built
  (`hashline/src/private_block/token_io/stage_in_c.rs:407-409`, `stage_out_c.rs:641-643`). S's `jIncSlotProve` /
  `jOutcSlotProve` test `incAlphaBad` / `outcAlphaBad` on the head's draws; the head (`jIncSlotHead`,
  `jOutcSlotHead`) holds `roots.h ch`, but S is a pure value and both orders return `.error ()` on a bad draw, so S
  is faithful (no finding). The endpoint stage OCs will test the alpha set right after the draws and commit H only
  when it passes, as the block stage OC does for `jBlkTabBad`; `hrun` is unaffected.
- σ: noted that privacy-b1 is checking option (B'), which keeps `JFullSaltedCoins` and σ = refl; nothing in pOC
  depends on the outcome.

## 13. Session 8 (slot prover, mask verifier, block stage)

Main line already merged at the session start (`origin/perf/zk-batch-optimizations` is an ancestor of `44c107ecf`).

### 13.1 Pieces gated this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content | Gate | Commit |
|---|---|---|---|---|
| `QLSlot.lean` | 423 | `scProveOC`, `scChalOC`, `slotProveOC` (= `HonestClassify.slotProve`, via `slotFin`/`slotProve_eq`), `jStSlotProveOC` (= `jStSlotProve`), `ownedSlotOC` (= `proveOwnedSlot`, hence `proveFromPrepared`), `advanceOC`, `proveLoopOC` (= `OwnedSchedule.proveLoop`); budgets `slotPB = draws + 4 + 4·slotN`, `jStPB = draws + slotPB`, `loopB` | spriv-g25 | `cb9ae9c40` |
| `QLMaskV.lean` | 304 | `mColsOC`, `maskVerifyOC` (= `maskVerifyR lr`, via `maskVerifyX`/`maskVerifyR_eqX`), `maskFieldOC` (= `maskFieldR lr`); `jcChIdxOC_len` (at most `n` indices on every answer); budget `maskVB bd S = 1 + 1 + (2S+2) + 1 + mQ + mQ·(bd+12)` | spriv-g25 | `cb9ae9c40` |
| `QLBlock.lean` | 508 | `nwCommitAOC`/`nwCommitHOC`, `blockSlotsOC`, `towerOpenOC` (the tower on the STORED A/H), `towerStepOC`, **`blockStageOC`** with **`blockStageOC_run`**: equal to `ownedBlockProveRC lr (liftH G) bad` at `algorithmsR lr {C with H := liftH G}` on every input (premise `hM`: the block parameters' `maskVerify` is `maskFieldR lr C.stageTag 23`) | spriv-g26 | `8a733f666` |
| `QLBlockB.lean` | 140 | `shieldConfigR_hM` (`hM` at the deployed configuration, through `jPkR`/`jNoLeg`/`shdU1_Pk0R`), `ebind_bounded_dep`, `proveLoopOC_len` | spriv-g27 | `4669f5a0c` |

Gates: spriv-g25 PASSED (AXIOMS OK; zk log SHA-256 `81c8c674767aeacea20a9b94a45cc4fc56515faa2c47092607b15f91146249c4`),
spriv-g26 PASSED (AXIOMS OK; `6f74df72362fd2257991f827c53202a68ab489f597b595ddab3018762e128f99`), spriv-g27 PASSED
(AXIOMS OK; `9e4deda0a555a47a72a63870f6cbaf5ca3c85dcf8e3bccca713b944049946989`; root import lines of the four files,
commit `e1405483d`). Files hashed before each gate, unchanged after it. Checks `spriv-c41`..`c97` (one, `c75`, was stopped by the
guard at 32 GiB: see 13.3).

### 13.2 Design of the block stage (`blockStageOC`)

Order: the A source tree ONCE (`nwCommitAOC`), the M table tree ONCE (`tableTreeOC`), `absorb_source(A)` and `M`
(`jOpsOC`), `β`, `γ`, `α`; **the zero-denominator test `bad k (β, γ, α)` here, before any H work**; the H source tree
ONCE at the drawn values (`nwCommitHOC`); `absorb_source(H)`; the owned slot loop (`proveLoopOC`); the verifier's slot
loop on the SAME header (`blockSlotsOC`; the spine recomputes `jBga`/`jHdr`, equal values); `readSlots`; the M opening
from the stored tree (`maskProveOC`; the spine's root check passes by construction, `maskFromR_self`); the M check
(`maskFieldOC`); `openingInput`; the tower produced on the STORED A and H (`towerOpenOC`; the spine's opener recommits
both, equal values); the tower step (`towerStepOC`). So each block's A, H and M trees are committed once (§11.2).
The OC reads only H-free fields of the configuration; `blockStageOC_run` compares with the spine at
`{C with H := liftH G}`, so one OC serves every oracle.

### 13.3 Lean lessons (for the remaining stage models)

- `@[irreducible]` on a structurally recursive def breaks its equation lemmas ("failed to generate equational
  theorem"); keep it for non-recursive OCs only.
- `dsimp` with rfl-lemmas rewrites an `ite` condition but not its `Decidable` instance; the goal is then not
  type-correct at reducible transparency and `rw`/`simp` cannot find the `ite`. Use only delta unfolding in `dsimp`;
  remove a decided `ite` with `ite_eq_right_of_eq_false` (instance implicit), compare two `ite`s with `ite_congr'`
  (both instances implicit, `Subsingleton`), never with `if_pos`/`ite_congr` (they synthesize the instance).
- A defeq check between `asCore ar hr mr` and `asCore ar hr' mr'` unfolds the H commitment: one check reached
  32 GiB and the guard stopped it (`spriv-c75`). Normalize `jRootOpsA`/`asCore` with `simp only` inside the SMALL
  side goals, and give root equalities by `asCore_mask`, not `rfl`.
- `rw` on the whole block goal timed out; normalize the OC side first with ONE `simp only` set of run lemmas (before
  unfolding the spine), then step with `bind_congrE'` (each `A = A'` side goal is small).
- `let x ← match … ; rest` in a `do` block elaborates as a match with `rest` in each branch; make the two
  discriminants syntactically equal (`simp only [bvR_srcA, bvR_P]` on the last, small goal), then `generalize`.

### 13.4 Lines done, lines left, revised estimate

Done this session: 1,375 lines (QLSlot 423, QLMaskV 304, QLBlock 508, QLBlockB 140). pOC so far 5,942 lines in 18
files. Left (estimates):
- the block stage's budget `blockStageOC_bounded` (A, H, M trees once, `loopB`, `jcSlotsB` at the slot count by
  `proveLoopOC_len`, `maskVB`, `blockPB`/`towerVB` with the claim counts fixed by `mapShieldClaims`' `siteClaims`
  guards; `TermReplay.jcMapM_length` gives the `mapM` length): 150-250;
- IN-C/OUT-C stage OCs (test the endpoint alpha set right after the draws, commit H only if it passes) and their
  slots (`proveLoopOC`, `maskVerifyOC` reusable): 800-1,300;
- emitters and driver with per-cursor prefixes (28 cursor sites, 8 header absorbs, 26 block alpha squeezes), then the
  J8 interface post: 700-1,100;
- the receipt verifier re-run at v2: 1,200-2,000;
- top-level `pOC`/`hrun`/`hbd` with the closed budget against `qp = 365,332,542`: 300-600.
Left about 3,150-5,250; revised total about 9,100-11,200.

### 13.5 Plan (next session)

1. `blockStageOC_bounded` (new file; the length facts first: `siteClaims`/`mapShieldClaims` counts, then the
   budget with `ebind_bounded_dep`).
2. IN-C and OUT-C stage OCs on `OwnedEndpoints.inc`/`outc` (alpha test before H; H, A, M once; `endpointFromR`'s
   tables computed once), with run lemmas in the style of `blockStageOC_run`.
3. Emitters, driver, per-cursor prefixes; post the J8 interface on the log; then the verifier re-run and the top
   level.

## 14. Session 9 (block stage budget; endpoint verifier twins; the endpoint opening phase)

Main line already merged at the session start (`origin/perf/zk-batch-optimizations` up to date).

### 14.1 Pieces gated this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content | Gate | Commit |
|---|---|---|---|---|
| `QLBlockC.lean` | 284 | **`blockStageOC_bounded`**: the block stage asks at most `blockSB lo.bd C k` queries on every input and answer, closed in the configuration (A, H, M trees once; `7 + 3 + 6` header operations; owned and verifier slot loops at `(C.middle k).geom.slots.length` via `proveLoopOC_len`; mask opening and check at `S = 23`; tower producer `blockPBn` and tower step `towerVBn` at `nT = shieldA.count + shieldH.count + 1` claims, from `siteClaims_len`/`mapBlockClaims_len`/`openingInput_len`) | spriv-g28 | `72495c06a` |
| `QLStSlots.lean` | 191 | `jcJStSlotStep_eq` (`jStSlotStep` IS a function of its oracle reads), `jcStSlotStepOC` (= `jStSlotStep`, budget `jcSlotB`), `jcStSlotsLoopOC` (= `jStSlotsLoop`, budget `stSlotsB`) | spriv-g29 | `60ead33d3` |
| `QLEpV.lean` | 375 | `groupDrawsOC`, `gdFoldOC`, `openingChallengesOC`, **`checkOpeningOC`** (= `checkOpeningExec`), `colsCheckOC` (= `colsCheckR lr`), **`pcsVerifyOC`** (= `pcsVerifyR lr`, budget `pcsVB`), **`pcsAtOC`** (= `pcsAtR lr`) | spriv-g29 | `60ead33d3` |
| `QLOpenAH.lean` | 186 | `pcsStoredOC` (`pcsFromR lr` on a stored tree), **`openMAHOC`** with **`openMAHOC_run`**: equal to `OwnedEndpoints.openM_A_H` at the native openers (M, A, H trees passed in, each committed once by the stage), on every input, when the stage's checks are the rule's (premises `hcA`/`hcH`: `checkOpeningExec` at the A/H geometries; `hpA`/`hpH`: `pcsAtR lr` at the A/H rows) | spriv-g30 | `2ad3f56e2` |

Root import lines: `QLBlockC` (commit `02a0ade98`, gate spriv-g29); `QLStSlots`, `QLEpV` (commit `6a7d48ff7`, gate
spriv-g30); `QLOpenAH` next. Gates: spriv-g28 PASSED (zk log SHA-256
`b7e9f5e4f981ef061abd8ae56e9bf2ae12861586a2371831cb7d51735ea78f15`), g29 PASSED
(`088a282da1563e1d8d6739b6bf7a6b5da617188b9537f6fd1c22026a01540e42`), g30 PASSED (AXIOMS OK 1308 modules / 48101
declarations; `4daf4ff8ce132450a7550e2ca1b542a262347f7e1c80d4453c1f021a29683670`); every gated file hashed before its
gate, unchanged after it. Checks `spriv-c98`..`c113` (scratch files outside the tree).

### 14.2 Lean lessons

- **`bind_congrE' rfl` against an `Except.ok x >>= f` on the spine side unifies `A' := Except.ok x`**, so `rfl` asks
  the kernel to EVALUATE the other side's computation (here the whole mask check): kernel deep recursion at 20 GiB
  (`spriv-c111`, `c112`). Reduce the spine's `ok`-binds first (`rw [QLBlock.hbE]`) and only then step.
- `split` on a match splits the OC side only; the spine's match on the same discriminant stays. Name the equation with
  `rename_i … h` and `rw [h]` on the spine side.
- `split_ifs` splits every nested `if` at once in a `Bounded` goal; step with `split` (outermost first) instead.
- Error strings differ between the block (`"…unexpected block terminal layout"`) and stage (`"…unexpected classifier
  stage terminal layout"`) routing checks; copy the spine's string.

### 14.3 Design of the IN-C stage OC (next session; OUT-C the same with `jOutcSlotHead`'s two draws)

Spine: `OwnedEndpoints.inc` at `algorithmsR lr {C with H := liftH G}` (roots and openers from `endpointFromR`, token
opener `tokenFromR` = `pcsFromR` at `CommitShape.ofStage V.pub.epLogN V.ed`, `epRoot = C.tokenRoot`). OC order:
A tree (`tableTreeOC`, depth `(CommitShape.ofStage V.pub.lt V.blk).depth`) and M tree (`mTab V.lay.ns`) once; the frame
(`absorbU64 labRunStage 0`, `absorb labRunBlock embDigest`); `absorb_root(A)` and `M` (4 absorbs); the
`incHeadDraws V.pub` draws (`jcChVecOC`); **the `incAlphaBad` test here, before any H work** (refusal string
`"joint IN-C owned slot failed"`, `liftLocal`'s); the H tree at the draws once; `absorb_root(H)` (3 absorbs);
`proveLoopOC` from `slotStart head`; the verifier loop `jcStSlotsLoopOC` on the head's draws and transcript (the spine
recomputes the head inside `jIncSlots`: equal values, prove `headCh`/`slotT` depend only on the roots by small
rewrites, never by a defeq check across the H root); `readSlots`; `openMAHOC` (Sv = 4; logN = `V.lay.logN`, which is
`V.pub.lt` by projection; `lr' = 2`, `q = 256`); a `checkTokenEpOC` (`openingChallengesOC [1] (data + 5) (data + 2)`);
the token tree and opening `QLOpen.pcsFromOC` (once); `pcsAtOC` at `(V.pub.epLogN, 3, 256, V.geo.epRows)`.
Run premises at J (all `rfl` through `incVAtR`): `maskVerify = maskFieldR lr tag 4`, `pcsVerify` and `epVerify` the
`pcsAtR` forms.

Budget closure (open item): `checkOpeningOC`/`pcsVerifyOC` budgets grow with the claim count (`Σ` group members =
claims; `openingGroupsAt` counts each claim once). The closed bound comes from the schedule audit, which runs first:
by my reading of the code (not yet proved), `auditClaims` accepted ⇒ every non-sum claim touches exactly two distinct
site rows, every site row is used exactly once, at most one (last) sum claim, so `claims.length ≤ siteRows.length / 2
+ 1`. Prove that lemma (about 150 lines,
`auditLoop`/`incAt`/`claimTouched` list facts), then `openMAHOC_bounded` and the stage budgets.

### 14.4 Lines done, lines left, revised estimate

Done this session: 1,036 lines (QLBlockC 284, QLStSlots 191, QLEpV 375, QLOpenAH 186). pOC so far 6,978 lines in 22
files. Left (estimates):
- the audit claim-count lemma and `openMAHOC_bounded`: 200-300;
- IN-C and OUT-C stage OCs with run lemmas and budgets (`checkTokenEpOC`, head lemmas): 600-900;
- emitters and driver with per-cursor prefixes, then the J8 interface post: 700-1,100;
- the receipt verifier re-run at v2: 1,000-1,800 (QLEpV/QLStSlots now cover the stage verifiers' opening and slot
  checks);
- top-level `pOC`/`hrun`/`hbd` against `qp = 365,332,542`: 300-600.
Left about 2,800-4,700; revised total about 9,800-11,700. Budget: no change to the §11.2 estimate (about 249M); the
endpoint extras are re-runs of the checks (estimate, not yet counted: thousands of queries per stage, not millions).

### 14.5 Plan (next session)

1. The audit claim-count lemma; `openMAHOC_bounded`.
2. `QLInC.lean` (`incStageOC`, `incStageOC_run`, `incStageOC_bounded`) per 14.3; then `QLOutC.lean`.
3. Emitters, driver, per-cursor prefixes; post the J8 interface; then the verifier re-run and the top level.

## 15. Session 10 (claim count; IN-C and OUT-C stages; token tree once; emitters; driver)

Main line already merged at the session start (`origin/perf/zk-batch-optimizations` up to date).

### 15.1 Pieces gated this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content | Gate | Commit |
|---|---|---|---|---|
| `QLOpenB.lean` | 330 | **`auditClaims_count`** (accepted audit: `2·#claims ≤ #siteRows + 2`, general site rows: the touched rows form a duplicate-free sublist of the site rows), `claimB`, `groupZclaims_len_le`, `checkOpeningOC_bounded`/`_claims`, `pcsStoredOC_bounded`, `pcsAtOC_bounded'`, **`openMAHOC_bounded`** (`openB`) | spriv-g31 | `df0085c8f` (+ roots `ad79c07d3`: QLOpenAH, QLOpenB) |
| `QLInC.lean` | 318 | head lemmas over abstract roots (`jIncSlotHead_eq`, `jIncSlots_head`), `checkTokenEpOC`, **`incStageOC`** with **`incStageOC_run`** (= `OwnedEndpoints.inc` at the native algorithms; premises hM/hP/hE rule checks, hTok token levels) | spriv-g32 | `af2dc96b6` (+ `86d51e3b8`) |
| `QLTokTree.lean` | 164 | `planeTreeOC`, `planeRootOC_eq` (prefix log unchanged), **`planeTree_tokTable`** (input-plane levels = token table's tree under lrV2 at depth 11; discharges hTok) | spriv-g32 | same |
| `QLOutC.lean` | 233 | `jOutcSlotHead_eq`, `jOutcSlots_head`, **`outcStageOC`** with **`outcStageOC_run`** (= `OwnedEndpoints.outc`) | spriv-g33 | `20f01c67c` (+ `0584d7683`) |
| `QLEmit.lean` | 415 | `groupPackOC`, `writeGroupsOC`, `encodeInJOC`, `packMaskOC`, `encodeBlockJOC`, `enterJInOC`, **`emitJInOC_run`**, **`emitBlockOC_run`** (generic in the stage OC) | spriv-g34 | `26e8ad0dd` (+ `ed5404774`) |
| `QLDrive.lean` | 209 | `schedStepOC`, `runTraceOC` (+ `runTraceOC_run`, `runTraceOC_queries_cons`), `planStepOC`, **`driveOC_run`** (= `driveR lr P L ω start` at the emitters) | spriv-g35 | `420ab0936` (+ `5653a87a6`) |
| `QLEmitOut.lean` | 241 | `nativeRootOC`, `packOutOC`, `encodeJOutOC` (generic in the group writer) | spriv-g36 | `100dddf74` (+ `d532b96d0`) |
| `QLEmitJOut.lean` | 182 | `finishJointOC`, `writeJOutOC`, **`emitJOutOC_run`** (= `emitJOutR lr`, generic in the stage and attachment computations) | spriv-g37 | `d414dba80` (+ `29dd7cc56`) |

Gates g31-g37 PASSED (AXIOMS OK; g37: 1316 modules / 48301 declarations); every gated file hashed before its gate,
unchanged after it. Checks `spriv-c114`..`c151` (scratch files outside the tree).

### 15.2 Decisions

- Token tree committed ONCE (coordinator item, choice (a)): the prefix's input plane (`shdP_cin`) and IN-C's token
  table (`shdP_epTable`) are the same tree (same columns, salts, tag, leaf query, node encoding); IN-C opens the stored
  levels (`pcsStoredOC lvTok`). Saves 2^11 + 2^11 - 1 = 4,095 queries; the b1 lane needs no reask twin.
- Emitters and driver are generic in the stage computations (hypotheses `hp`, `hIn`, `hBlk`, `hOut`), so each stage's
  run lemma plugs in without re-proof.
- Planned for the attach: the joint producer (`produceJointTowerOC`) already runs `jointVerifyXOC` on its bytes with the
  same configuration, outer transcript, root and sites as `attachVerifiedR`'s second verify, so the attach OC reuses
  that ending (needs the lemma `produceJointTowerR = some (b, e) → jointVerifyXR … b = some e`); saves one joint verify.

### 15.3 Lean lessons

- `rw`/`simp` match at `instances` transparency: a term typed through a structure projection (`(algorithmsR …).inSlot`)
  does not unify with a lemma typed at `C.input.bp …`; restate it as a def with the wanted type (`incSlotD`).
- `simp` cannot rewrite inside a dependent argument (`P` and `D : SlotData P`); `rw` abstracts all occurrences at once
  and can (`rw [jcChVecOC_run]`), then `generalize` the draws.
- After `cases` on an `Except` that the spine binds through `Except.ok x >>= f`, the spine still shows the bind; reduce
  it (`rw [QLBlock.hbE]; dsimp only`) before the next `cases`. `match Except.ok x with` on the spine needs `dsimp only`.

### 15.4 Lines and plan

Done this session: about 2,090 lines (8 files). Left (estimates):
1. The attachment computation `attachOC` (`attachVerifiedR lr`: `produceJointTowerOC`, its ending reused for the
   second verify; lemma `produceJointTowerR = some (b, e) → jointVerifyXR … b = some e`), then `driveOC` at the native
   plan (`hIn`/`hBlk`/`hOut` from parts 16, 23, 25, 26, 29): 150-250.
2. Budgets: `incStageOC_bounded`, `outcStageOC_bounded` (closed by `openMAHOC_bounded`; the H table's row count must
   not depend on the draws: premise or lemma at J), emitter and driver budgets: 300-450.
3. `start` (`startWithCommit` with `jointCommitOC`) and the J instance: hM/hP/hE at `shieldConfigR` (through
   `incVAtR`/`outcVAtR`), `(tokShape C).depth = 11` for `planTree_tokTable`: 150-250.
4. Verifier re-run at v2: 1,000-1,800. 5. Top level `pOC`/`hrun`/`hbd` against `qp = 365,332,542`: 300-600.
Budget: no change to the §11.2 estimate (about 249M); the token tree once and the shared joint verify only lower it.

## 16. Session 11 (attachment; stage, emitter and driver budgets; J instances; start and trace)

Main line `3a06909a6` (`JDeployedConstsJ`) merged at the session start (`f5b0f4a23`; root-import conflict resolved by
keeping both sides, no duplicates).

### 16.1 Pieces gated this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content | Gate | Commit |
|---|---|---|---|---|
| `QLAttach.lean` | 273 | `produceJointTowerR_verified`, **`attachVerifiedR_algR`** (at the native algorithms the attach IS the producer's joint tower; the second verify is its own last step), **`attachOC`**/`attachOC_run`; `driveOC_at` (driver premises at one sample); deployed emitters `emitInJ`/`emitBlkJ`/`emitOutJ`, **`driveJOC`** with **`driveJOC_run`** (= `driveR lr (planRC lr {C with H := liftH G} U hbij bad)`) | spriv-g38 | `f897ae707` (+ root `aa4a528cf`) |
| `QLStageB.lean` | 265 | slot budgets context-free (`loopB_congr`/`stSlotsB_congr`, `bp_draws`/`bp_geom`), `checkTokenEpOC_bounded`/`_one`, `openB_mono`, **`incStageOC_bounded`** (`incSB`), **`outcStageOC_bounded`** (`outcSB`), row counts as premises | spriv-g39 | `94ca7db31` (+ root `a4fb05e3b`) |
| `QLEmitB.lean` | 367 | reader length facts (`rdMany_len_ok`, `gpPre_path`, `wgPre_group`, `rdRecord_path`, `poPre_cols`); frame writer budgets (`groupB`, `wgB`, `poB`, mask pack); emitter budgets `emitJInOC_bounded`, `emitBlockOC_bounded`, `finishJointOC_bounded`, `writeJOutOC_bounded`, `emitJOutOC_bounded` | spriv-g40 | `2a013f7c0` (+ root `6772ec9b0`) |
| `QLJInst.lean` | 179 | J instances: `jHMi`/`jHPi`/`jHEi`/`jHMo`/`jHPo` at `shieldConfigR lr P` (IN-C `2 256 3 256`, OUT-C `2 256`), **`driveJOC_shield_run`** (only `hTok` left); `jTokDepth` (= `jInputEpMerkleDepth` = 11), `jEpLogN` (= `jInputEpLogCols`); honest-sample rows **`jRows`** (IN-C A/H 41/76, token 6, OUT-C A/H 76/38, each = the exported `JDeployedConstsJ` value); **`jHTok`** (the premise `hTok` at the honest sample, rule v2) | spriv-g41 | `fa9246bd7` (+ root `95c99744c`) |
| `QLDriveB.lean` | 256 | `runTraceOC_bounded`, `curB`, `planStepOC_bounded`, `driveOC_bounded`; projected claims: `projectWide_shape` (`sites` claims, 3 terms each), `bindJB_projected` (`bindJBn sites`), **`attachOC_bounded`** (`attachB`); **`driveJOC_bounded`** (`driveJB`), **`driveJOC_shield_bounded`** (at the exported row counts) | spriv-g42 | `ce2129bcd` (+ root `95c99744c`) |

### 16.2 Decisions

- The attachment computation is ONE `produceJointTowerOC` call (`attachOC`); `attachVerifiedR`'s second verify equals the
  producer's own last step (`produceJointTowerR_verified`), so it is not re-run. Saves one joint verify (`jointVB`).
- The driver's emitter premises are taken at the one sample (`driveOC_at`): the stored token levels belong to it.
- Budgets close over row-count parameters; at J they are the exported constants (`jRows`), so the closed budget reads
  `JDeployedConstsJ`.

### 16.3 Lean lessons

- `rfl` between `loopB (V.bp c)` and `loopB (V.bp c')` timed out at `whnf` (it unfolds the slot relation's context);
  prove budgets context-free through field lemmas (`(V.bp c).draws = incDraws V.pub` by `unfold IncV.bp stageBP; rfl`)
  and a congruence lemma over a variable `P`.
- `exact hb` with `hb : X.Bounded n` against `X.Bounded m` (n, m equal after unfolding) timed out at `whnf`; use
  `hb.mono (le_of_eq ?_)` and prove the number equality separately.
- On a `match` whose discriminant is itself a `match` (`nativeTake (match i with …)`), `cases h : …` cannot be
  rewritten back; use `split at h` twice.
- A `rfl` for a field of `algorithmsR` (`.commit s = jointCommitR …`) hit the maximum recursion depth; `simp only
  [algorithmsR]` proves it at once.

### 16.4 Last pieces and commits

`QLDriveB` gated at spriv-g42, commit `ce2129bcd` (root `95c99744c`). `QLTrace.lean` (174 lines): **`startOC`** (the
joint source commitment once, then the fresh IN-C state) with **`startOC_run`** (= `InstalledProducer.start` at
`algorithmsR lr {C with H := liftH G}`), `startOC_bounded` (`startB`); **`traceOC`** with **`traceOC_run`** (= the
corrected deployed trace `traceRC lr {C with H := liftH G} U hbij bad Lr s statementStart`, premises as `driveJOC_run`)
and `traceOC_bounded` (`startB + driveJB`). Gate spriv-g43 PASSED (1323 modules / 48604 declarations, AXIOMS OK), commit `847d4a255`. Root import lines: QLJInst `95c99744c` (g42), QLDriveB `58b399d65` (g43); **QLTrace's root import line is NOT yet added** (next gate). Gates g38-g43 all PASSED; every gated file hashed before its gate, unchanged after it. Checks spriv-c152..c164 (scratch files outside the tree).

### 16.5 Remaining work (status) and plan

1. **The receipt verifier re-run at v2** (`verifiedPublicViewR lr = publish (verifyReceiptR lr H V)`, i.e.
   `ZK60.J.accept` over the 28 frames) by queries, with run lemma and budget: NOT STARTED; 1,000-1,800 lines (reuse
   `QLEpV`, `QLStSlots`, `jointVerifyXOC`, the tower verifiers).
2. **The prefix and the top level** `pOC`/`hrun`/`hbd` for `jDeployedShieldProtocolS`: the input plane by
   `planeTreeOC` (its root is `honestRootS`, its levels are `lvTok`), the entry transcript (`QLStart.jStartOC`), then
   `traceOC` at `shieldConfigR lrV2 (cfg.instAt (liftH G) stmt)` (needs `shieldConfigR lr {P with H := h} = {shieldConfigR
   lr P with H := h}` and `planRC` = `shieldPlanRC`; the `Hdr` of `shdP_cin` in the prefix versus `Unit` in
   `fromAdmissible`'s token table must be bridged for `jHTok`), then the verifier re-run. NOT STARTED; 300-600 lines.
3. **The closed budget against `qp = 365,332,542`**: `driveJB 1 (shieldConfigR lrV2 P) 41 76 6 76 38 2 256 3 256 2 256
   + startB + prefix + verifier re-run` evaluated at J. NOT EVALUATED. Estimate unchanged (about 249M; the attach
   saves one joint verify, the token tree once saves 4,095).

## 17. Session 12 (the receipt verifier re-run: frame readers and stage verifiers)

Main line already merged at the session start (`origin/perf/zk-batch-optimizations` = `3a06909a6`, an ancestor of
`871ed14c7`).

### 17.1 Pieces gated this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content | Gate | Commit |
|---|---|---|---|---|
| `QLVDec.lean` | 560 | byte readers by queries (`RdOC`, `qvLift`, `qvBnd`, `qvBnd_run`), **`qvRestore`** (= `J.Blk.rdRestore` at an expansion OC); block frame reader `qvJBody`/**`qvJDecode`** (= `jDecode`), **`decodeBlockOC`** (= `decodeInstalledJBlockR lr`, budget `decBlkB bd g` = one `M` expansion); `decOpensOC` (= `jDecOpens`, budget `opsB`), `groupReadOCR` (= `groupReadR lr`), `decJointInOC` (= `decodeJointIn`), **`decodeInOC`** (= `decodeInstalledJInBytesR lr`, budget `opsB (grpB bd g) 0 4`); `outReadOC` (= `jOutRetainedRead`), `expandOutOCR` (= `expandOutR lr`), `decJOutOC` (= `decodeJOutEndpoint`), **`decodeOutOC`** (= `(decodeJointOut g J (expandOutR lr H tag g) …).toOption`, budget `opsB (outGrpB bd g) 0 3`). Every run lemma holds on every input. | spriv-g44 PASSED (AXIOMS OK) | `1e680531a` |
| `QLVStage.lean` | 306 | `jIncSlots_core`/`jOutcSlots_core` (the slot phases at ANY core); **`incVerifyOC`** with **`incVerifyOC_run`** (= `jIncVerify (liftH G) V epRoot seg t`; premises hM/hP/hE as `incStageOC_run`), **`incVerifyOC_bounded`** (`incVB bd V nS lr' q elr eq`, at the segment's slot count `nS`); `outcSlotsOC` (= `jOutcSlots`), **`outcVerifyOC`** with **`outcVerifyOC_run`** (= `jOutcVerify`, premises hM/hP); `outcSlotsOC_bounded`, `chkPcs_bounded` (one opening check then its PCS check) | spriv-g44 | same |

Root import lines: QLTrace, QLVDec, QLVStage (commit `dfd84245a`, same gate). Checks spriv-c165..c179 (scratch files
outside the tree). Names `groupReadOC`/`expandOutOC` exist in `JRunSoundClosure.DecIO` (the v1 twins, another
namespace); mine are `groupReadOCR`/`expandOutOCR`.

### 17.2 Design of the verifier re-run (the rest of item 1)

* **Which `V` the OC sees.** The release calls `verifiedPublicViewR lr P.H (shieldPublicR lr P R) tr` with
  `P = cfg.instAt (liftH G) stmt` and `R = cfg.runDataAt (liftH G) stmt`: `V.entry` (its transcript) and `V.blocksAt`
  (`blockVerifierR lr (liftH G) …`) depend on the oracle. So the verifier OC must take the entry as a RUNTIME value
  (the entry transcript the prefix already computes, `QLStart.jStartOC`) and must never read `V.blocksAt`: it reads the
  block parameters `Pk k` (`jPkR …`, H-free; `bvR_P`, `bvR_rev2`, `bvR_srcA/H`, `bvR_srcEval` give the fields). Its run
  lemma is stated at `{V with blocksAt := fun k => blockVerifierR lr (liftH G) V.tags V.blockKey V.nttLog (Pk k)
  BlockSources.mapShieldClaims}`; the top level then needs the bridge `shieldPublicR lr {P with H := h} R = {… with
  blocksAt := …}` (fieldwise `rfl`, one per field).
* **Plan: a generic `acceptOC`** over `J.Sig` (file `QLVAcc`, about 350 lines): one OC component per H-dependent step of
  `ZK60.J.accept` (`pos`, `decodeIn`, `bindRoot`, `decodeFrame`, `absorbStage`, `absorbA/M/H`, `challenges`, `slots`,
  `maskVerify`, the block tower, `inC`, `outC`, `decodeOut`, the joint tower), the pure steps as values, and ONE run
  lemma from per-component run hypotheses (the joint component's only for attachments `decodeOut` returned, because
  `jointVerifyXOC` re-decodes the bytes: `jointTower_verifyDecoded`'s twin for `jointTowerR`). Budget: per-component
  bounds, the slot-dependent ones conditional on the reader's `AllRet` (block frames: `jValidates` fixes
  `fr.slots.length`; stage segments: `decodeStage`'s shape), the tower's on `mapShieldClaims`' counts (QLBlockC), the
  joint's on `censusFinish` + `projectWide_shape` (QLDriveB).
* **Instantiation** (file `QLVerify`, about 300 lines): `decodeBlockOC`/`decodeInOC`/`decodeOutOC`, `posOC`,
  `jOpsOC` for `bindRoot`/`absorbStage`/`absorbSource`/`absorb M`, `jcChVecOC`-style challenges, `blockSlotsOC`
  (= `jSlotsLoop`), `maskFieldOC` at `S = 23` (`shieldConfigR_hM`), `towerVerifyOC` (bridge: `towerVerify
  (jBlockTowerR …) = towerVerifyR …`, the twin of `jBlockTower_verify`), `incVerifyOC`/`outcVerifyOC`,
  `jointVerifyXOC`; then `verifiedPublicViewOC` (= `publish`).

### 17.3 Lean lessons

* BSD `sed -E` has no `\b`: a rename by `sed` silently did nothing; rename with `python3 re.sub`.
* `outcVerifyOC_bounded` (the exact mirror of the gated IN-C budget proof) hits a `whnf` timeout (also at 6M
  heartbeats, 219 s) at the first opening-check step, even through the closed helper `chkPcs_bounded` (`apply` or
  `refine`); the IN-C proof of the same shape passes. Not yet understood; next try: state the OUT-C OC's tail as its own
  def (so the goal is a constant applied to variables) and bound that def first.
* `refine OC.Bounded.mono (q := ?qb) ?hb (le_of_eq ?he)` does not help: inner `ebind_bounded` then cannot synthesize
  its continuation bound.

### 17.4 Remaining work (status) and plan

1. OUT-C verifier budget (`outcVerifyOC_bounded`): NOT DONE (17.3); 30-60 lines once the timeout is avoided.
2. Generic `acceptOC` with run and budget lemmas: NOT STARTED; about 350 lines.
3. Instantiation, `verifiedPublicViewOC`, the V bridge: NOT STARTED; about 300-400 lines.
4. Top level `pOC`/`hrun`/`hbd` (two bridges: `shieldConfigR {P with H}`; `Hdr` of `shdP_cin` vs `Unit` in
   `fromAdmissible`'s token table for `jHTok`): NOT STARTED; 300-600 lines.
5. The numeric total against `qp = 365,332,542`: NOT EVALUATED (estimate unchanged, about 249M). The verifier re-run
   adds, per block, one `M` expansion (`decBlkB`), the slot loop, the mask check and the tower verify; per stage the
   group expansions (`grpB`, `outGrpB`) and `incVB`; and one joint verify: the same order as the prover's own checks,
   which the §11.2 estimate already counts once.

## 18. Session 13 (OUT-C verifier budget; generic `acceptOC`; components; the receipt verifier by queries)

Main line already merged at the session start (`origin/perf/zk-batch-optimizations` up to date with `305794e4d`).

### 18.1 Pieces gated this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content | Gate | Commit |
|---|---|---|---|---|
| `QLVStageB.lean` | 93 | **`outcVB`**, **`outcVerifyOC_bounded`** (the OUT-C stage verifier's budget at `nS` slots) | spriv-g45 PASSED | `d9801c5ee` |
| `QLVAcc.lean` | 480 | **generic `acceptOC`** over `J.Sig`: `StepsOC` (one OC per hashing step of `accept`), `RunsAt` (each runs as its step, every input), `PureR`/`PureB` (the non-hashing steps, read as values; `pureR`/`pureB`), `ofoldM`, `blockStepOC`, `accTailOC`, `accRunOC`, `entryChecks`; **`acceptOC_run`**: `(acceptOC (pureR R) (pureB B) X E l segs).run G = accept E R B St BT JT l segs`; budget **`acceptOC_bounded`** (`acceptB cs`, from per-component `Costs`/`BoundedBy`: the slot loop at a decoded frame's shape `PF`, the stages at their decoded segments' shapes `PIn`/`POut`, the block tower at `sourceClaims`' claims, the joint tower at a finished census's wide claims) | spriv-g45 (first form), spriv-g46 (on `PureR`/`PureB`) | `d9801c5ee`, `fd6d9dca0` |
| `QLVComp.lean` | 232 | `jBlockTowerR_verify` (twin of `jBlockTower_verify`), `firstJointR_labeled`; **`jointAttOC`** (J's tower on a DECODED attachment, no re-decode) with **`jointAttOC_run`** (= `jointVerify (jointTowerR lr (liftH G) tags C) root sites pf outer` on every attachment: the 17.2 decode condition is not needed) and budget `jointVB`; `absSrcOC`, `absMOC`, `chalOC` with run and budget | spriv-g46 PASSED | `fd6d9dca0` |
| `QLVerify.lean` | 290 | `vDecFrameOC`, **`vStepsOC`** (the instance's components, read from `V`'s oracle-free fields and the block parameters `Pb k`, never from `V.blocksAt`); `vInst lr G V Pb` (= `V` with `blocksAt := blockVerifierR lr (liftH G) … (Pb k) …`); **`vStepsOC_runs`** (`RunsAt` at `vInst`, premises: IN-C `hMi/hPi/hEi`, OUT-C `hMo/hPo`, block mask `hMb : ∀ k, (Pb k).maskVerify = maskFieldR lr btag 23`); `vPureR`/`vPureB` (oracle-free; `pureR_vInst`, `pureB_vInst`); **`verifyOC`** with **`verifyOC_run`**: `(verifyOC lo V Pb … frames).run G = verifyReceiptR lr (liftH G) (vInst lr G V Pb) frames` | spriv-g47 PASSED | `948747802` |
| `QLVerifyB.lean` | 75 | `jValidates_slots`; **`decodeBlockOC_slots`** (every frame the block decoder returns, on any answers, has `g.slots.length` slots), **`vDecFrameOC_slots`** (the shape fact `PF` for `BoundedBy.decodeFrameP`) | spriv-g48 PASSED | `27036a216` |

Root import lines: `3f480d5fd` (QLVStageB, QLVAcc, QLVComp; g46), `abc0c6c1b` (QLVerify; g47), `0fe4ae957` (QLVerifyB; g48). Gates g45-g48 all PASSED (AXIOMS OK); every gated file hashed before its gate,
unchanged after it. Checks spriv-c180..c217 (scratch files outside the tree).

### 18.2 Lean lessons

* **The OUT-C budget's whnf timeout (17.3) is diagnosed.** `OutcV.lay` is `outcLay V.pub V.geo.bLogN`, whose site
  lists are closed; after the `refuseIf` step the elaborator evaluated `claimB (ogeoA V)` (`List.rec`/`Nat.rec`/
  `rowsOf` in `set_option diagnostics true`) while checking the next goal. Fix: `generalize ogeoA V = gA`,
  `generalize ogeoH V = gH`, `generalize V.lay = ly` right after `unfold`; the proof then passes at 400k heartbeats.
  The IN-C layout keeps a variable in its rows, which is why the mirror proof passed.
* `accept`'s `if … then for … ` elaborates to a join point; `accept = entryChecks >>= accRunP` is proved by
  `cases E.legacyStack` and `simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc,
  pure_bind]` then `rfl` (state it with `>>=`, not `Option.bind`, or `bind_assoc` does not fire).
* The whole run lemma of the generic verifier (blocks, tail, entry) is one `simp only [obind_run, OC.run_bind,
  OC.run, <component runs>]` and `rfl` per piece: abstract signature, cheap.
* `rfl` for `pureB (jBlockSteps H (bvR H …)) = pureB (jBlockSteps H0 (bvR H0 …))` hit the maximum recursion depth;
  state the oracle-free value explicitly (`vPureB`) and prove it by `unfold` + `simp only [bvR_P, bvR_rev2, bvR_tow,
  bvR_srcEval]`.
* The verifier OC must not read the oracle through a value: `acceptOC` takes only `PureR`/`PureB` (not `RunSteps`/
  `BlockSteps`, whose hashing fields carry `H`).

### 18.3 Remaining work (status) and plan

1. OUT-C verifier budget: DONE (`QLVStageB`).
2. Generic `acceptOC` with run and budget: DONE (`QLVAcc`).
3. Instantiation: run DONE (`verifyOC_run`). **Budget at the instance: NOT DONE.** Needs (a) the frame decoder's shape:
   DONE (`QLVerifyB.vDecFrameOC_slots`); (b) the stage decoders' segment slot counts: `decJointInOC`/`decJOutOC` end
   in the PURE `decodeStage g binding start …`, so one pure lemma (`decodeStage … = .ok (seg, e) →
   seg.core.slots.length = <g's count>`, via its reader and `QLEmitB.rdMany_len_ok`) and the same `allRet_bind
   (allRet_true _)` pattern as (a); (c) the block tower's `towerVB` (it reads `va.length + vh.length`): the twin of `QLBlockC.openingInput_len` for
   `vPureB`'s `sourceClaims` (`= nT`);
   (d) the joint's `jointVB` at `projectWide_shape` (`QLDriveB`). Then `Costs`/`BoundedBy` at J and `verifyOC_bounded`.
   About 250-350 lines.
4. Top level `pOC`/`hrun`/`hbd`: NOT STARTED. The verifier OC takes the instance `V` as a value, so the top level
   passes `{shieldPublicR lr P0 R with entry := <runtime entry>}` and bridges `shieldPublicR lr P R` (at `P.H = liftH
   G`) to `vInst lr G V Pb` with `Pb k = jPkR lr C.stageTag P.ioIn P.ioOut P.checkOpening P.statement k`; the stage
   premises at `shieldConfigR` (`QLJInst`: `jHMi`/`jHPi`/`jHEi`/`jHMo`/`jHPo`), the block mask premise
   (`shieldConfigR_hM`). Plus the two bridges named in the brief (`shieldConfigR {P with H}`, `Hdr` vs `Unit`).
   300-600 lines.
5. Numeric total against `qp = 365,332,542`: NOT EVALUATED (the instance budget, item 3, is its last missing term).

## 19. Session 14 (the receipt verifier's instance budget; the top level by queries)

Main line already merged at the session start (`origin/perf/zk-batch-optimizations` up to date).

### 19.1 Pieces gated this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content | Gate | Commit |
|---|---|---|---|---|
| `QLVerifyC.lean` | 315 | **`decodeStage_slots`** (a stage segment the pure codec accepts has `nSlotsG s = (s.g.slots.zip s.g.terms).length` slots, through `rdStageBody`/`rdCore`/`rdSlots_ok`); `decJointInOC_slots`, `decJOutOC_slots`, **`decodeInOC_slots`**, **`decodeOutOC_slots`** (the shape facts `PIn`/`POut`, `AllRet` on every answer); **`vSourceClaims_len`** (twin of `openingInput_len`: `nT` values); `vDecFrameOC_bounded`; **`vCosts`**, **`vBoundedBy`**, **`verifyOC_bounded`**: `(verifyOC lo V Pb …).Bounded (acceptB (vCosts lo.bd V Pb ilr iq ielr ieq olr oq))` | spriv-g49 PASSED (AXIOMS OK) | `01a3c5fb7` (+ root `32e13dc4a`) |

### 19.2 FINDING 9 (coordinator note): the 139 collision sites

This model supplies no per-site freshness facts yet, for any site. The future per-site context computations for
`squeezeFresh_of_oc` (J8's `SealedFreshGC.JDeployedSqueezeFreshSC`) cover the 139 sites (IN-C kind-1 `32772..32780`,
OUT-C `24002..24131`) with no new argument: `CollFireJ.inCollAt`/`outCollAt` squeeze at `scChalTrAt … (slotT4 …) c.kb`,
the same squeeze family as the existing sumcheck-round sites (`InstalledCover28InC.lean:202`), and their context
`c.val cur.recs` is a pure function of the cursor's earlier records. No finding.

### 19.3 The top level (`QLTop.lean`, draft, NOT gated)

Draft at `the lane scratch directory `spriv/QLTop.lean`` (about 300 lines; the session scratchpad, outside the tree). Content:
`publishOC` (`publish` by queries) with run and budget; the bridges `instS` (`{cfg.P₀ with verdict, tokenRoot}`),
`instAt_eq`, `shieldConfigR_withH`, `shieldPublicR_vInst`, `epTable_hdr` (the Hdr-vs-Unit bridge: `shdP_epTable` does
not read the header type) — all `rfl`, CHECKED (spriv-c223); `sampleS`, `pubS`, `tailOC`, **`pOC`** (classify; the
plane's leaves and levels once by `planeTreeOC`; `clsStartOC`; `traceOC` with the plane levels as `lvTok`; `verifyOC`;
`publishOC`) — CHECKED (c223); `fromAdm_withH` (abstract `P`, `rfl`), `smp_eq`, `rcpt_eq`, `trace_eq`, `pub_eq`,
`verify_shield_run` (the receipt verifier at an ABSTRACT deployed instance), `tailOC_run`, **`pOC_run`** (= `hrun`),
`tailB`, `tailOC_bounded`, **`pOC_bounded_of`** (`hbd` from `∀ s t, 2^12 + (9 + tailB R cfg s t) ≤ n`): NOT YET CHECKED.

Check history: c224-c229. Lessons:
* `show` of the release's unfolded `match` hit max recursion; `rfl` of the whole `receiptFromAdmissibleRC` equation
  too. Split into small `rfl` lemmas over ABSTRACT `P` (`fromAdm_withH`), then `congrArg … |>.trans`.
* `unfold receiptFromAdmissibleRC` then `rw` fails ("target not type-correct at implicit transparency"): rewrite
  through `congrArg` instead.
* Passing `jHMi`/`jHPi`/… at the CONCRETE instance (`pubS R cfg s t`) to `verifyOC_run` timed out at `whnf` (1.2M
  heartbeats; with the final `rfl`, 32.7 GiB, guard-killed twice: c227, c229). Fix in the draft: `verify_shield_run`
  over an abstract `P`, used by `publishOC_run`. Bisection pending (c230 was refused: disk 39.4 GiB < 40).
* `split` on `pOC`'s `match hv : classifySpecP R tok` splits the left side only; the right side's match needs a second
  `split` with the contradictory branches closed from the two `heq`s (the `pOC_run` proof is still to be written in
  that form).

### 19.4 Remaining work (status) and plan

1. Instance budget: DONE (`QLVerifyC.verifyOC_bounded`, g49).
2. Top level: `pOC` CHECKED; `pOC_run` (`hrun`) and `pOC_bounded_of` DRAFTED, NOT CHECKED (disk below 40 GiB from
   about 17:35Z). Next: bisect the 32 GiB term (the `tailOC_run` some-branch `rfl` or the `hTok` `rfl`), finish `pOC_run`
   with the double `split`, gate, post the statements for the b1 lane.
3. Numeric total: NOT EVALUATED. `hbd` needs `∀ s t, 4096 + (9 + tailB R cfg s t) ≤ qp = 365,332,542`. `tailB` reads
   `shieldConfigR lrV2 (instS cfg s)` (only `R`'s shape, the stage tag and keys: not `s.inRoot`, not `t`), so the plan is
   a lemma `tailB R cfg s t = N` per component (`startB_eq`, `driveJB` at the exported rows, `acceptB (vCosts …)`)
   by `simp only` over the budget definitions and the J constants, with `R`'s shape from `ShieldU1Run` where a layout
   reads it; then `N ≤ qp` by `norm_num`.

### 19.5 Unchecked drafts at the disk pause (coordinator's pause, 2026-12-07; nothing under `formal/`)

In the lane scratch directory `spriv/` (session scratchpad), in this order:
1. `QLTop.lean` (about 330 lines). Imports `QLVerifyC` (g49), `QLTrace`, `QLJInst` (all gated). Checked parts (c223):
   sections 1-2 and the definitions of section 3 up to `pOC`. Unchecked, in dependency order: `verify_shield_run`
   (needs `QLVerify.verifyOC_run`, `QLJInst.jH*`, `QLBlockB.jPkR_maskVerify`); `fromAdm_withH`; `smp_eq`; `rcpt_eq`
   (`smp_eq`); `trace_eq`; `pub_eq`; `tailOC_run` (all of these, `QLTrace.traceOC_run`, `QLTokTree.planeTree_tokTable`,
   `epTable_hdr`); `pOC_run` (`tailOC_run`, `planeTreeOC_root`, `clsStartOC_run`; its body is still the probe with
   `sorry`: to be rewritten with the double `split` of 19.3); `tailB`, `tailOC_bounded` (`traceOC_bounded`,
   `QLJInst.jRows`, `publishOC_bounded`, `verifyOC_bounded`); `pOC_bounded_of` (`tailOC_bounded`, `planeTreeOC_bounded`,
   `clsStartOC_bounded`).
2. `QLTopA.lean`: the bisection copy of `QLTop.lean` with `tailOC_run`'s body replaced by `sorry` (never commit). First
   check on relaunch: if it stays below 32 GiB, the blowup is in `tailOC_run` (its `hTok` `rfl` or the final `rfl`).
3. `rec17.md`, `rec18.md`, `rec19.md`: record drafts (already merged here).

Plan on relaunch: (a) check `QLTopA`, then `QLTop` (bisect `tailOC_run` with `sorry` per step if needed); (b) gate
`QLTop` as spriv-g50 and post `pOC`/`pOC_run`/`pOC_bounded_of` for the b1 lane; (c) item 5 (19.4.3).

## 20. Session 20 (top-level `pOC`, `pOC_run`, exact numeric total, and `pOC_bounded`)

### 20.1 Pieces gated this session (files under `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`)

| File | Lines | Content | Gate |
|---|---|---|---|
| `QLTop.lean` | 611 | `publishOC` (`publishOC_run`, `publishOC_bounded`); `@[irreducible]` wrappers `pPlaneOC` (`pPlaneOC_eq`, `pPlaneOC_bounded_at`) and `pTraceOC` (`pTraceOC_eq`, `pTraceOC_run`, `pTraceOC_bounded`); abstract bridges `instS`, `instAt_eq`, `shieldConfigR_withH`, `pbOf`, `shieldPublicR_vInst`, `topEpTable_hdr`, `tokShape_shieldConfigR`, `stageTag_shieldConfigR`, `fromAdmissible_token`, `jInstallFullSaltedDrawsS_token`, `verify_shield_run`, `topOptView`, `tailCont`, `shieldTraceRC_withH`; `sampleD`, `pubS`, `tailDOC`, `topTailOC`, **`pOC`**; `fromAdm_withH`, `smpD_eq`, `shieldReceiptRC_some`, `rcptD_eq`, `tailDOC_run`, `topTailOC_run`, **`pOC_run`** (`= hrun` at `jDeployedShieldProtocolS`); `tailB`, `tailDOC_bounded`, `topTailOC_bounded`, **`pOC_bounded_of`**. | `agy-priv-g1` PASSED (AXIOMS OK, 1,418 modules / 601 NV) |
| `QLTopB.lean` | 577 | Constant block/stage parameter witnesses `cBlkGeom`, `cBlkP`, `cIncPub`, `cOutcPub`, `cIncV`, `cOutcV`, `cCfg`, `cPub`; `topBlk_cov`/`topBlk_geom`/`topBlk_draws`/`topBlk_endpointLogN`/`topJcSlotsB_congr`; `topIncLay_eq`/`topIncDraws_eq`/`topIncHeadDraws_eq`/`topOutcLay_eq`/`topOutcDraws_eq`; `startB_shield`, `inJB_shield`, `blkJB_shield`, `outJB_shield`, `driveJB_shield`, `acceptB_shield`, **`tailB_eq`** (`tailB R cfg s t = tailBConst`); exact numeric equalities `startB_const_eq` (`2,097,152`), `inJB_const_eq` (`104,952`), `blkJB_const_eq` (`9,368,081`), `outJB_const_eq` (`822,928`), `driveJB_const_eq` (`244,497,986`), `blockB_const_eq` (`44,102`), `acceptB_const_eq` (`1,217,439`), `tailBConst_eq` (`247,812,577`), **`total_const_eq`** (`247,816,682`), **`total_const_le`** (`247,816,682 ≤ jZKShape.qp = 365,332,542`, headroom `117,515,860`), and **`pOC_bounded`** (`= hbd` at `jZKShape.qp`). | `agy-priv-g1` PASSED (AXIOMS OK, 1,418 modules / 601 NV) |

### 20.2 Engineering notes (OOM / `whnf` resolution)

1. **`cases P; rfl` on abstract `ShieldInstance`:** `fromAdm_withH`, `shieldConfigR_withH`, `shieldPublicR_vInst`,
   `shieldTraceRC_withH`, and `tailAbs_run` keep `P : ShieldInstance` abstract and split `cases P` before comparing
   `{ P with H := h }` terms, preventing the kernel from unfolding `shieldConfigR` across 26 blocks (32.7 GiB → 4.1 GiB).
2. **`@[irreducible]` wrappers `pPlaneOC` and `pTraceOC`:** `OC.Bounded` is structurally recursive on `OC`; wrapping
   `planeTreeOC` (2,048 leaves) and `traceOC` (`PreparedPairSource.filled`, 524,180 words) behind `@[irreducible]` defs
   with `_eq`/`_run`/`_bounded` lemmas and a shared `tailCont` / `topOptView` keeps `QLTop.lean` at 3s / 4.08 GiB.
3. **Exact numeric budget (`QLTopB.lean`):** `topIncLay_eq`/`topOutcLay_eq` reuse `shdP_incPub_logs`/`shdP_outcPub_logs`
   instead of unfolding `clog2` during `whnf`, and `driveB_sum` keeps `inB`/`blkB`/`outB` abstract before rewriting the
   exact `decide` counts (9s / 4.16 GiB). Total `pOC` query count: `4,096 + 9 + 2,097,152 + 104,952 + 26 * 9,368,081 + 822,928 + 1,217,439 = 247,816,682 ≤ 365,332,542 = jZKShape.qp`.

### 20.3 Gate outputs

- `agy-priv-g1`: `zk lean: PASSED` (1,418 source modules, AXIOMS OK 1,333 modules / 49,062 declarations + J4/J5 corpus checks, 601 NV witnesses; `zk_agy-priv-g1.out` SHA-256 `dd34a1a4e8bf73dfeecf75cf8d957510eec2c4f258d1f48823a67028e96c0776`).
- `agy-priv-g2` (root imports `629b311eb`): `zk lean: PASSED` (1,418 source modules, 4,799 build jobs, AXIOMS OK 1,333 modules / 49,062 declarations + J4/J5, 601 NV witnesses; `zk_agy-priv-g2.out` SHA-256 `e2ebb0796dfe6fe6d2ebe1f840b11b0f7d4b10880f963e08f06e82910280aa7d`).
- File SHA-256s: `QLTop.lean` `d7e5a98ce22ecc1d4f8ccd27d0cdfa6585553835e97597a13c56d64260d6e884`, `QLTopB.lean` `8ee43c621ef92e327d11097759744b137c23588a9291833d5740d42b7ed7d752`.

## 21. Session 21 (deployed `JDeployedConfigS` inhabitant at J v2 constants)

| File | Lines | Content | Gate |
|---|---|---|---|
| `DeployedV2Inst.lean` | 403 | `jV2Keys_match_export` (all 40 32-byte keys in `DeployedV2Keys` equal `JDeployedConstsJ` by `decide`); concrete `jBaseEntry`, `jPublicRunData`, `jDeployedHdrW`, `jShieldInstance`, non-vacuous `jLocalReadyAt` (`ready := fun _ _ => True`), and **`jDeployedConfigS R : JDeployedConfigS Unit Dig Unit R`** for any `R : ClassifyRunPublicP shieldS0`; full pin proofs (`jDeployedConfigS_keySep`, `_dom`, `_hdr`, `_entryFlags`, `_rowPins` `(128,130,128,130)`, `_runDataPins` across all 26 blocks, `_embFold`, `_localReady_true`); concrete valid `jZeroRun` + **`jDeployedConfigS_inhabited`** (`∃ R, ShieldU1Run R ∧ R.Valid ∧ R.inp.V = 131072 ∧ Nonempty (JDeployedConfigS Unit Dig Unit R)`); `jDeployedConfigS_pOC_exercise` exercising `QLTop.pOC`/`pOC_run`/`QLTopB.pOC_bounded` on `jDeployedConfigS jZeroRun` with discriminating failure controls (`stageOk 0 zeroDig = false`, legacy tag fails `KeySep`, 1-below-exact cap `247,816,681` fails). | `agy-priv-g3` PASSED (1,419 source modules, 602 NV, AXIOMS OK 1,334 modules / 49,100 decls + J4/J5; `zk_agy-priv-g3.out` SHA-256 `253e479249976e6f12f50a619aa0db07cc2479c8556255e9cc7779614fad7ec3`; file SHA-256 `d1b8ef9471f8082a0a5216029ec381e9203c776afcae97d75b3f9d2a9c0481d9`) |



